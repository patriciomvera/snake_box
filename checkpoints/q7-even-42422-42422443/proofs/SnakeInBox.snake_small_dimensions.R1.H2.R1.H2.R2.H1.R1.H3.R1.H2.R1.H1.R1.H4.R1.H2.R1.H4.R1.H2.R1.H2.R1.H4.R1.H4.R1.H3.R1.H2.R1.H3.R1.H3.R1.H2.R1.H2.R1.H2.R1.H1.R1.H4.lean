import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s36952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 7305739408983605051434) (lf 57349)) (node (lf 58827026554891) (lf 8855274910680699322396) (lf 58827026554891) (lf 58827026554891)) (node (lf 1810635) (lf 1080983764853276756) (lf 1810635) (lf 1810635)) (node (lf 66528305913909) (lf 129755190755432) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187979) (lf 1080953531236483100) (lf 7969876246530466807864) (lf 1187979)) (node (lf 31339638579237) (lf 981897974504865836) (lf 31339638579237) (lf 31339638579237)) (node (lf 12617969311018801217558) (lf 990896931314827284) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16846315739) (lf 1062952873400696840) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 119857706909780) (lf 8117477228414757322822) (lf 14429905047)) (node (lf 103916399648939) (lf 113263120072756) (lf 103916399648939) (lf 103916399648939)) (node (lf 843811) (lf 860290894329774122) (lf 843811) (lf 843811)) (node (lf 8658067521) (lf 9002839851673342902292) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269911) (lf 7084387473004291375120) (lf 1269911) (lf 1269911)) (node (lf 12953526433) (lf 963872580610719802) (lf 12953526433) (lf 12953526433)) (node (lf 16846250187) (lf 990896933999181884) (lf 16846250187) (lf 16846250187)) (node (lf 3375413) (lf 9002839860469435924516) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3252619) (lf 882798992432857130) (lf 1204363)) (node (lf 1351139265865949226) (lf 963856087936303132) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 8781650092016033906830) (lf 122605478772744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147495) (lf 1062930883167813640) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706443) (lf 819750800632234030) (lf 8707854095871248138296) (lf 13892706443)) (node (lf 64325524299813) (lf 1135039055815114796) (lf 64325524299813) (lf 64325524299813)) (node (lf 136903762043081) (lf 1004403882979688484) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792886373586534460) (lf 129749620686856) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107144219) (lf 7084252365015470014480) (lf 9003074078436385194076) (lf 6107144219)) (node (lf 35738222026805) (lf 136347495596084) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315726437) (lf 1098983323848310826) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 9002902902068126203924) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 109960827142160) (lf 1319069) (lf 1319069)) (node (lf 11953940565910645915652) (lf 8043708263219759530048) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484331) (lf 107764958167108) (lf 16980484331) (lf 16980484331)) (node (lf 3408193) (lf 8117459195324550135844) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 7969822200036403380274) (lf 13221798021)) (node (lf 131403384971407) (lf 105557411659820) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970954113218) (lf 115461539381256) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077785) (lf 828755793682972680) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10403094675) (lf 136350381572148) (lf 8707773033276978577468) (lf 10403094675)) (node (lf 101717107957911) (lf 1080973873409556526) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 122606553202724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 6567788569145960087572) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478020867438799962132) (lf 79170474704912) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33538661785629) (lf 900825490804703286) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099008066820014244) (lf 990896933328093234) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326229) (lf 6567788577942053109796) (lf 3326229) (lf 3326229))) (node (node (lf 29140078338053) (lf 9298122862643030704144) (lf 29140078338053) (lf 29140078338053)) (node (lf 118211393151111) (lf 1080977173689270350) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040714415) (lf 1099000917913403462) (lf 16040714415) (lf 16040714415)) (node (lf 3342663) (lf 1062939679261524004) (lf 3342663) (lf 3342663)))) (node (node (node (lf 145136608681990) (lf 109964250185744) (lf 9002983983354093436978) (lf 145136608681990)) (node (lf 32439150206995) (lf 1080966172666970156) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327672078421) (lf 860280997248581652) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153058410315284696) (lf 882806686598234120) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 83418980840616371454885892) (lf 1135009371618508858) (lf 8707755023276515573828) (lf 83418980840616371454885892)) (node (lf 12953526455) (lf 109963377033268) (lf 12953526455) (lf 12953526455)) (node (lf 16980353243) (lf 1004411579695415334) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 6936777493816350752788) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730837) (lf 864770297587728400) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 9298276005921082507318) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 1004421476508172344) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211559) (lf 6789203550022498926628) (lf 3211559) (lf 3211559))) (node (node (lf 15503581351) (lf 1116978477548273692) (lf 15503581351) (lf 15503581351)) (node (lf 58829174300683) (lf 963883575726997582) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577896691) (lf 1062964973599031378) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 7305757421183091310630) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548869) (lf 3342697) (lf 828755796904312874) (lf 548869)) (node (lf 102816082649227) (lf 864776895999770652) (lf 102816082649227) (lf 102816082649227)) (node (lf 1941701) (lf 1135039055815114836) (lf 1941701) (lf 1941701)) (node (lf 112434528969722038816768052) (lf 1099008064269221996) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1286289) (lf 100066497314860) (lf 9002893914660080746552) (lf 1286289)) (node (lf 33538661834773) (lf 117653516222508) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804250415303) (lf 1062954525352886292) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 972885277557686280) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416458901) (lf 1080983768276009050) (lf 9003002010946742485066) (lf 12416458901)) (node (lf 138001394393259) (lf 131954818023476) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 891817740988891178) (lf 1990885) (lf 1990885)) (node (lf 1056881) (lf 7748479269057321205780) (lf 1056881) (lf 1056881))) (node (node (lf 1237135) (lf 8855274904083629555728) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 8855419042361449857082) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 1062954528037240892) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 7748479277853414228004) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3506553) (lf 909820590197129258) (lf 1089541)) (node (lf 61026049810471) (lf 1134992876326518812) (lf 61026049810471) (lf 61026049810471)) (node (lf 925713) (lf 122606686879752) (lf 925713) (lf 925713)) (node (lf 16712130803) (lf 801730896981164040) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 927837191689322542) (lf 9003074058645175894072) (lf 7600842263877932630150)) (node (lf 93091568025198314593337380) (lf 1080959575597154350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136354006221000) (lf 1004410480049553444) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067180221) (lf 6567779561946705330196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361547) (lf 7895909104260166680592) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504365) (lf 1117010363385823284) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852630117) (lf 860290894866645042) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 8117513229723985657876) (lf 3318163) (lf 3318163))) (node (node (lf 1581217) (lf 1135017066924834832) (lf 1581217) (lf 1581217)) (node (lf 1026930679425286276) (lf 981890277923520576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980484325) (lf 1098986074036666436) (lf 16980484325) (lf 16980484325)) (node (lf 3522881) (lf 8707773020082839044132) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 10939293740) (lf 7231970451485188653106) (lf 2617319431)) (node (lf 1433745) (lf 131948911951916) (lf 1433745) (lf 1433745)) (node (lf 8929206034056095482002) (lf 120959097602056) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943320) (lf 1062942977795899400) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161207443) (lf 837769597188259894) (lf 8707809062073997606972) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 9150512897748741242926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1098983323445657636) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 7748380189865518874644) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164998020239958036) (lf 1134986279256424464) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 95509714816837451367415836) (lf 109963377279030) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047274567) (lf 1062954527366152242) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 8707610890496253411364) (lf 3522845) (lf 3522845))) (node (node (lf 10773348927598900822020) (lf 9150666003643397701648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486430125394151096454) (lf 119860189937748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211053) (lf 1004423676739420234) (lf 7584211053) (lf 7584211053)) (node (lf 3293515) (lf 8707628905994274553894) (lf 3293515) (lf 3293515)))) (node (node (node (lf 5033385995) (lf 1080953530431176720) (lf 1098976173398753330) (lf 5033385995)) (node (lf 92487031319406406334308386) (lf 105558753935404) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327403610133) (lf 1004403881905946644) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153058410315055288) (lf 972878680487821320) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85771907383428) (lf 981890282822516800) (lf 945863680867319876) (lf 85771907383428)) (node (lf 16711622839) (lf 864793387331960884) (lf 16711622839) (lf 16711622839)) (node (lf 138553297944732) (lf 972882534013272102) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056383) (lf 801722104512135188) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 963849490866274320) (lf 270359) (lf 270359)) (node (lf 1564859) (lf 8043645209526441345082) (lf 1564859) (lf 1564859)) (node (lf 1621361844068098150) (lf 1062972119954849848) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3244331) (lf 7969795170742057713700) (lf 3244331) (lf 3244331))) (node (node (lf 8486322024707295297670) (lf 837755296490618908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 1135020364117213262) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 990910678095855704) (lf 16577880275) (lf 16577880275)) (node (lf 3375457) (lf 8707709970787567370278) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 7305757423382114566186) (lf 77978150488493595035746308)) (node (lf 1053937981793255562) (lf 109961632448540) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5302214727) (lf 9150666042126304673878) (lf 5302214727) (lf 5302214727)) (node (lf 139104933028069) (lf 801722100888010760) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154255887) (lf 10939433004) (lf 7969903268128231079992) (lf 3154255887)) (node (lf 64324987412501) (lf 138546787287084) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571222) (lf 860278799299035172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366109) (lf 1098986069003108360) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101165808402580) (lf 1117024659922944112) (lf 9003002015344788996178) (lf 101165808402580)) (node (lf 138001260109979) (lf 963883575726948404) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 945860936517435434) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 8707709960891962720276) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826959) (lf 7600923328666862616592) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 109964048367680) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 891820491177246788) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391803) (lf 8707709969688055742500) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 990885383489945642) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 9150666010240467468316) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026200147) (lf 105015977410568) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880279) (lf 990882084149297160) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784712) (lf 1116988376039227438) (lf 882808888037507132) (lf 1224996691971784712)) (node (lf 30239992635415) (lf 8855256906177794457646) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765561280206010400794) (lf 1004413778584485924) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 141304224719037) (lf 7305649324896429572116) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111123) (lf 9297861653864642740240) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 1135026961187029044) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 891817741525762098) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 9002983966861419020308) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 9298086833846011674640) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 9298122889031309770816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449731119) (lf 1004418178912763974) (lf 7449731119) (lf 7449731119)) (node (lf 3227973) (lf 9002956954059747770404) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 89619861700624) (lf 8707709977384637136946) (lf 13355835527)) (node (lf 1974465) (lf 864791188308672556) (lf 1974465) (lf 1974465)) (node (lf 48933972369429) (lf 129755190755336) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955257345633878072) (lf 882803388063301640) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7748434236364146507923) (lf 864793393975787578) (lf 8707836083671761879100) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1116988373153251374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 860285396503117862) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 6789167512429386874900) (lf 1007735) (lf 1007735))) (node (node (lf 12684861595) (lf 900815592649768976) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472861) (lf 7896134305132256542774) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911047) (lf 860290895269298232) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 6936741473815424745508) (lf 3490079) (lf 3490079))) (node (node (lf 30239724199943) (lf 837755296490553372) (lf 30239724199943) (lf 30239724199943)) (node (lf 118760746303684) (lf 1080981571735781462) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194349) (lf 1062972121162809418) (lf 16175194349) (lf 16175194349)) (node (lf 3277139) (lf 7231925408891845099558) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1400971) (lf 89620667007004) (lf 7453331383668640809016) (lf 1400971)) (node (lf 133603213631667) (lf 1116998268757737516) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 1004410478975811604) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 1098979471933243400) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237139) (lf 113263121031246) (lf 8707836088069808390212) (lf 1237139)) (node (lf 2039993) (lf 1116994970222805044) (lf 2039993) (lf 2039993)) (node (lf 761945) (lf 105014501376038) (lf 761945) (lf 761945)) (node (lf 1958111) (lf 7231952420594004721684) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 1134986279256490000) (lf 188431) (lf 188431)) (node (lf 11806208975238779568160) (lf 109963645714490) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 891817742196850748) (lf 7315742763) (lf 7315742763)) (node (lf 3506477) (lf 9002812838871671652388) (lf 3506477) (lf 3506477))) (node (node (lf 1515685) (lf 1080949679992504348) (lf 1515685) (lf 1515685)) (node (lf 15772377291) (lf 8855419053356566134862) (lf 15772377291) (lf 15772377291)) (node (lf 16309182643) (lf 1062968272133914712) (lf 16309182643) (lf 16309182643)) (node (lf 3514795) (lf 9002893904764476096550) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 846770195413827626) (lf 1335429)) (node (lf 59926403964965) (lf 1135017067730141212) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071978770998051014) (lf 122606687084582) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136355885498596) (lf 945837291111350280) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301985295) (lf 136350381572140) (lf 8117540271112959230008) (lf 5301985295)) (node (lf 31339638464533) (lf 1080983764853276716) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401685) (lf 860285396368900132) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419804) (lf 1098993765584617480) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 118759605141654) (lf 702640709660016656) (lf 1062968266563846232) (lf 118759605141654)) (node (lf 9224227824150620029082) (lf 1135020364117164084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 1004423674591936554) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 882786897804951572) (lf 17248952513) (lf 17248952513))) (node (node (lf 270365) (lf 8855301925681393827856) (lf 270365) (lf 270365)) (node (lf 1459221260487139394) (lf 1117002671636545600) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13429788191944845590572) (lf 945863686705791044) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522875) (lf 8117450188125295378468) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1351813) (lf 3506557) (lf 6936804531906789441586) (lf 1351813)) (node (lf 11745419407) (lf 1080959575597105196) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020455122562727954) (lf 108864469516296) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 801731996492808200) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 113260637044788) (lf 9002902924058358759484) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 864786791604420654) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 1004421475165995044) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664527069) (lf 8117306064141126238228) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043618171440365453450) (lf 837748699420786704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311925) (lf 7084387493895012302902) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676901) (lf 945860937054306354) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 1062930883168501780) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 1116971880478834704) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 9298276011418640646208) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943823) (lf 122608834904134) (lf 16040943823) (lf 16040943823)) (node (lf 3162439) (lf 9002983975657512042532) (lf 3162439) (lf 3162439)))) (node (node (node (lf 891803995751956615) (lf 837759150552727568) (lf 8707746006181656166450) (lf 891803995751956615)) (node (lf 1466419) (lf 864793387331960876) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 860277698713649172) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283609) (lf 97863514603528) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10182836931262867980292) (lf 963872585778118714) (lf 9003002003250161090620) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 9150666020136072118318) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241820701) (lf 1004406082137194534) (lf 6241820701) (lf 6241820701)) (node (lf 2105595) (lf 765693307493105684) (lf 2105595) (lf 2105595))) (node (node (lf 12684894365) (lf 8855220860888101011472) (lf 12684894365) (lf 12684894365)) (node (lf 1135012671898730652) (lf 1116992771199762486) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15503777959) (lf 1004411580903374904) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 8117333094534983532580) (lf 3260709) (lf 3260709))) (node (node (lf 10847144907794593103878) (lf 85767544471580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14497161412) (lf 1135026966287581274) (lf 14497161412) (lf 14497161412)) (node (lf 7852679251) (lf 1004421478253002834) (lf 7852679251) (lf 7852679251)) (node (lf 3408215) (lf 7969822193439333613606) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11476885643) (lf 864780749122306076) (lf 846777891995222072) (lf 11476885643)) (node (lf 1089971177395601554) (lf 131954818023468) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106587159) (lf 945860935041040404) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599027) (lf 945859281344233480) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 113255335444515) (lf 9003002007648207601732) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 105558753935412) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942181) (lf 1098983323579875366) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 7969822183543728963604) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 7896026197850478526480) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705568800) (lf 1135017069743407162) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 945860937725395004) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 7969822192339821985828) (lf 3506479) (lf 3506479))) (node (node (lf 25841543503883) (lf 9297978754052024352796) (lf 25841543503883) (lf 25841543503883)) (node (lf 14832722117) (lf 9298239990318203011150) (lf 14832722117) (lf 14832722117)) (node (lf 66528306159669) (lf 120959097700444) (lf 66528306159669) (lf 66528306159669)) (node (lf 3228003) (lf 6936777505910978658346) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 7453313361573549899818) (lf 90117)) (node (lf 90068884478223274941366282) (lf 9297996768450533867548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1941707) (lf 1117012562409111636) (lf 1941707) (lf 1941707)) (node (lf 68727329169461) (lf 129757338239080) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286283) (lf 1134996726765027356) (lf 8117450199120411656248) (lf 1286283)) (node (lf 31339638579221) (lf 1080977167783411756) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713788950) (lf 1004423673115541524) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16846315707) (lf 1098981670956531720) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416376981) (lf 131952334995540) (lf 8707854103567829532742) (lf 12416376981)) (node (lf 103916399648923) (lf 13422460980) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 1004406082405629994) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 7231970434992514236436) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 900822189719633936) (lf 1269903) (lf 1269903)) (node (lf 17248559289) (lf 981886979388637242) (lf 17248559289) (lf 17248559289)) (node (lf 16846250155) (lf 1004423675799896124) (lf 16846250155) (lf 16846250155)) (node (lf 3424565) (lf 7231970443788607258660) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3375481) (lf 8707746001783609655338) (lf 1335435)) (node (lf 1351139265865949220) (lf 981870486714220572) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 925775) (lf 105014366601224) (lf 925775) (lf 925775)) (node (lf 8121147479) (lf 1098959680723648520) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 837765199141748782) (lf 9003002001051137835064) (lf 11745222791)) (node (lf 64325524299797) (lf 1135043453861691436) (lf 64325524299797) (lf 64325524299797)) (node (lf 14564384969) (lf 860290893927120932) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245805) (lf 1099008059235991560) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959644179) (lf 900805697044971536) (lf 1099008059235991656) (lf 3959644179)) (node (lf 35738222026797) (lf 138546787287092) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852597349) (lf 1099000916034355242) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 909808495569223700) (lf 3252619) (lf 3252619))) (node (node (lf 10805813393) (lf 981894679593959440) (lf 10805813393) (lf 10805813393)) (node (lf 15369576645) (lf 8855365002464456196160) (lf 15369576645) (lf 15369576645)) (node (lf 139104396091621) (lf 122608700686404) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440961) (lf 891802893152731172) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3506559) (lf 828760194950823986) (lf 1105927)) (node (lf 131403384938639) (lf 13422198828) (lf 131403384938639) (lf 131403384938639)) (node (lf 981902380672499858) (lf 122609640030216) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077753) (lf 846770192460890120) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 136352529055796) (lf 7969939299124273365052) (lf 12013707411)) (node (lf 135802102669491) (lf 1117002670428586030) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1062939679261188132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131196) (lf 6789149498030877360148) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736280084) (lf 981863889644126224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570810925) (lf 864791189650931766) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 1004423675128807474) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 6936723459416915230756) (lf 3375389) (lf 3375389))) (node (node (lf 10773132750418740527108) (lf 8855419019271705673744) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023044231) (lf 1117005970708299854) (lf 127008023044231) (lf 127008023044231)) (node (lf 8855513644349823500462) (lf 1004418179181199434) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162443) (lf 1098968476817358884) (lf 3162443) (lf 3162443)))) (node (node (node (lf 145136608681988) (lf 927831143100301328) (lf 990889781536456754) (lf 145136608681988)) (node (lf 32439284424723) (lf 1135009369000722476) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133264076821) (lf 1004396185324437524) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315284664) (lf 891813885987192840) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981059645553156100) (lf 109964049014848) (lf 909834883848290372) (lf 10182981059645553156100)) (node (lf 136902151184567) (lf 100061195714612) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 1004413778718703654) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 7231925398996240449556) (lf 2056439) (lf 2056439))) (node (node (lf 14832607389) (lf 109960826880016) (lf 14832607389) (lf 14832607389)) (node (lf 516151) (lf 900825491073138746) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 1004423675531460664) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260711) (lf 6936777502612443775012) (lf 3260711) (lf 3260711))) (node (node (lf 12282290311) (lf 1134992876326191132) (lf 12282290311) (lf 12282290311)) (node (lf 58829979607051) (lf 981897974504915022) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846332147) (lf 1062972121699680338) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 7748479278952925855782) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 90119) (lf 3178861) (lf 8707691958588081111082) (lf 90119)) (node (lf 129205167055019) (lf 8855301932278463594524) (lf 129205167055019) (lf 129205167055019)) (node (lf 1941725) (lf 1135043453861691476) (lf 1941725) (lf 1941725)) (node (lf 112434676543674628493180980) (lf 1099008066416705644) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1286277) (lf 102265520603180) (lf 7969885253729721565240) (lf 1286277)) (node (lf 64325524299827) (lf 119852807913516) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441649815) (lf 1062972117538930708) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298289549712696230074) (lf 990899676335603720) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14563942549) (lf 1117012565295038554) (lf 1062960569982451786) (lf 14563942549)) (node (lf 138001394393243) (lf 136352864600116) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876163) (lf 1004411579963850794) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 7969840197942238478356) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564823) (lf 9150422809263519252496) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 9150666026733141884986) (lf 614467) (lf 614467)) (node (lf 62129722662957) (lf 1062972120223285308) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522871) (lf 7969840206738331500580) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 9002920928561263624234) (lf 1409359877)) (node (lf 11142112669538808283150) (lf 8855401011470265925660) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728595) (lf 105014769303560) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 828752495148040200) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 95668451049518) (lf 7748515319844572790844) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 1116988373152989230) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 891817740586237988) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 6789140490831622602772) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550643867) (lf 8043483056850111528976) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 1135024762163740724) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 1004406082942500914) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 945837292588253204) (lf 3326211) (lf 3326211))) (node (node (lf 12953329809) (lf 927820693713305616) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 1080969471202066496) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 1099000917779185732) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3547567) (lf 7969939285930133831716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 95668450910254) (lf 7969840214434912895026) (lf 4764803079)) (node (lf 1974447) (lf 136347495333932) (lf 1974447) (lf 1974447)) (node (lf 51133264076883) (lf 122610311200776) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950943288) (lf 1098971775351734280) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013756563) (lf 864791194952532022) (lf 9002956967253887303740) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 963865983540953134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 1099000915631702052) (lf 6241869909) (lf 6241869909)) (node (lf 9445872510601273245884) (lf 747678908983590932) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361557) (lf 783705503489703952) (lf 10537361557) (lf 10537361557)) (node (lf 106115557187741) (lf 1080973873946427446) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274535) (lf 1062972119552196658) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 9002758795676143108132) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414894044026257412) (lf 9298239956233342550032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 131954818023508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211049) (lf 111063493050442) (lf 7584211049) (lf 7584211049)) (node (lf 3342667) (lf 9002776811174164250662) (lf 3342667) (lf 3342667)))) (node (node (node (lf 5033517067) (lf 1116982327450206224) (lf 9003074055346641010738) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 963875879145439276) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045637) (lf 860290892853379092) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410180837560) (lf 990893079265738760) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1237015) (lf 1080969474624847936) (lf 8707809066472044118084) (lf 1237015)) (node (lf 1581241) (lf 109963645501492) (lf 1581241) (lf 1581241)) (node (lf 1827035) (lf 1004421475300212774) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 8707664924895688933396) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 981863889644191760) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 8855301948771138011194) (lf 1564855) (lf 1564855)) (node (lf 1621361844068098148) (lf 1099000916973879352) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3309867) (lf 8117369123332002562084) (lf 3309867) (lf 3309867))) (node (node (lf 1368229) (lf 864776894657495068) (lf 1368229) (lf 1368229)) (node (lf 14698537163) (lf 8043744299713359953998) (lf 14698537163) (lf 14698537163)) (node (lf 16577880243) (lf 1004423677678944344) (lf 16577880243) (lf 16577880243)) (node (lf 3408225) (lf 9002857875967457067046) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 7748479281151949111338) (lf 1106053)) (node (lf 1053944578863022218) (lf 981894680399265820) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532717255) (lf 9150666044325327929434) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982863588) (lf 828743699054886920) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 117658683621420) (lf 7969939296925250109496) (lf 5301739535)) (node (lf 33538930286629) (lf 981902372551442476) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061472918) (lf 1004393987374891044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366077) (lf 111057654333448) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 118757994446996) (lf 1117024662070427760) (lf 1062964968028962898) (lf 118757994446996)) (node (lf 138001260044443) (lf 981897974504865844) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892515) (lf 1004418177033715754) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 9002857866071852417044) (lf 17249050817) (lf 17249050817))) (node (node (lf 8191210140627507527822) (lf 864770298930003984) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 963880284305670208) (lf 1663171) (lf 1663171)) (node (lf 110016824881924623630630956) (lf 1004411581708681284) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440955) (lf 9002857874867945439268) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 8707854088174666743850) (lf 4630683653)) (node (lf 11745452199) (lf 9298239962830412316700) (lf 11745452199) (lf 11745452199)) (node (lf 63228026216531) (lf 122608163454984) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 90166933094408) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187983) (lf 1135002774548742190) (lf 8707746011679214305340) (lf 1187983)) (node (lf 65424633258023) (lf 9297978763947629002798) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696388745191374874) (lf 945860936114782244) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304224653533) (lf 7453223277486374420500) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627467) (lf 783705503087034384) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 1117024657037197364) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 1004411580500721714) (lf 6778560549) (lf 6778560549)) (node (lf 3260681) (lf 990873288862040084) (lf 3260681) (lf 3260681))) (node (node (lf 352291) (lf 963849490866536464) (lf 352291) (lf 352291)) (node (lf 118211393167559) (lf 8855419045659984740416) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194347) (lf 1004421477447696454) (lf 16175194347) (lf 16175194347)) (node (lf 3260741) (lf 8117540260117842952228) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 783715955024183312) (lf 9002857882564526833714) (lf 11208417415)) (node (lf 1974417) (lf 100061195714604) (lf 1974417) (lf 1974417)) (node (lf 51132995625029) (lf 129757338238984) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554777) (lf 945853783786012680) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1220629) (lf 109963646361658) (lf 9002983988851651575868) (lf 1220629)) (node (lf 1515577) (lf 1135002771931168814) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 1004400584578973734) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 6936741465019331723284) (lf 1007727) (lf 1007727))) (node (node (lf 14832345243) (lf 783705505637187600) (lf 14832345243) (lf 14832345243)) (node (lf 105565801365660) (lf 9298086854736732602422) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040911015) (lf 1004406083345154104) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 7231889378995314442276) (lf 3178789) (lf 3178789))) (node (node (lf 56628540203047) (lf 864776894657429532) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490503876) (lf 1117010368754810966) (lf 13490503876) (lf 13490503876)) (node (lf 17248952557) (lf 1098989372571549770) (lf 17248952557) (lf 17248952557)) (node (lf 3424597) (lf 801732000116785190) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1663115) (lf 783715955829489692) (lf 7748479288848530505784) (lf 1663115)) (node (lf 133602945163411) (lf 1135012667535654956) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632900) (lf 1004411578487455764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8255332411) (lf 882808885621522440) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237127) (lf 13423108180) (lf 9002983993249698086980) (lf 1237127)) (node (lf 1531963) (lf 1135009369000722484) (lf 1531963) (lf 1531963)) (node (lf 1585337443753328672) (lf 122606687420454) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1958079) (lf 7305739396888977145876) (lf 1958079) (lf 1958079))) (node (node (lf 516111) (lf 7084369458605781860368) (lf 516111) (lf 516111)) (node (lf 11806492703664705601592) (lf 963880283903017018) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181262891) (lf 1004411581171810364) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 6936804524210208047140) (lf 3359023) (lf 3359023))) (node (node (lf 12349391012) (lf 1116978477548339228) (lf 12349391012) (lf 12349391012)) (node (lf 14698504331) (lf 9150566958536455831630) (lf 14698504331) (lf 14698504331)) (node (lf 9224480056519836713138) (lf 1062972122102333528) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539297) (lf 9002956955159259398182) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 8707709972986590625834) (lf 1138823)) (node (lf 59927477723179) (lf 927827290783072284) (lf 59927477723179) (lf 59927477723179)) (node (lf 999912930287337614) (lf 122608834625599) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 138554908754148) (lf 972858889278226440) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956871) (lf 136352529055788) (lf 972878681561825336) (lf 9731956871)) (node (lf 64325255864357) (lf 1117012562409111596) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426882133) (lf 1004400584444756004) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672658419772) (lf 120953259130888) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 118759605141652) (lf 6420169578360718196752) (lf 9003074076237361938520) (lf 118759605141652)) (node (lf 9224227824150619963546) (lf 117653516222516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 105014769811498) (lf 1990819) (lf 1990819)) (node (lf 1157563659344281792) (lf 8707745989688981749780) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 4362346513) (lf 9150449830861283524624) (lf 4362346513) (lf 4362346513)) (node (lf 1459212463387459588) (lf 1135017070146060352) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13429788193594314358828) (lf 1004418178778546244) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3277117) (lf 882795693897973796) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1613957) (lf 3539325) (lf 7231952437086679138354) (lf 1613957)) (node (lf 16040452263) (lf 1116988373152940076) (lf 16040452263) (lf 16040452263)) (node (lf 133605361377491) (lf 122608834625544) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 828753594659684360) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 119852807651363) (lf 7969903270327254335548) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 927851486078681134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 990896932388569124) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527037) (lf 738671709728833556) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286173) (lf 864770297587662864) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 837769591886659638) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443547845) (lf 1004418177570586674) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 1098959680724336660) (lf 3195157) (lf 3195157))) (node (node (lf 1400995) (lf 1134986279256752144) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 113263120121934) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943791) (lf 1062958376529264710) (lf 16040943791) (lf 16040943791)) (node (lf 3211591) (lf 990882084955062308) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188959098322862084) (lf 864780748316999696) (lf 9002893911361545863218) (lf 1188959098322862084)) (node (lf 32439284441139) (lf 109963645501484) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 1004392886789505044) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283577) (lf 1062947375842476040) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981046450943836164) (lf 981886984287633466) (lf 1062952873401057340) (lf 10182981046450943836164)) (node (lf 66524816023605) (lf 9298239972726016966702) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369885) (lf 882810541465698342) (lf 8389369885) (lf 8389369885)) (node (lf 2105591) (lf 8707628896098669903892) (lf 2105591) (lf 2105591))) (node (node (lf 14832378013) (lf 9150368766067990708240) (lf 14832378013) (lf 14832378013)) (node (lf 138551150198940) (lf 8855401025763917086774) (lf 138551150198940) (lf 138551150198940)) (node (lf 1108016365720617126) (lf 909832140437930040) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309861) (lf 765702103586127908) (lf 3309861) (lf 3309861))) (node (node (lf 10847144912192639614982) (lf 963856087935975452) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 1117024662405972080) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 1004423677276291154) (lf 7852679219) (lf 7852679219)) (node (lf 3424599) (lf 8707691956389057855526) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624369291) (lf 927831143905607708) (lf 8707709980683172020280) (lf 13624369291)) (node (lf 1089973376418857106) (lf 136352864600108) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426781003847) (lf 1004418175557320724) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 972880879511109640) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 113260637093966) (lf 1062957271447568452) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 1080969471201902644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876647) (lf 1099000915765919782) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 8117396136133673811988) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 8043600150440423374864) (lf 1319055) (lf 1319055)) (node (lf 12953559225) (lf 927843783457488954) (lf 12953559225) (lf 12953559225)) (node (lf 15906726059) (lf 1004418178241675324) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 8117396144929766834212) (lf 3162419) (lf 3162419))) (node (node (lf 58827026571307) (lf 7084387479601361141788) (lf 58827026571307) (lf 58827026571307)) (node (lf 15906463941) (lf 9298276019115222040654) (lf 15906463941) (lf 15906463941)) (node (lf 68727597867093) (lf 122610311299164) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309923) (lf 9002812842170206535722) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 7969822195638356869162) (lf 155653)) (node (lf 90068884532266470469812234) (lf 900825489059872796) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15906611397) (lf 1135026961187029076) (lf 15906611397) (lf 15906611397)) (node (lf 112434676557187077582389332) (lf 134153237332072) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537279621) (lf 95668450738220) (lf 882806689014251576) (lf 10537279621)) (node (lf 64325255864371) (lf 1117005965339246636) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104419557713690646) (lf 105013293416468) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846250203) (lf 909834881834975240) (lf 16846250203) (lf 16846250203))) (node (node (lf 14563860629) (lf 136347495596067) (lf 1062958370959196230) (lf 14563860629)) (node (lf 138001394393267) (lf 117661166649396) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 882810541734133802) (lf 1892581) (lf 1892581)) (node (lf 1056889) (lf 7305757411287486660628) (lf 1056889) (lf 1056889))) (node (node (lf 1564827) (lf 837748701165731856) (lf 1564827) (lf 1564827)) (node (lf 9445602264933595545760) (lf 1080966172667183162) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772246187) (lf 105015977771068) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 7305757420083579682852) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3424633) (lf 9002893906963499352106) (lf 1335443)) (node (lf 1433647) (lf 1080949679992766492) (lf 1433647) (lf 1433647)) (node (lf 647185) (lf 122606552645640) (lf 647185) (lf 647185)) (node (lf 8121147447) (lf 747687700647411720) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 864786796906020910) (lf 1062950674377801784) (lf 13892706439)) (node (lf 64324987297813) (lf 109962840145966) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885015) (lf 1004406082002976804) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245789) (lf 6125057704176870785044) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 7600761199080276983824) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 981902372551442484) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 860288695843356722) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 9002920916466635718676) (lf 3285391) (lf 3285391))) (node (node (lf 12953329821) (lf 1080973871396290576) (lf 12953329821) (lf 12953329821)) (node (lf 13490495621) (lf 9150512907644345892928) (lf 13490495621) (lf 13490495621)) (node (lf 16175177957) (lf 1062957277017636932) (lf 16175177957) (lf 16175177957)) (node (lf 3473729) (lf 9002902910864219226148) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 8707691962986127622194) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 5637570604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771729391762) (lf 118760074313736) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 882798990016725000) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161191059) (lf 138549404860468) (lf 8117513251714218213436) (lf 14161191059)) (node (lf 100617327796375) (lf 1135017068938100782) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1062954526426628132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 6936723450620822208532) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478164998020239958042) (lf 1080943082922672144) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570810909) (lf 9298023804341949300790) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449944167) (lf 105015306682418) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 7231871364596804927524) (lf 3391773) (lf 3391773))) (node (node (lf 10773348927599370608674) (lf 9150566924451595370512) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8486466157489772093634) (lf 1135020369217814606) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1974385) (lf 972888583004946506) (lf 1974385) (lf 1974385)) (node (lf 3195211) (lf 9003074047650059616292) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138699) (lf 89619862028304) (lf 8707854092572713254962) (lf 1138699)) (node (lf 63225878437907) (lf 109964048203820) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327403610181) (lf 860285395295158292) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445854497302812229816) (lf 909828284765110280) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537312403) (lf 927847087293972544) (lf 7969939303522319876164) (lf 10537312403)) (node (lf 1515703) (lf 963870381587218484) (lf 1515703) (lf 1515703)) (node (lf 139103053766813) (lf 945860936248999974) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 7305712375291212873748) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615939732) (lf 927820693310439440) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516143) (lf 7600923351756606799930) (lf 516143) (lf 516143)) (node (lf 1621357445551800420) (lf 122607895380024) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326247) (lf 7231925407792333471780) (lf 3326247) (lf 3326247))) (node (node (lf 15503646887) (lf 900815593455075356) (lf 15503646887) (lf 15503646887)) (node (lf 12175328519692063694914) (lf 1080977167783460942) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662547) (lf 1098993770618060882) (lf 16443662547) (lf 16443662547)) (node (lf 3277149) (lf 8117414160427787976742) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 155655) (lf 3195245) (lf 9002839863767970807850) (lf 155655)) (node (lf 837765199679471754) (lf 9298023790048298139676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129757137682628) (lf 8855419057754612645974) (lf 129757137682628) (lf 129757137682628)) (node (lf 112434676557187076642734132) (lf 738671705165299720) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 85771571773572) (lf 105564055535660) (lf 8707755016679445807160) (lf 85771571773572)) (node (lf 29140480991253) (lf 131948912214060) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 1098983322371915796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 107759119400968) (lf 2072701) (lf 2072701))) (node (node (lf 14564139157) (lf 1135026963804553306) (lf 8117540285406610391122) (lf 14564139157)) (node (lf 102816351084699) (lf 138551887888436) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 909832139498405930) (lf 1876131) (lf 1876131)) (node (lf 1056833) (lf 8117414150532183326740) (lf 1056833) (lf 1056833))) (node (node (lf 1826967) (lf 9297996761853464100880) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 9298239979323086733370) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 1098983325056270396) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277113) (lf 8117414159328276348964) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 972870984980430890) (lf 2483101701)) (node (lf 11142328850567594852390) (lf 8855419025868775440412) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033618231379) (lf 122607492284424) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 846766893925957640) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973577) (lf 981880387217866798) (lf 7969876248729490063420) (lf 1140973577)) (node (lf 1499191) (lf 1135002771930906670) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 1004411579561197604) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 6936714443421567451156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698127515) (lf 8855139796094808195088) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860085) (lf 1080983764853276724) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693605) (lf 882810542271004722) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 9002956945263654748180) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 8043708236831480463376) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 1116998268757901376) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 909835989198389318) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 8117513238520078680100) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 102265520676922) (lf 8117414167024857743410) (lf 4765048839)) (node (lf 12953444497) (lf 138546787024940) (lf 12953444497) (lf 12953444497)) (node (lf 48933972369477) (lf 12818645000) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950812216) (lf 828760191729549320) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161240211) (lf 1116992774085738550) (lf 8117540273311982485564) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 981880382318870574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 860280998456541222) (lf 8389369947) (lf 8389369947)) (node (lf 1056891) (lf 9002758786880050085908) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186389) (lf 6862972500923845558288) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472891) (lf 1117002670965456950) (lf 139101174472891) (lf 139101174472891)) (node (lf 7986798631) (lf 1098983324385181746) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 6567806592340562624548) (lf 3408159) (lf 3408159))) (node (node (lf 125355399856260) (lf 9298275985030361579536) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486466157489704943750) (lf 136352864600148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194665) (lf 122609103339594) (lf 7584194665) (lf 7584194665)) (node (lf 3162451) (lf 6789203551122010554406) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1171595) (lf 1116999919636250640) (lf 7231970454783723536440) (lf 1171595)) (node (lf 92487031319405306755432466) (lf 981890277923356716) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995510293) (lf 1004406080929234964) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 101162049536008) (lf 2056315) (lf 2056315))) (node (node (lf 3691175955) (lf 1116998271643877440) (lf 9002956971651933814852) (lf 3691175955)) (node (lf 16711688377) (lf 102260219002932) (lf 16711688377) (lf 16711688377)) (node (lf 1827031) (lf 990896932522786854) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 9002812830075578630164) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 1080943082922737680) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 9298023806540972556346) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 882810542942093372) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 801730900605157412) (lf 3391789) (lf 3391789))) (node (node (lf 12416508069) (lf 109961632186396) (lf 12416508069) (lf 12416508069)) (node (lf 15772278987) (lf 8855401038958056620110) (lf 15772278987) (lf 15772278987)) (node (lf 16846315731) (lf 118760074444888) (lf 16846315731) (lf 16846315731)) (node (lf 3440993) (lf 7748515307749944885286) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 7969840210036866383914) (lf 1138821)) (node (lf 8633913991695749628042) (lf 1080973872201596956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 9298276025712291807322) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982863588) (lf 846758097832804360) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154239499) (lf 119857706909740) (lf 8117513249515194957880) (lf 3154239499)) (node (lf 33538930286613) (lf 1080981565829988396) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 860280998322323492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 972892974139195400) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 972878685320429716) (lf 1135039058432458864) (lf 1098993765584797778) (lf 972878685320429716)) (node (lf 7010609527555859234970) (lf 1080977167783411764) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 972882534281707562) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 7748515297854340235284) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830097) (lf 7896071233846752313360) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 981894682815184960) (lf 1728707) (lf 1728707)) (node (lf 13429734148749317144620) (lf 909834889686761540) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3473723) (lf 7748515306650433257508) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 1062942977796407338) (lf 4630814725)) (node (lf 11745452175) (lf 9298275991627431346204) (lf 11745452175) (lf 11745452175)) (node (lf 50033618214931) (lf 107764957872136) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 1062939679260966920) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319057) (lf 102265520603188) (lf 9002893916859104002108) (lf 1319057)) (node (lf 65424633159703) (lf 837765193840148526) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696388745191309338) (lf 1004418176631062564) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141304224653501) (lf 7748371182666264117268) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111115) (lf 79168327221264) (lf 14698111115) (lf 14698111115)) (node (lf 35738221977645) (lf 1135039055815114804) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443613413) (lf 909832140035276850) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 8707854076080038838292) (lf 3293449) (lf 3293449))) (node (node (lf 417827) (lf 981863889644453904) (lf 417827) (lf 417827)) (node (lf 127007486189767) (lf 9298140903429819285568) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194343) (lf 1004423676470984774) (lf 16175194343) (lf 16175194343)) (node (lf 3293509) (lf 972867686445547556) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 89619861766160) (lf 8117450195821876772914) (lf 13355901063)) (node (lf 16174817425) (lf 1080963973643681836) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045651) (lf 134153237331976) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554745) (lf 972875381952888840) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46732801187861) (lf 927843788759089210) (lf 990895279094595644) (lf 46732801187861)) (node (lf 35737953558581) (lf 8855401021365870575662) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 1004403883113906214) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 7231889370199221420052) (lf 974959) (lf 974959))) (node (node (lf 10805813397) (lf 7895990169053459496976) (lf 10805813397) (lf 10805813397)) (node (lf 138551351550138) (lf 981884780365381686) (lf 138551351550138) (lf 138551351550138)) (node (lf 16577781959) (lf 882810542673657912) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 7453250307880231714852) (lf 3195173) (lf 3195173))) (node (node (lf 10846928735012479320070) (lf 109961632120860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118760746303684) (lf 1080983770759037018) (lf 118760746303684) (lf 118760746303684)) (node (lf 140753663541484) (lf 1099000918181838922) (lf 140753663541484) (lf 140753663541484)) (node (lf 3490133) (lf 9002812839971183280166) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11476787339) (lf 89620667072540) (lf 7969840217733447778360) (lf 11476787339)) (node (lf 837769598262853778) (lf 113263120072748) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632852) (lf 909832138022010900) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255266875) (lf 891816085010481160) (lf 8255266875) (lf 8255266875))) (node (node (lf 1499287) (lf 131954818441328) (lf 990899677141106756) (lf 1499287)) (node (lf 33539064487979) (lf 109964048203828) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 1062954526560845862) (lf 843877) (lf 843877)) (node (lf 1827007) (lf 7453313349478921994260) (lf 1827007) (lf 1827007))) (node (node (lf 10551816850932691550222) (lf 900819990696345616) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 96718788228421268288241696) (lf 1080973874214862906) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 909832140706365500) (lf 16040960235) (lf 16040960235)) (node (lf 3408175) (lf 7231952429390097743908) (lf 3408175) (lf 3408175))) (node (node (lf 1400875) (lf 1134992876326256668) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 9298140911126400680014) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 1098997069152944216) (lf 2007157) (lf 2007157)) (node (lf 3162467) (lf 1062940778773151782) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 9002857878166480322602) (lf 1204359)) (node (lf 59927477723173) (lf 8043708243428550230044) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071978770998050958) (lf 14966128703) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138555110105316) (lf 990873288056143880) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13892722831) (lf 138549404860460) (lf 8707836081472738623544) (lf 13892722831)) (node (lf 64325255864341) (lf 1135026961187029036) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901719) (lf 828752495617966116) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 1062970465587003400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 702640710196887568) (lf 1062970465587101788) (lf 1269787)) (node (lf 9224227823600260169882) (lf 119852807913524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 122606955855914) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 9002893894868871446548) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 9298023783451228373008) (lf 270353) (lf 270353)) (node (lf 1459221259480481796) (lf 927847081992372288) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091627) (lf 1004421477313478724) (lf 139104396091627) (lf 139104396091627)) (node (lf 3350935) (lf 8707745998485074772004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 7305739413381651562546) (lf 11074183301)) (node (lf 16040452239) (lf 100059182432300) (lf 16040452239) (lf 16040452239)) (node (lf 133605092909203) (lf 111063492804616) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 846767993437601800) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 119857706909748) (lf 8117477222917199183932) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 109962840408110) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 1004423674189283364) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104664395965) (lf 8707601874500905631764) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237069845) (lf 109960826814480) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311917) (lf 8855274924974350483510) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547813) (lf 972882534818578482) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 9003074038853966594068) (lf 3277077) (lf 3277077))) (node (node (lf 1466531) (lf 8043744265628499492880) (lf 1466531) (lf 1466531)) (node (lf 127007083520135) (lf 963883583377424462) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911055) (lf 1062972120894373958) (lf 16040911055) (lf 16040911055)) (node (lf 3227975) (lf 8707854084876131860516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188959098322862084) (lf 109962102702096) (lf 9002902918560800620594) (lf 1188959098322862084)) (node (lf 30240126951443) (lf 102260219002924) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327135158293) (lf 860278798225293332) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641107641) (lf 1098976173398310920) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10182981059645553156114) (lf 1080966176089964602) (lf 1098981670956892220) (lf 10182981059645553156114)) (node (lf 1405189058262908980) (lf 837769590141796404) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 68725718556701) (lf 1004410480183771174) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 9002776801278559600660) (lf 2105583) (lf 2105583))) (node (node (lf 12684861589) (lf 9297942718657935556624) (lf 12684861589) (lf 12684861589)) (node (lf 138551351550108) (lf 9298140897932261146678) (lf 138551351550108) (lf 138551351550108)) (node (lf 66528037642343) (lf 1004413779926663224) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326245) (lf 8707628904894762926116) (lf 3326245) (lf 3326245))) (node (node (lf 12282355879) (lf 981870486713892892) (lf 12282355879) (lf 12282355879)) (node (lf 58829979639883) (lf 1135039060915486832) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896947) (lf 115461539561554) (lf 7986896947) (lf 7986896947)) (node (lf 3490135) (lf 9002839861568947552294) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13624500363) (lf 89620667334684) (lf 9002857885863061717048) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 138551887888428) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 47834326425623) (lf 972882532805312532) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599003) (lf 990895278289027080) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 1080977171206242382) (lf 1098986069003403332) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1116998268757737524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 860285396771553322) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 828743702276407316) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 9150404794865009737744) (lf 1564833) (lf 1564833)) (node (lf 12953559201) (lf 8855364999165921312826) (lf 12953559201) (lf 12953559201)) (node (lf 16040943819) (lf 972882535489667132) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 828752498369429540) (lf 3227955) (lf 3227955))) (node (node (lf 58827831877675) (lf 900822190524940316) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663173) (lf 981902372551442516) (lf 1663173) (lf 1663173)) (node (lf 68727597867061) (lf 1062972122370768988) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342691) (lf 6936804527508742930474) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 8117396148228301717546) (lf 286725)) (node (lf 90068884532267569981440010) (lf 7600923335263932383260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1810629) (lf 1117024657037197396) (lf 1810629) (lf 1810629)) (node (lf 112434676557187077582258228) (lf 134155384815720) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1187973) (lf 10939170860) (lf 8707746009480191049784) (lf 1187973)) (node (lf 33538661834789) (lf 1135020364117164076) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 122605479460884) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 945863679390810120) (lf 16846250171) (lf 16846250171))) (node (node (lf 14564139159) (lf 138549404860500) (lf 990902975675990090) (lf 14564139159)) (node (lf 103916399583387) (lf 119860189937716) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 1004410480452206634) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 7453331363877431509012) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826971) (lf 8043618164838932889616) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 8855401027962940342330) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 122608163815484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 7453331372673524531236) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 8117459198623085019178) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 1116978477548601372) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583948817) (lf 105014500835336) (lf 7583948817) (lf 7583948817)) (node (lf 7986667575) (lf 765702099425329160) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 109962841055278) (lf 1098979471933636664) (lf 13892968591)) (node (lf 93089501971846011145191444) (lf 95663149187118) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16711885001) (lf 882810541331480612) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245757) (lf 6272631656766815633428) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361555) (lf 702640712344371216) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 1080981565829988404) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258149) (lf 1004403883919212594) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 7969939277134040809492) (lf 3293443) (lf 3293443))) (node (node (lf 1319057) (lf 1117002668415320080) (lf 1319057) (lf 1319057)) (node (lf 15369543813) (lf 9298086860234290741312) (lf 15369543813) (lf 15369543813)) (node (lf 16980517101) (lf 1062972120760156228) (lf 16980517101) (lf 16980517101)) (node (lf 3506497) (lf 909817291662245924) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 89620667195420) (lf 9002839868166017318962) (lf 1543577607)) (node (lf 1581231) (lf 119852807651372) (lf 1581231) (lf 1581231)) (node (lf 1089990970752647314) (lf 122610042732552) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66527500640313) (lf 93465468026888) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 138546787147828) (lf 945859282820808764) (lf 12013723795)) (node (lf 135801968418983) (lf 927837186387722286) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 1062972118612672548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 7231871355800711905300) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478164998020038606868) (lf 1116971880478507024) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723570745373) (lf 927851486615552054) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986815079) (lf 122607492726834) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 747687705076613156) (lf 3490077) (lf 3490077))) (node (node (lf 10773348923200854310916) (lf 9298140877041540218896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7896134315035445444742) (lf 117661166649428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856946281) (lf 1004421477716131914) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244363) (lf 6936741474914936373286) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2885902347) (lf 981874338628845584) (lf 9003001997752602951730) (lf 2885902347)) (node (lf 92484965266054652776169490) (lf 927847081589604396) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48933972254741) (lf 1004400583371014164) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 945857082320945160) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10537312389) (lf 105564055699520) (lf 8117513256112264724548) (lf 10537312389)) (node (lf 16711622839) (lf 1135007169977434164) (lf 16711622839) (lf 16711622839)) (node (lf 16980353181) (lf 1004418176765280294) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 7969795161945964691476) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 79170474770448) (lf 270363) (lf 270363)) (node (lf 1581247) (lf 864793388674187322) (lf 1581247) (lf 1581247)) (node (lf 1621361843598311524) (lf 1062954527768805432) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162411) (lf 7305712384087305895972) (lf 3162411) (lf 3162411))) (node (node (lf 15503515783) (lf 8855220867485170778140) (lf 15503515783) (lf 15503515783)) (node (lf 12175328513094792527882) (lf 1117005965339295822) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 1099000918718709842) (lf 16443662515) (lf 16443662515)) (node (lf 3318163) (lf 846767996390572070) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286727) (lf 3244397) (lf 7231970447087142141994) (lf 286727)) (node (lf 1053944579064422562) (lf 927851484870721564) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695823) (lf 9298140915524447191126) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 747678904554258440) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 113260637044780) (lf 9002902921859335503928) (lf 1171471)) (node (lf 64324987412517) (lf 136347495596076) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191327264458147414166) (lf 1099000914557960212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732019293) (lf 1062957271447273480) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14564139169) (lf 1117024657037197347) (lf 9002984000946279481426) (lf 14564139169)) (node (lf 138001260109995) (lf 113255335444532) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 1004413778987139114) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 846758100785922068) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564815) (lf 900825488254566416) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 927851487286640704) (lf 1614019) (lf 1614019)) (node (lf 68726792429613) (lf 1099000917242314812) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359035) (lf 846766896878944292) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 8707836073776157229098) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 9298140883638609985564) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63227757764691) (lf 122607894986760) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130743) (lf 882795691481792520) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731785) (lf 1080959579020197934) (lf 8117450201319434911804) (lf 2214731785)) (node (lf 31339772796967) (lf 819750795330633774) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696388745191374922) (lf 909832139095752740) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141304224719069) (lf 7231862348601457147924) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627475) (lf 9150287701274697891856) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 1117012562409111604) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 1004410480989077554) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 8117540251321749930004) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 9150512881256066826256) (lf 303139) (lf 303139)) (node (lf 12027736546106338197510) (lf 1135012667535818816) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584210991) (lf 1004413780866187334) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 945846088681275428) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 734172510832263184) (lf 846774593460338738) (lf 11208351879)) (node (lf 1581201) (lf 837769590141796396) (lf 1581201) (lf 1581201)) (node (lf 64327403610195) (lf 14966128648) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643491687329514818043960) (lf 846774590507466760) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161436819) (lf 1135007172595253302) (lf 972880880585080892) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 1080959575597416494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 1004396186532397094) (lf 6241869853) (lf 6241869853)) (node (lf 1056887) (lf 6567806583544469602324) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230805) (lf 7084333429808762830864) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021021) (lf 927841584434233398) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912794663) (lf 1099000916571226162) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 6789167521225479897124) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 85765396987932) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 138551887888468) (lf 119310502125765) (lf 119310502125765)) (node (lf 13577380161132323242088) (lf 1062960575552520266) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227987) (lf 6936777503711955402790) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1269899) (lf 1134996725959720976) (lf 7305757431078695960632) (lf 1269899)) (node (lf 102816619585683) (lf 1080969471201902636) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 882810540257738772) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 1062950674377408520) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 1135012670153392192) (lf 8117540277710028996676) (lf 5838921751)) (node (lf 16711688377) (lf 1080966172666970164) (lf 16711688377) (lf 16711688377)) (node (lf 1827023) (lf 1004423674323501094) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 6936804515414115024916) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 1116971880478572560) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 927851486883987514) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 1004410481660166204) (lf 7315742795) (lf 7315742795)) (node (lf 3457325) (lf 8707664933691781955620) (lf 3457325) (lf 3457325))) (node (node (lf 1515687) (lf 85767544537116) (lf 1515687) (lf 1515687)) (node (lf 13893197963) (lf 9150548944137946316878) (lf 13893197963) (lf 13893197963)) (node (lf 16846315699) (lf 122610042863704) (lf 16846315699) (lf 16846315699)) (node (lf 3490145) (lf 8707745999584586399782) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 8117414162626811232298) (lf 1204357)) (node (lf 33538124898341) (lf 1117002669220626460) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532684431) (lf 9298276037806919712880) (lf 131405532684431) (lf 131405532684431)) (node (lf 138555110105330) (lf 882786895388639240) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3154239495) (lf 131952334995500) (lf 9002956965054864048184) (lf 3154239495)) (node (lf 64325524332597) (lf 1117010363385823276) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777753) (lf 1004396186398179364) (lf 1777753) (lf 1777753)) (node (lf 68726792364093) (lf 990907372917112840) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 118759605059732) (lf 1135043456478969976) (lf 9003002018643323879512) (lf 118759605059732)) (node (lf 9224227824150620029098) (lf 1117005965339246644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 990896932791222314) (lf 1925283) (lf 1925283)) (node (lf 17249018049) (lf 8117450179329202356244) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346525) (lf 8043645186436697161744) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 1080973874617516096) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314407980) (lf 1004413780731969604) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506491) (lf 7969876235535350530084) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1220741) (lf 3441021) (lf 1098971775352242218) (lf 1220741)) (node (lf 16040452267) (lf 109962840096812) (lf 16040452267) (lf 16040452267)) (node (lf 102158438002440724053245970) (lf 122608700391432) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 1098968476816801800) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 105564055535668) (lf 8117459208518689669180) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 8855274920576303972398) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439179) (lf 972882533879054372) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224522429) (lf 7969732111551181389844) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698373275) (lf 819734300642869264) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977629) (lf 1135043453861691444) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906676933) (lf 1004413779524010034) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 9003001981259928535060) (lf 3326217) (lf 3326217))) (node (node (lf 1351843) (lf 1080943082922999824) (lf 1351843) (lf 1351843)) (node (lf 113812943986823) (lf 9150666030031676768320) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194319) (lf 108864469794886) (lf 16175194319) (lf 16175194319)) (node (lf 3342661) (lf 8707836070477622345764) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 819744752043212816) (lf 882803390479368242) (lf 13356032135)) (node (lf 131954281660560) (lf 1116992771199516716) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995624981) (lf 134155384815624) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775325369) (lf 990889780730806280) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46732801122309) (lf 102265520816186) (lf 8707854098070271393852) (lf 46732801122309)) (node (lf 66524279136309) (lf 9150548926545760272430) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369941) (lf 860290894061338662) (lf 8389369941) (lf 8389369941)) (node (lf 14093889000144529899582) (lf 8117333085738890510356) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 121506840682645) (lf 8043564121643404345360) (lf 121506840682645) (lf 121506840682645)) (node (lf 1135012671898730652) (lf 1080963973643927606) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781927) (lf 1004410481391730744) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 7969759141945038684196) (lf 3227941) (lf 3227941))) (node (node (lf 10847144912193109418018) (lf 927827290380140572) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14497161414) (lf 1117012567778066522) (lf 14497161414) (lf 14497161414)) (node (lf 1990771) (lf 972892981051457618) (lf 1990771) (lf 1990771)) (node (lf 3359063) (lf 7305739406784581795878) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13624270987) (lf 837759151358033948) (lf 8117414170323392626744) (lf 13624270987)) (node (lf 1089973376620322978) (lf 13422460972) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106587207) (lf 1004413777510744084) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 909830483788398600) (lf 8255135803) (lf 8255135803))) (node (node (lf 1761431) (lf 131954818703472) (lf 8707854102468317904964) (lf 1761431)) (node (lf 67623924949035) (lf 927847081589604404) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 1062972118746890278) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 7748461254658811691028) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 819734302656217104) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601568) (lf 1117002671233892410) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846266603) (lf 1004413780195098684) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 7305739405685070168100) (lf 3457327) (lf 3457327))) (node (node (lf 32438747504683) (lf 819740899725983772) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 9150666037728258162766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 1099000919121363032) (lf 68727597867123) (lf 68727597867123)) (node (lf 3195235) (lf 6789203553321033809962) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335431) (lf 3342709) (lf 8117450191423830261802) (lf 1335431)) (node (lf 1351112876580225060) (lf 8855364982673246896156) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1071978770998018190) (lf 105013292728328) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023543) (lf 81370839941128) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 95668450787374) (lf 9002983986652628320312) (lf 11745222795)) (node (lf 33538661720085) (lf 1117024657037197356) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901717) (lf 860288694903832612) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 1098999263142838280) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 6862891436130552741904) (lf 1098999263142936668) (lf 3959660571)) (node (lf 1548349) (lf 131948912214068) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1062954526829281322) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 8707754996888236507156) (lf 3187075) (lf 3187075))) (node (node (lf 532513) (lf 927851484065415184) (lf 532513) (lf 532513)) (node (lf 11953940565910645915652) (lf 7896134310629814681664) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177963) (lf 1004423676336767044) (lf 16175177963) (lf 16175177963)) (node (lf 3375425) (lf 9002893903664964468772) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 7748461271151486107698) (lf 13221666949)) (node (lf 96218744414351) (lf 102258474123308) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361344659) (lf 122609103093768) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440393833) (lf 1062940778772611080) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 131952334995508) (lf 909830485801779260) (lf 10134659219)) (node (lf 101717107957927) (lf 963880283097710638) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 105014367158308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104127525053) (lf 9002749779680795328532) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51131384569877) (lf 927820693310373904) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311901) (lf 9297996782744185028662) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369543845) (lf 1004421476105519154) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 6272640672762163413028) (lf 3293461) (lf 3293461))) (node (node (lf 1351717) (lf 9150548910053085855760) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 981897981886939214) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911023) (lf 1098987173548294214) (lf 16040911023) (lf 16040911023)) (node (lf 3293511) (lf 9003001990056021557284) (lf 3293511) (lf 3293511)))) (node (node (node (lf 145136138895364) (lf 109960827002896) (lf 9002920932959310135346) (lf 145136138895364)) (node (lf 63225610018867) (lf 981886979388424236) (lf 63225610018867) (lf 63225610018867)) (node (lf 51133264076869) (lf 1004393986301149204) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956054201) (lf 846777889042399240) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10182981059645083369476) (lf 1116994973108994106) (lf 9003074060844199149628) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 864791188308672564) (lf 12953526455) (lf 12953526455)) (node (lf 12839492372788973043740) (lf 891817740720455718) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105567) (lf 6789203541226405904404) (lf 2105567) (lf 2105567))) (node (node (lf 14832345237) (lf 837748699420852240) (lf 14832345237) (lf 14832345237)) (node (lf 532543) (lf 9150666024534118629430) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 1004418177973239864) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 9002776810074652622884) (lf 3162407) (lf 3162407))) (node (node (lf 11745419399) (lf 1080949679992438812) (lf 11745419399) (lf 11745419399)) (node (lf 50033081278475) (lf 1135043458961997944) (lf 50033081278475) (lf 50033081278475)) (node (lf 7718199347) (lf 122609640210514) (lf 7718199347) (lf 7718199347)) (node (lf 3359067) (lf 7231970444888118886438) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10537279627) (lf 981874339434151964) (lf 7748515317645549535288) (lf 10537279627)) (node (lf 33538930286643) (lf 113255335444524) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104419557713788998) (lf 1004421474092253204) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980598971) (lf 103361072824328) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 1135020366734786638) (lf 9003074065242245660740) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 1135012667535654964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843843) (lf 1004403883382341674) (lf 843843) (lf 843843)) (node (lf 1056893) (lf 8707691946493453205524) (lf 1056893) (lf 1056893))) (node (node (lf 1826977) (lf 9297978747454954586128) (lf 1826977) (lf 1826977)) (node (lf 17248559293) (lf 9150512904345811009594) (lf 17248559293) (lf 17248559293)) (node (lf 16040943787) (lf 1004421476776607804) (lf 16040943787) (lf 16040943787)) (node (lf 3277107) (lf 8707691955289546227748) (lf 3277107) (lf 3277107))) (node (node (lf 58827831894059) (lf 837755298235498524) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906611403) (lf 1080981565829988436) (lf 15906611403) (lf 15906611403)) (node (lf 66528306044981) (lf 1099000919389798492) (lf 66528306044981) (lf 66528306044981)) (node (lf 3178857) (lf 7231952432688632627242) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p36952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc24851e986d2178c2f3831c8ed70e2c2b9876b23c5479e0bb8181022547961b485e30bce0c5a8f1c1b300d608128eec1b723b90e8629583a08f6b1f9c3da51e182ee060408c51dfa2e2037a39fc7e70e7d477601c81cca3b714d435d8614a3b31af430b4e978f6e1d063ce87409d173a5c74f84591d15475e8eb846f08ae3a628ebce9708ba3a7a8eac6e50dce0ecc20c51d381aa050a8e8c49f09e5473e38986c6a39b16bc1b28091045d205641988351029472e3808374a3930e1c295839ca38f46ac38786f6a38b0e4427784ed0799470e0358202a2cb176c23480b90c164594136477b905a1dea08dc11b0a6214b487f411b9f3a14a47cf4117822e05e408d51c1819e112215dc363057546fe017839d237b016c8ddc7210f5d461e1af9186a37300bc1ce51b78722014405383cc84e7009c8a18273059946d63cf8773907e1dca8d9c7eb0e8b20d43a251b1835246be07b8118a35719ec33c851ca34b15f42e151a38cfa13943635195824212d220ec4ef014e10728c4c7a70fdf1fc43f75187833e0de28c2c037017e009a8c1c0f503520b8408c51778cee049417e516786d21a1c77cc5b30ded20be27583690d121bda407c5f1019e09e2400c5e10a3a18ac30c47b9852211c405c80e08ebf149c0e44731838e1ca602e87238eaa1c8641787308e3f030c2fbc03702ba03a22aed09b0aba17dc0f9466b8096017a2fbce690aba3de48ca851f0bee14dc84e866b038e1d5c391880f230e42448c4909f0e3e1a4420390988e3f15bc2e685928cd71434283821922ee459c80245f79cd215747bc81af232a462484f851f0a1a14242a085f70cd6072415282a1051e3be483a9041018609e4080815d023206a42d4835c8cd739a48409195230e42441c5851f0eb61ca43da839c8bef142c28285f71cd242042ae8f79232a461c848838b2312427c28f908b0a921c8438f866a8e4306bc3a987ad0ffe07241cf86010acd19ae734908b009646548c3909107161ee420891528bef015c1ec83ca8abb39a429f9081232a461c848838b0a3e14e484e839d0f621c8c407856f0bee15742c845f78a3e462484f8e69232a461c8488539213a14fc840838b073a1eb438f87f50f5e1c8440091830362152c8d285f70acd199e33586db0ccd15768d58539213a39a429f9081232a461c848838b0a3e0e743d6871f0fea1d7c8c4909f0a1a14240f591851fb2157402481db234a0ab42ed91a304f241028d5c1b12305461628f8e69232a461c848838b0a7e42041ce87af0e4220048c28566a32b00bc01691952101461e8c38387235546b638886c0a30f461c8d5c3fd2101469e8cb8756a30f462484f851f230e1ebc3d887210e46200440784012132469c29c909d0d2217348d4d16b0b21469e1cb9189080615028d2c38b0ade140a8d1c5d90bb6424c0679040a34315bc2ca519f8186009a8cec1af0542085c0e5519b873a16648ccc7b1232f208440751958a7e3de28c9c6930c1546362e68564a313462429e8f790a76420401a851f038e463429e8f790a76420401a81af0a6a427428f850d0a16141c10c821d200a41d41098301208207241468ef9006e057404691412323069c08c518f8432071a8c6c53d1ef214ec8408035070e147c1ce853d1ef214d484e91770a76420401a851f23171ed4394875b038d46263ad87290f6a14f47bc853b210200d41c391878a3e0e72392c7251036182a8c2c54b230707ac7ec51818c720404166517f8a1a1424180827a8f871f0c38f8753038d45f63e1882d0f5945ee3d88723101e45e62e68594a2ef08640389004a2eb14bc0198471074145ce22e80bb01c145c63ac873d90261cf22cdc67d0985165e038808c89ef166c27b8596a2df04240818192a2db15bc2cc516b89f615928b4c07122cf08cc10840bf818202fc0c951658ef620b440c40078a96001c2b3915fa2be1d7a89cc14b02aa020c8b2441d8b8210727acc4ef0b8210827aac21b1eb11b2e7aa821b1f0d1b2636486d90d951f3e0de91388013002400187cea2cb064c05f8026a29f13bc20e4765a282064a396c72d0ec91efe3f387be8ecf453c3b35163905a1f0a8b0c71f0f71001e00380010a9607628afc82d0ffd45764168766a2b71eec3e25159800e000c2b88202a2af03dc0c947d18e4a1f428aac0090002454e2a483aea2a31c84400477f8e4a1dfa3ddc7210f751f3e2b783e68f931f1c41087ce87530e3c1d4476b87ce1f243b5514f905a202a3b0c82f0ec1453606180e88f931ca43e4514b86f60d4a3bec82d0ebd1da63be88210ed145260db81cca28f0314074514581f603fc013514381fa03e4013514181e603c4013513f8cfa04b42614b6989d60fac20e417382e605bc33882ff0d3e1e3c41f883086ef0d7c1bb461d818609e230bc61d0a12185a52fcb69066a0c8452f84cb14b92da689f8b690652132c5364b6989962da289fca69227b0ca45b3513b937212744d951398186179c13c5137834203d408c51358dc21b7c0a78157032544c62358453212d071e0d781c6a25f06e4288827103d144b6897912d22623e4c1409052a25f44bc14b827f05263dc2899c6e10db204ac18c5131850a0a6c7b1512da25a44be897828b05423d82897cf81050e411a896cf7320720a3c83e512ba0f2173483d51298dc21b7c893c04f00a6064a892c03701d1) (ReplayFast.packedGroup 6 0x4a061f5927f826e1a24262527d8dd6124a93dc19724f31c2c1bb52778da60bfa93ac5ad045d49ce39c87a6a4e31c341bb526fa366051292ac1a7033213845978b21024249ac599825515fa1c341bb921d24aa1e9c24c87471652050c07b926d81a6044a935c1990e12108c58b809d0802051420d874507661fac594849909e549a604e9260a4cf047c0a2526589b22c82931c5b104611f463e887b2a3e319bc25951d18fb6120a8e5c1890231470e279869f237f206c3f5519da33a2ca28dcc07500fa453a8cec49916411fee0ba87faa33716dc20f51958b6e17528b4c3b3092545963379194a2a71bfc26d84f2a273033c2f8827a9df3004c422c01d01d10e76290839c9087022c89c424386da090a139c36b04e521061c3919a82d3188c0b4454d8362153241fc1b522c920f61c391be8e6300b439848358e0a4742419c02f23e120b633d8ef88ed701ac3b545dd86ca1772413c35f23950e861c383a090430e1c8dc48178ae6470a3f8c38922a51f9e298919c8ebf06bc3af47b980661ee23f1c1bb22d1099e0da8266838706bc0e1437986be0de2117c365045d08160d98204840f06cc10342038366080a1d8c38907610af61b182bc83b706c40ed41d78362075a0ecc1b103b107560d881d484630d94118422b86ca08aa1f3c38b07cd0ae61b182b8856f0d8c15b42fb86c20bea116c365045907260d781c8838b06bc0e241cb835e072a136c1b504d909a60da826886eb0d7c1ba437386be0dca1b8c35f06e11eae1c3839c87330e1c1cc4437871a10da1d6c38907590ebe1c483ae8f531eac3d447998f561e623c5c7ab0f1505d63f881748fab1fc43ea47478fe21d1a3cec7f10fc51ce63f8873880231e74008475d8f3a1d7239bc79d0e6d1c9e3f387268eef205c3bb476f902e1dba3e9c8270fa51e0e41387828fb7209c3ed481b906a20ca3f0c8350fc11e4641a87908edb20d43b647f9907e1fe2395c83f0e551f7e41f87de8faf20fc3eb478f907e1e3a3c2c83f0f09204e409881a8fcb204c3f2479b90261e6a3c6c8130f191f1e41087c68feb20b43fa471d905a1c723e6c82d0f991b5e42286d68ffb210436b47fb90861b5a3fcc83d0dad140e3fc85028fef1fdc28147f58fea140a3a8c7fd0a051d3e3fd850282eb1d440ba474b8e9e05d2395c74b02e9004639580108e4f1c9c008471d8e3a004217cc36105f10bf61b082fc85ff0d8417f43e987160fa21f2c38b07c910e61c68438a4a706ec9294fed833e3fb291bc369246d166e275859aa4070d9c90151eb89da47aa903c369240d483e1ca920ea30f1c348c351e38ae6478a8e0c5f1238145d61c39174a2ef0d848bb513f89ca44fa122c36d048910862778420841b06ec106421183760842107c1bb041d12fe27584be87ef0e4c1fb461d837a187220dc4ef083510662778418883f13bc20f42cb86d60b2a167c36b059d0b461b582d088830e54220431d86d20c7218bc369062d0c561b4831483d306e40f442138376084a13ac1bd04e909e60de827888930e542244443872a110a1e5c391079512562768494892713b4249449189da1242164c36b05910b361b582cc84fb06f413e4277837a09da13dc1bd04f508560dd8214879b0e441e643c987220f221e2c39107890f1e1c883c6888f0e54223448d89da1232247c4ed091d0e161b38384a4c316dc5b444c789d6131a261c4eb0985130627584c0898b13ac262524d87224932925c2e9249549162519244a41b0e5490651f7837647da407c1bd101d46061b591808e9b1d340ba525f829a064a92ec033073d3a5e74b839ea4b702ec91352598a2218523eec7890fe21f723c3c8270f0d495e0278192a4ab125c9238b20a44702e49134ec99d92488a929c23500ea0842928c73f1039493e2ce85a30a39090e37b82430325493602b85590799027e051809f004d0e7e1c3839ea4970dac31780f505993fb638684f2888b0e542224ec9a4963b242388feca497117422c8ec6a4930cec923c4d92439491607b9224a487047c0a1524188ba439a874c47108ba43a20b4c705247a10b43ef87e1107e20d43f487d923a205a4241523f8e0a127c26c922d03321fcc0a187498f561d2290ec19f243948f60928677247710b42595239834e044291bc67f062d48169028f951d5e115c7cc523589da12a2919c5b50b661472918c36b01ea0b22917c7ed104b209c412522d83321364279522b9e6e43e422d9110a4531b6c37186c0a44f0e1c01980df1d2e0e7a222c5f10889489627686350772124a911cecd1fe6116c7f85221991e379c22d8daaa43f3c4c865845b216911160678444a43b1c34279918906ed486e090842d0961486601b859686330da418c521782ee0604088521582fe06340885213a41648460d0818102c9483e0628446a41b13ac27684408aaf155c2a986f684d706d41354e8988a2116c744520b83420442904c395018a1112903c67f063148167d68eb508a63ae27d6c46d08b63eb277cc7111df1480e3898384a4030e5422251ff8a92012c2b391fd80be47ee40387358fce1cd22eec091046115362a685dd0566140c0ed872d0ff90c6e1b4831aa3f30da433f831aa3ef161403e8212a3eb1bec2fe869c839b06dc29e81cca3e714942b345bb8b7e16ec28e439b870e0e6a8f8c525073d47be37186d90cd147b637e869ca3d7)) (q (ReplayFast.packedGroup 6 0x4a729a8d2bd22594d3e12b934d834a0d441759202a6972a7c56c8b8b16be07dc194934984b63fe29a3c2ff268b4cf41bb5343833e4d060fb83230cee0494938933f85fe4cf63c887a0a6634ce499892ed267701c4997533988061072998cac90112095c2d08409010606941a89203042207bc0f884af26722a7c56c933117154ce69999337266210a44c553378852256a999c429128d4cc619481f72032403c7a88fc70a4e00d42a588c391861eaa997c57b04212b261298ac8a5e346d411752ed869e4bc25bfc19f24e12b26388824b04a22b244cd894712b6067c99089af0132169c27385d50dca1b1c18f834f24e2262c976879e9593169c212825104961c449988ac926664cbc5bf867f069e4cd627386c6a66746545d24b7fa32a2dfa564d19515914cc68ca8a84a65f02440ce8711064607dc938879f0ee608bc2d685d4a58f1384963532d934e10945e1532b8256481a994c5e70c314c9e08681f2a64b048426991d2a647060c929831aa39b19dc8e64b29823e19dc26782ff16520512960d2c1026209d298dc5350c294bd602481daa583203c9608276a5df14248ee52d98b06084a96ac66f0d3d4b062f784c2a57f096c8bb52bd818609d2958c10109254abe07b8492a37f13cc8df869c82e707dc0b951cd83ee473459082fea547179c8ed529b8c4e0aea1f9c3f3253304d4262529787d62cda8b2c13103252cde36c86dd166713140c1914e965f4a7c0a24b298e8e1e5a590c7910ee92c5e01b808c95fb03dc8b44af1824212ca525c183098925be8a887f69187159c460d1510f5d12be5909323166e2c2c5258af1161625bc2578b370e224af23b2c6e90d8d12be4b78765095e05ec0d28b2915f912be3b284af12de109458b8aab11862304045808325622bf45948183014a4a640b24b299616067493887a110361e9c3ce87ef0dfe109458b85b724c2453c59784cd25363fb2590caf112dd2c2e59992c10ec9292e525833d25dd12be2578af181121d92257c4af0eca4abc2738b3715fa0cf452544af8eca139c59b86ff09c62cbc3378b2109924ac457e819f243a0ddc24c87a70f422ca4585879d10361a7422784af07b64afc214842516662c5c2db83b3083127ce8df84f28ecb1d9459b916513e64ac457e81971556292c19d92710f4e1d1c94b8b330e22169c36392d50cfe4b645785297a5622bf44f9929714960cec04080870eca2cdc3869165032e108c5858b17013a4a8c98084cf165e0fac944914f0dba4c6a3b2c9f325622bf40cb8aab22ca0cfc26d8d811b061c3494b88c3118202d4059808701024c0408e8764a4ab0cec9805165a5622bf44f992f516164594264929724aa27ca8cec585229d45964f992b115fa065c59b928b0f4e1e7419f84c9252e48748b28b3304a64a5a8b2c4c908462c2c58b809d22ca467420d52898cfa4a2294bd29712de4c8e214842516662c5c990c71125754a5e59b896f13e64ac457e819725161e9c3ce87ef0852109426d8fed16664a5c585531f8f3a0484337817508f212ca98ec3b708354c6e46188c1099e4b5459784030262106c1db8026a633169c2ea531781ea045298ac5070a2a1862950c211041a161495053138a724522988c1a102c94c3e3ed87eca61b0edc20f530b8d8e4c2637285d4a60f47dc206530585d60e12981c42d095d4c061bb92ff828a4bf63a387a6a5f74ae41cf52f981ee125297bc1270252009a97ac33b14954bce2f29208a5e304ac8fc52ef84a22bf2976c1f70ee64b8a975c53b0c314ba636d86e30d8d4b9e31886f6a5cb17ac37b52e38b6208ba970c03d22914b7e2b392dda2a21d5296dc58304294b6608f832502894a2e19f928aa5530ccc95452d78dd6091296acaab0992133c363867d165d4b4e08f867105fd4b0e2bd820ea51f14ec1d44aaba586094c555515789da455a932c70125a12aae4b792c324ca0c7c0ce842516162c5c1288afd24e21e9c3cf87a10f3a1e3c40d928f166e139c555528fa5860944932868d06aa04ac96a928f258616dc1288afd0e1a0c7c26692d2a5ab4b0c2db825115fa1c3418f84c925a74874590929b093210641d98b28a5a30ddc34f92cf90361e82966c0e725312aae9328a4b069e2bc4961831f258e2cbc1258677024a2aac965c1f705fd4b263ed8484a5874b0c59952c78cfa4b160969288a5874994960c429257f02244b752a38242047c5978af10cfa4a8a959d1511019499695992651666094c388896f257b109458b92bb8b4e4652932d2b3085225bc1279264a5731d743db52b78312044295ad143059d4ace1ae92b1849e4abe128896f08522cca956c689098d4aae31380ef09094aa608f84db033249ba953c0f505994a962848278a5470fac950c13709894a7e3a4883aa53b049433b82fea4ef1dcc3c79277045d4a6e1ed83eb165e19bc257869d089e2c8294cc0e5004d4a5e58b85b722ca10648cec3b3233945961ed83eb22ca2cba94ac17b0312044a949c0f5059d4a46041820ca51f2cbc34492888f131d1c3c4528d87d61302945c70106ed4a1e09684c4a4d715641e55265863e27cc57e927b0f4e1d1c2118b1724d649944f98afd032e0d4c33f9287023a0484597928987d61312943c31f028949ae214896f16160c7c26484e1165e2c84090926aa50b469c2cc528387d610720b9c6710d3e05cc4188773045d) (q (ReplayFast.packedGroup 6 0x4346be845f073e4f646184dbf806a4ed46df8c5500964f8a9ffc6bb0c354fbe9fb93b51a9a4fbc6a29401006a4ffc0e3540186d20d9c6728cfd042e4dc469453ff8a6a1d6c3aa87b522a20e7c9be863d0c32185c2f286b91a72114c6a04d25a7ee0a3c14d81ef1a494ff6653828f1a594fee97d81c8a7f3116c91353f786d20dac1b693f584ee09d428893f3803a07a29f8c36906d636a466b8d2ca7df0da41b58d3119ae36fa9f6d3b9038d4fae8a88564a7d31d740e353e7a76a152461c53e58dd20da4379836b06da4f94287858703d2006c10653e586d20db410c820f18554f8e9e687aaa7c300bc9eb53df8ea61d6c3aa91610e6a45449eec7f100ba4f6e2138564a7b300b42a4804b06da0d9c3db87af0e6e454402e85650156171412b53d780964ee29eac36906ce1d7c1468287191233c46c453d3805a012c397805ea7a30da41b693cf8b0a01f410a53cd8f6e1cdc02f53cb805a0a3c3af53c9a5ba15929e3c5710fe94f1639f80e0a78715cc1f353c18e3a4efe3a981c8a77b07bc088539d8a460a449ce52df8a4e4b7c3af53bb851e07229dcc72300bd4ede05c828d27014e762ed939ca76b0dac1b693b38ab2015c0f453b180620a649c053af8a1e006c0f453ad82ba1b128b6c52d0396469c8b653ab8b2a20443ae81c4a75301ac2b983e8a74f175c21c53a58d7e4e8e0b18358a743058c1b48367273f1af41ac539d8c8211a4304539b8bca184a9ccc03101bd4e5e1b4836b019e17c413e53958e8e1de22c9d1970b251da60018005040a1da41364cf9831605f40884cf586d20db49c24ce586d20db49614ccd81be49443044c918a7e4772613cccd184e32440c5817d03e2044266bc5e704ed334629c91dc999b309c648803d199a4c4c67a4ccd999a339467c836b06d24af466886e90dc20d9c2c4939519ae1b0c145869315fe27d41928af2a72b33349c9c36906ce0d4a666cce506d60da495e8cd1184e324401e86e90dc20db41b391490a0e14e41078cf5199a4e4c0b086c106a94e4e2c48cf90dd20da43708cd70d860a2c34982f515e533966138c9118bb00f40e64c2799ca3344613828719ae0a3462e939186d24e3e1b38cf182ba0d4a66dc6bb0c2d309e6788527184e336c01a875f19db1d6c3da87aa99d3057c89247dd8d72185a15ec7dd0579337e2f286b90c35309e613840919ea33b467885270de61b84016875f0eb61d5439a9151271a017c0258cdf079e33a42ea85cd093e2c7a9c6c5cd0ad54e2e4f589e9064e27d29c4c36906ce0d529c3c641095d4e16038820ca703037c8b8875e99db33c49c08c27005a1d7c3ad873f19da33e49c1c53b26df00ec1d44ced99e20bc4257864119d2043462e936f01be11bc676840519ea33c437986e10baa17345845381837e07ca9b9c03126e54dfe8b881c8a6fb15248f9537b8baa4de61b6836704ad4dde2439208a6eb177c05e843699cb0da41b5827704ea203c95e85e7016e339462e8cf908ba0a94018853126e7477c0e453718d760d529b7c36906d602dc05c827519a14db619c8826a6d70d8433887f8a6d34da457a832715d54da6196833916c54d9e19380ef0c4e096c16a82bb104e1e143cf4bc1978210a4211899e978326942128bc0a6cb27b4586833315d54d8e01a918b07314d8621e8494a6bf067c0ce8990a5cb17bc972535d8ce21a7a9adc0f702254d6602f872303914d2e024802f00be46ec1cd5349826e1a2426151bf8dfe46fa939d27306f14cde08f867105f90af631380ef05794b4e1a381f725a54cc626d81448ffb1e443fe530d8a660e7a8c2c071037646125e1cbdb08462f0a938c423142949be0cc8121099e467e93784f2965306645944c139826429432291229827190432390a89823040424a4bf78c4619325f9c0cd0192064a5afc3690256064a564c0a50b6e4c32555c12b063526e609683f1098925f65f384251371244e2128ba490db2fcc21289c490872b245fb808926aa4ccc4d792c71086244c21489c510da25f41a88aab16be266a4bec843085202245fb8ac926aa4ccc4d7891310da262c96389c509ce12bc1948b5f1336069490191cf048e0b7c33c867b266e25f413b820f03ee4d225afc98b06521c240cf837726821e7c4ad878f0b82107495f91f712fa2c2e0ee824490db4b1c4e2886d09ce19fc1a7812b240e1b1c8e786dd1336107c1d989bf238212bc4dc8335099610b4862491390862b2404489af258e4ccc05080a5014e4cdc2d784290306023c273886b10da2714489898b069e467c903491383ee19dc092822f0eea1e4417f83291615210e5648089135e4b1c27393331222244c4e48c13033a210c0c180a1014a029c56c8b5f233e481c5c5820d03ee301c25784cb0652405a5afc34f06a22e2c9a08bb690872b2404489af13924ccc9aa8bf7033a4b1c6098913122213bc273808301164cc41b6841d26ae0ff41f683b7004e210c0938b5f069e4c425afd357076630441d585c11716084c1238245176e077419183d916be49c424b92c981de189c96487a2a663067456c919d25da2e2c9a08bb7034a0d4490191cf05be19e425782772695467610885b923392fde9988ac9011226be4d789c9084a2fda4d7c429084626ba9abc5c1014e107a999d333153d4d564d3842917b5467e0bd81650116467a94dc0ef25354d4e191929d83ee) (ReplayFast.packedGroup 6 0x325465f83551966329c62c845b0dd20da437a86e106da0d9c1a98163227e32ec3608403195e12b45c18acd03ee2a2a65fccc91966329c62c817d030a328c1518d99197e33142058cbb02ca1a5409f89f49b331ba43708d958d86102c3624d9186d20dac698c27504ee005c2849148997f11c4019836906ce0a8c3498c4115e62bfc40e8325278932ae65585230a5e3682655ccab0a4a34c2655c25927e107f60df9403197e307c0fe9397190a37746988035195534c66768e049a4b15c42ca4d1b873e46642ca47d18fa210da655c2a5195533b61b4836b19ad32fe0fe8da09957072422e80bb23bd31462b885990666478a620c45d0bb2464a61ec36906da083a60fc36b06d24af20fec36906d64af40fe47f18092017a304c6430c1107f63f8939706d20dac0fe8c79183e116466b8c8c98571f0c613c1cf03e5307e01a83870f86307c02493cd10652ad601a92fb0ebd07f63f881fd006a1f0c3af9397156a31040249388956b1d6c3da845b073d07f63f88035070e1f0c2a5939703620da41b5836d054a09d413b80210bae14542f382151a42379422d92fb038e0e7c3d687f503f607f455a47f184b20da41b587f1257a4fc41528c6e8fe34e5c6cc838d0f86152c0d8836906d60db413a92bd04ee008463785d70a2a00c410a875f1a0a1d4c3fa85710ae636942018d948f871fc462887c3006a00b46e58c348f8732ac6158c270f864fdc6a447c388121fc43e18527037e309c692875f0ea61d6c3aa91610e6a1ed48a88c3d0fe21f0c2938c27276a4f7465f8d9098a31fc43e1852719da3144684c02d038e1d4c3ad875522c21cd48a893dc98a332ac3f887c30a4e06fc6138d0918a2346c3e0875d038a10246924d098f8632ac3f88527038e1d6c3da87ab186a10246284ced9856309c9da8d30995734249e88c2b0fe2309c1fe8cab04324fdc67e4cab8b1232ac6764d099856309c9da8d091a634fdc6984dada34e1652684cc2b0fe21f0c2938c2726821ffc8b08d09256615bc9fb8d349a131f0c2a485890fe2309c10c93e5275e3434611c04b184530ae3f887c30a4e36dc6848dad038e1d548a8934118560ff42048e0118a136b661583fd081234246db87f10f86149c61393b51b7636b49ecc5cd0ade4f562ca93e910214d062a4918c9a131f0c3f88c2b1b96309c9d78db70a4e4ed437986e106da0d9c20483fd0baa095c0558e01043234242a4804b0b9a456e02e9155a3f61592700c7c30fe2309c9da8dbb27a6373c2a4804b082245841d74dcb8fe2309c20483fd27ca3142676c7f10f86149c61393b519da071c3ad87350f6a32fc3358d9099db36dc3f887c30a4e071c6db87f10f86149c3ad87b5187b1eac61a4c2b9b6e30ac61e8c350f86309c9da8d910a921fc4293804b27be071a61ecc2b1b6e1fc43e18527038e1fc43e1852719d930e695c875e985736dc6e58c27275e1fc43e18527276a1eac3d691631c0230e4615821918a2100c61e806b0ae610441f34e018f6e1d7461393af1b6e1fc43e18527037e4ed49ec875f1a12349410c93d49b97309c9d787f10f86149c0df93b51b22341410c8da5080634946ca875f00d615cc20894190ea536de3f88035005a30d42048caa9a37309c3e187f1005a4f9c01a8001276a10246c8840318463652655c7f1005a00d43e18c27276a30d461c8c5107fa002461e4c4d87ae0ea2611c411075d1f0e61393b51b6e1fc40df86e906d21bcc0c7818506da0d9c626802d22b61f0c70084090816100c6928da1098a10846e583d3197e104455d8bbf171e2dbc3db819f0eba4d040e547c38fe2309c3e1821922a91f0e626915b0f86368465f87b70eba32ac3f847c39846456c61393b51b6e31343f8802d07fa372c208941f1a3601ac10c83e70f861fc28adc7f1037e500c29684091c0145569d78d1a997f1fc401687aa995700b40e34c238ae215bc68d93d11b951fc6a0d87f080131044004915b22a91fc66118001184e4ed465f8cab27fa329c3f8941ca6f71bcc370937a9847504c61393b5275e506c65f8cab194e3254611804b0fe150862a48564a83f4ebc61352b38a4215242e6856525661652a0ed3af1929506e0f58c26a833458c1f347f187fa10246578cc50ade104403587f1282f456c1f3541580260ea2a09cc27282607ac65f54138a4a309c9da87ab0f5e45443db87370f5a45840f58cab18464f76025854927b950462f29200a81f1a44420516d8d2e45b2a06cced03914ff601a93fca817145410a5409853607228dec02f237a0e7aa03c7bf0e9d501601793cca75f0da41b5836d041e4ebc1065403a806149c2928ca6a80736842998cbea7fb00bc61153ef88e2488a9c4c03126b136fe02593589af3145430a4d25a7ee34946538d2d27fa0a1c1408da91ada355435d8d789a4b4fdc9da8d2519563264611802f009636fc664828b19464e2435f8cbb08d64f341cf4dbf9a4a4fdc64c8dbf193e4fbc62c82891946500635d9388a7df4ed46558c23009600bc65f854903161bbc0868493196e35e435c8cbb08be0e7c3d69161076211dc9798cb29b7f0da41b3828504fe33246b8d3711945349669293ef050e0a341408dbf0a6a50049c48d709af30bc430b4d71806a4ed46c28d711aa231ac0868d7d18624f641cf844d0c3617946bc5401806a4ed435d86b91b0a35c46a88c6b1b02)))) (q (q (ReplayFast.packedGroup 6 0x67c386866f099a0ce49b692cf0d39464e3db87370cd5382627684eb1c1145e62f2920c9c1303142214e05872a4702700c16109d137e615281c89bcb14e49704de18dfe1a826eeca29144713345114dd38d1204dc18d4dcf8e0219bc9684d1b8a56346a6e5c05724d536ee26b85fb106a48bc3264db7a4e2283a6d2c7150cd1366617282ce9b1323042b24d7597e648026b3cd67051e0a447064d679c220a947144d5b8a2a084a6a4c73f01b5351638a86611a831bac2ea4d3986f60d5269ac67d097d3486119932e9a3f149c0e34c618a424d0496e81c684db31841364d11821e041c0c94d0d8ade45e267ec54b00920762664c54900960eba64ac56f07cd308e2a48c22991b19fc3614c898a964bd2642c5490acd304631c8c1099030f641e24c79806a072a63ac0bd050e09b463081ca896f179425b920e98cb00d49864ab58a6600d40e4484186d20d9c9d2439d873a210455a8c6e98c31dec3a94ab583fa34b405c87b9051a00c41b4836706a604ec06c940326fd21061ce87b903fa2102557c65d23b121061b48367155e2104632846d08e2350464a8d4c90832abc55a884118c211b46424c61955e2ad44208c851bf211c49d08e0490831f0c2a58c611082320463a93a1191931d62998035070e1f0c0d885db051e07243a987f50ae6100463a484188d6114c22f8c8d18f231f42f28c2b0a6600d432e861723b61a346448219108131862998035051a02e40e4875b0e7e4e4c09d80d89677065c9804ab599ea0da41b38c6108da11c468b8c951a412abe67a8aaf18c233d468f8cfc955f2cec5578d4518ca35341528ab496772abc6648b3b0a6600d46884cc99676321455ac53315692cee147828d19192abe299803506d20d9c6868aaf073e1edc3ae8cdf04320d5435d8c88955f01ac3e1836d199234d414680b9155e2a9c2998035070e06c40e893c0955f0da41b5836d16762abc0fb8a529a6b0da41b393711a91343669c8533006a34d463a828d017234346e7821918d53436299803506d20d9c35d8d0c9a7333242018c891a92347e2998035051a34460e480b923bd34361ac813b1a034dfc0704563817a158a66fc533006a071a664c219197f14cc9b14c9582c64e7a635d2fb0395158e2ef8438873b1ee40fe85631ada31ac64a8d89006a14cc694828d03921d6c3da8387073a3612655c5350c35325663580350a6634a405c828d03921d4c3ad87b51862339468083870f8606c4024871d00d635d41cf846d080236020e9c7c303620da41b681d303a21d4438e856d042b019410a4c3d8172036259cc36906ce28fc5208325139d158e3dc81fd0ac62ce456ec21715b92ce60fe8d2d050e0da467a8b391a092b7667a8d048ac70da42b18add18ca0a1c57682f519292b761b48367053e2bb457c83231489158e56e8c6508e2353422d8d390bca11b46a0829f0a6600d40e487570eaa465c8a88c3d042e158c34686b91a9231662b885988ac71f0c30b861b0c7a14d46a28d490a9617342b14c3d99ea33f256ec7c306d20dac1b3828718b2325422d847108da119c61e82af15b930f665f8533006a0da41b38cab187a08742b781cb0eae465c2cc8a3f198b0c9c5204cbf99ca34846888d17197714d466f4c3d9c12359c6f08df11a3e179432e8c9f187932ae65593d1187a374c6e28d5b0a0e1454659c65d0c3132ae68b84011a19327e28386189933197430b4c9599ea318262cc28706d2085c59cc2f5147d293e3d4882a8f7307f464c8ca7149e327c3dc8ca3167231640198cab08b611c42338cb3199232dc2f2865d0c32185c28f85070a6a1a3461e8cc5192a086c420c571108132ae65182890172329ca019226967f18f42b34b3983fa329c52787b91946327c64c836b06ce2ce40868cb7167e32ac12d8321168532ae653810d196e2cfc651836906ce2d9c19a8a5c967f00dc226845f19552ce61b487b9194607f464c8ca7149e327c67a8c9505ea2bac566c10d07b12076383864d10561ea41bc47c98e0e0de23dcc1fd1932329c5278c9f0f7232cc05e85df159a0da41b38cf506aa0d4c64a815d02c6316440e87c91989207637486e10b122cfc36047b9997e2b3405c87b9103a2cfc66485db05222ce259fc03301722b341b4836706aa0d4c59f813b17071edc3a080da8f7300cc1b483670e7e1ed43dc8cc906aa2cfe35d83a119891ee61b483670f7204ec1a94b398a5e00cc1b483670c161a341ac813b1d2e0382566ccbb08b6113462c810d196d293e5c18a4f1b320da41b38b3918b211b45664b3986d20d9c0ae8358949f366464c87c3055e0da41b58367194633d464a82f516722cfc19e8a4e9b3332646cc8ca304fe1f0c157836906d60d9c56ecadd15be0c8c51e4d999b3232ee659836906ce369465d816306a536962368cbf98b200dc65f4d9988b2114c66486bd197536461b4836706b135c62838d78997f05748a34caf818a33a2655ccb31976057c8a34b8399321f0c1578b830a5614bc6628cc919ca32541b4836719560bd46b84cab86d20dac59d4b8399322e0c62c8cab06d20d9c13f8cf1194532ae3e182af06d62b8a5c1cc99017200cc1418e9701bd1bd639687b683fb07f46558d910de91f262058403197632bc0358573095a10e43e483e8959b4e8c65d46f5a72e0da41b5836d06ce09d495e8277016e008428a85e7042a) (q (ReplayFast.packedGroup 6 0x5741ae835b049e2c5c2cb8021146b09e418e49f98dbe1bb401e81cd03e2198c02d89f9146a382460a8b5d2836132c6054b5d80b613bc2568b5d1b1e190c5fd8089084a27325aec05b0de21b7ca1e8e0b1baa4f945ae8d22a87b190c22a8c0a982b354c6af8c15095a357260acd6900b61bc436f93e519fe2d762ea821b0b9a2a8251ac17f03e21b7c1c2803d039a13ac60a8bb51c12506c51a8d6b08aa301251ac18d0dda13ac16c944d16b927e60bf81f10dbe0e1401e81cd09d650f44fc8a2f182a2ed419d8a351aa527e6a1e817f03e21b7c1c289f91ad2354c10d8cff27ca35742568e091abd27e626789f8946b190c6c749f9831a1bb45068a3505b227e4a26c1eb1b31512e6e884ad1bc551266418cd119164e8c64786910dce1b7c360805b0dda512426581f118d2198c3218c0aa89307c4647805b0dbe1bb42758c690cc6190c60a543d89d650f44f14563895a114c2b14a87884a2a1aa23d17918f51d263a486d6a88b23048f954438a4245ee8bd87aaa8831804604543f89da13bc2a5854928551cc60248730a87b133c54e543b84ae07bc12254398a6a1aec9b8543780420054074543588221d2aa19c521231950c63aa9151231950be09d84e8a85b191c4d7542b9b7a493467b542982c213ac9da542780925012a12d1512681508e29f9148a83f0434650541d8a961592a0dcde70c86357aa0cc57b0425462e8c587aaa82715cc3fa54038a9615249f1cc93249a32b2980c19f0e1a0de48c48feca5a30f3c089525180924f8a913c4ed09de152c2a48c5f249a31ca8b9d173180536e66dc9173899e289a703c4cf142d380e27584ef08222efa6b2c6df0dda359491a4d619c06190c3208d609c0737dc3238d6a9bf710445f14def89da13bc2a5854919c649346d74ddf89da13bc2a585491b9b33749268d929b7313ac6014da389da13bc675924d1b65361e27684ef19f649346e04d65821a198a6a3c4ed09de152c2a48cef249a36d268ec3ab07ad33061788668990f129c30b4c79895a158a627c0c304f530766bb828719c6357469b82bf0f9d303e2998c788f8b13b42118bd08e9701342a783ae88fb17649289172886b13b42758443241a007428891c480d31f6c3a5405b9c06016c6d1852b0b121bc436f84ed09d6175423e80690f8a10d46ef8395238245e470484431a8e381c64380b70522489a21acc0f086a313c701805b1b4614ac68e8dcd0ade0e2c27684ef005e20843d6916307ce10446dc924d19e606c4024871c8f8b11f4701805b1b4614ac68e8dcd09de002c1ef8be5085220f4627447d9c06016c6d1852b1a3a37342b78c0f2602321c7048ddf085a313c01788210f5a1edc8b1873707d2002c02f405b880e016a034c4ef09d62f8c37886df0baa4fda02dc0691bbe016c7038e030b1234746e686e70dbe13ac6fd86c108aa12b43488c0488f715bc25683e480d338246438d1d1b9a13b42758443241a007428891c51b72104402d8e071c06162437386df09de101c6fd86c108de1a445f4405ba5a217d470185891a3a37341c58c0f183a1bc436f84ef1b0e37bc6278cc1190e485405d802b05a6197491a83cf0baa36e423e847b0822012c6b287cb0f8a1cdc3dd805b075e02ac05780ad0a0226bc008864f00d220943a54d659b0e37bc66092150cba48d468e8dcd079e36e42088e030ade0f9425684071bf5330629d8c4f1c0600fc08683a91aca129c1e793291b72351c66093fd8a5a00b41408dbe9b0f14ec607818d09da05fc277849708ee36e49268cf3189e044c08c8049007e4fc48e2801d01d2361c0168cc198ba33026c3ce0300be1c843aa8c5d198214b40e3821d02ba361a9f8c51105e21862701ce0309da13ac9f88ddf072a4704704844322f2351c64380b71c0e0a442058dfb08de10246d1852f244d4fde2118c00a7e3380c2058dfb1c0634746e684ad27e2114c2048da2a7e313ac2778be3084a108c4da825318014f9e1bd835ca5c701048a44d1d89da13ac68e8ddf09de4b8c1fb802108854b8e68e8ddf0a2a483268ed3e51a3a303c27584ef080601cc701840107fa0fdc2b88dfb1b46143c28385150a56114c97193e7190e02ec019839f0f6e1ec43a0919701be4774660829904320a946b285991c0e19743468614a7cf13bc27583fd00e60fdc2008dfb1b46114c2018e030a56145428393e51a3a15c4627802f23921ec48cb93e70d1a166410c91dd19814b8e27684ef1bde320497153e79c064f9c9f486910c36381a9f4c4eb1452133c60253e79c06057430d8d8723ba086c6608d871c061b9c36f8e070d860a843498a4ca7cb13ac277807d0b0a0fda9efc0c3279b179c13d53c5831a4f060bf8112a76b1af427453af803602329d2c8130c094e8e29e91dca7430c041aa539f89da13ac702539386020d4a9bfcc5d0d814946928860aa6e3179c30d52e388ee36e2935c09925c5303e9b8926b0de21b7c2ea85a7081637ec27684eb26fe132c26b8c0ea6ff13b42778be1084a26ca9b8c25324d54bc604c85b125e14c06238845b1c0e4b468bc8ddea57f19dc3fe92bea4d713b4277926b1bf6102c20384011c06368c6e6852b2602108c2148bbd25a20f4a980c4ed09de2fb421284111b724b469268c4f19e649c6024883ca4d7303427684cb17fe13b4277842317c1303627684eb09de30342118beaa3bf) (ReplayFast.packedGroup 6 0x15ec109859702ba0c623b4c05b09da13bc9268c630a9234cc14784031bde13f427d86e7030e0c74685806b1a4635cc17a8217040a1da48ae87530fcd348e0ae914a8ac7016c691854b03ae15246c385430ac6140c0618d610bee149c373818706364af415f8ce1199e33648e282170542010c61481c51c0700b49dc4d6180b6152c2a48d870a86149c2bd8e0300e2338410991c50602010c66c8c29054200b49ac4d2380b6158c28181d71ac246f467d84031baa4e7c6f3838d0a4e06bc62b802d0092017c397877d03b2322411282ad0c3a4cec2eb94131a4546f62018dd5273e379c1c6805b0a4e06bc0e782bf1c06361c30e8d230bae15cc3fa93d318ad35860f78d609c070afc30e85150fc535862b1850303ae016c36f86ed021a19848de857b267601c411282130602380c6b0802d0092017c0ec92358efa1cba6b0cc471ac230ca8dec2e501861b9c0c392bd0bee0c6a701ccd919d63586150938698f300d49fd45638a06075c487805b19961cb42b1857b267608943f18c930e5a148c0868cb9184a19043a8c0490ace457c0ec472d89da13bca014563880632c464b85730366148c9cf8cb50bb20e3406187510e5a17dc06186e7030e0c6c95e827b055a0afc2888c9303b6010c02691c51959075e281890f00b638242b18cb5080610242058cb1195232f4292845307321eb43be87cd18f2326c9ef87cf1c060afc649854b03ae1b9c0c3933b1ac20c6a8c7c0710421075e3e782bf19260ab40eb4e038a061f3c2f393df0dce06340c386ed059e307418d8c638af61f8a60ec53527fd158e281805b0ac630742058c631ac60a041498d430e3e360a631c4090816367c01a8e091bb6149c0868deb089a0e7c3d6877d1ac2102c6a386e7030e360c1438d4327be1f3c18d82ad057e15ec038821103ae33ba60ec56300b6149c28184090806380c6318def1b2e00d4229839f0f5a1edc3d7877d0eba45448c78d5d1ac230746bb8287038e34dc10b87cf1a1e0ab42bd807103ae08428c7cdef0a4e0a0414985671a6e35dc31e92a29c07016c2938e090dbe1bb46cd80350f561eb43be8c811c0619a46af8281052634ec9518d7a9c07016c6b08e090dce061c6bd82871a764f7c3e7831b055a0afc2bd807119ce08442a581d7844a075a6b0c6bb191705749f34c819c1204346af8281052634ec38f8d7a98c712b4204805b0a4e13b427584ef1902318c1ec8bbf19160f1c02184f11b3a311c21291bc991712b42788e031b65318e2298c629903102427584ef19022f245df84d717b2108c2d38bd498ef31dc14082931a553206281890f09da13bc08683d3249a07ca63bcd53050e349a631c44b1b39317e5f184d717e9158e02d85270ac2158c02d84090a4e337461b89f9805a01249ac45638a0638242b189f9167f10246cd49f989de13b49268563080610246cb8d930816367c25683d31c05158e02d85270ac300d4a064503921e016c62d8503191615842b1805b244e243c62d85031916149c2048c71006a1eac3d79151167d158e2018c77081231c429380350f561eb43e6840b190627e42f285e718f6158c63349f98a6a18622b0cc8f0a06322c02d890f18b615842048c708ac327e42018c770716149c0d79227006a1eac3d687b70fea1d742b6857318c601c410981c9051e0a8491a8c668a07016c4878c5b0a4e4a9462f8c8f0a0631dc9f283fd18c610046388219190600d4a074503921e316c0d78c5f00b6149c9529227191e27e41c58503232e1fdc8a885cd0ac21644640869118e2101c6414c5fa54a016c4878c5b0a4e06bc9138d610a0e14ec6388387006a1eac3d687b70efa1fd43ae918f18c6347c10e8c6d0fc6317c0e4807104260844112830118ce097c0eb518f8a4e463a9bfc4eb09de01cc1fb52a58ade15c463b93e518c53586a238589121e316c02d86f10dbe13ac2778d6118e2101c64183fd18ee12b42ea85cd17e22f5420884f118e60f3c63f5235860231b26b0c1af0a4e489c1c680350f561eb43fa85d70f5e45448f9863d0c31243e01c81cd121d3206281874f232e1ed42c885fb073127e627684eb0bb2176c63d8e0518cd243e02d8845191e148c91389f9080e102c6388c8b11823082422c9f90816016c4fc937f03e2057c70480390dbe1bb4203890f18ba198c4228c811ad2378c705864308b251141cc484593f207c437886df0baa101c0af80390dda198c6b088450a0a47726b0c6df0dda198c4fc840700b635841ec85cd17b5320637886df0baa016c27684ef0a8615244228c8107a24a92422d23507a621148e248c1904223048c6490f8de21b7c2ea84070802016c9bf8e090dda369c6ef8d571b36365c2e6838d0ade31743318dab0c86176448787f50ffe15829bfc5210a4a101c6d352a59b7a37046d985cd0c822f6a3e2c6f10dbe13b42778bbd0baa1f1260ac3cf07512d760d98521278d27e637386df19a251249bf944919a227e40f8818d0dda07ac167803d0dbe05fc0e692e10a12305401e8b5c982b0e1460a8e0b1bfe1a5c6c74c15982a1a4434a8b611b1530566fe86931b062d860ae835c93f3512401e8cd100b61b7c37681cd03e2198c4fc8dff1ac6190c0f58d63031a1bb41678cef16c20abc6a180c3254a4b824fcc6ed007a07c40c689f925c214240f582cf16b9302e0248bfba80a20825aec6e7030e))) (q (ReplayFast.packedGroup 6 0x361c2ec838d0a4e06bc0228cf71a461fd43ff8cd89a4715b42b7937f19c533561c68c4d1182140c01b84ed09de348c60684090a760ff420383a927a6335492683cf19de13c46d14cd589d636f466a8daf095a17346004d23989a230461d8527008a13b4277883303ae1ebc8a88cd9249a46346de4cd98a4e01148c68cf6981b13b42778dcc92df05748a648c18a06149c61d804509da13bc704860919b24934691896f1b26075c4608dbc92df140c704860909de13b42938cd9249a0e340d78045072e10241fe8cd51b7a36bc9e984ad0ade30348c6842f12dd348e6c3845508b2335266cc5031c1218246708cd91b0e113c22c8da319ba0f3c6b24cd98a06382430480371876011466c8cdd03ae230467b4cd999c214ec20383a919de0f3c2258da2989b13b427787691b46313466c860908ba116c22b8d8719aa493466e83cf0a76342ea0a83c699b313b42759179088648346c3801d0a2211bc23891c519ab36d42038d92989b15246268cd48a9302ec05c85490c1217c42424cd5987600b49c04c4d8ed2368c152829f05320a346c38cd5090a179c32e8c1b23b607bc67b8c4d19c230ec0168d1f0432333c0388301042609ec287801d2389313629380452861306e27684ef27f51e362938299276200349c4473b88d2114439d476981a61cb60bf818d092e044a390d3c90391152627684eb016e02ec22486088a031aec2d544ff82ba2c5a27ec4ed09d617642ed86092382121221bc5730fc6342a16ec0311bf101162a5854918760b742a4854b0a8610dc242804519c2471400984fd05220a346c381cd0e5913f62a1854b0a92011467091c5003a10dc24282dd121e140c39682871a4501162a58549086e121427e8cd5008a351c24b82dd09ea13b4277924d03da1cb4146828f050e140c3b48d871ae650fc0ae850109fe377a280c0370a76313227fc02d073e1edc9b187370432018c68580ab243113f616e828105064a8a21bc045092e06340bf811905ba15242a5843709fa361c15281f10e5913f621b82dd0bce13f414f93a30e5913f62a58549086e35642a58549273e182405d80450056351c27f85010a8613b4277924d238a4d6466c8043003a1cbc39b871d04f61edc1808833199e377c03583fd1bdd10de2a4854b09ea243c28187690e5a030ca1f802d086e361c3e782bf19c213f43ad81c7043a348a27ec5430e6a4d6221bc90f0e5a152c2a482dd054246f2022c5490a96368c60d92a50a92152c21b8d871b461c846ef802f05ba30642a384f509fa11c4148839f0f5a1edc3e687410e6e12149cf860901760112242c4ed09de1e3221bc5490a96368c60d810d244e1c846ef802f1832151c27a84fd22f2182422d80bb073e01a63d687b70f9a1d0439b8045886e10e406d812100c6017c0ca8047008a01a42424c1b8a92152c16e818d09da1bb42778cd51836361c9dc890f0a061cb41409223249a0b3c3e78cd28e430b742a4854b0a864e643908cd51836361c29d922305324b8c396522385ba152448785030e5a0a041498d330e3e35ca60dc2dd05360a749514721a54a150c9cc82dd0a92152c60d8d870cba14ec30c85e71a660a343904c1b85ba15242a582a50e43488c39642dd8a92152c2a187211b46306c6ef939919c207bc16e539989da13bc1e783c4a4b704fc34a847ca44707b46704c1b8a92152c9cc8c1b08e2116c39dc73b1b0d306e9cc85490a9613d427684ef183649349118cd3273e496c3044c1ba73200cc27a82dd0a92152c1cf87b70eba33840e481ed0e59306627684ef1836493460c53998a92152c3908da305ba4a960868502a547243c39647218a92152c3908d87092e4a8a390c5490a961c8439dd1790c111c869528d4705ba15242a5854318764e64396890f03da02ec0158ce101be4d64390873aa733152c2a48c3b0a76351c24b84f50a8600b40e4875b0e7e1cd402f9359001a4e6428193ff807e31329fdcd73249a33629e9c6f10dbe1752952cddf1a8e13d4952890f18f21cb29e3c7b1271b465c2c852a589ea496a6a3c5490a964a946c391791a8e18242268ddea54b15242a5844f08d24a943044d478a92152c8bc86090896101c6a352a59c12140a3c6cd33249a334a16ed3b905b9182627684ef19ce49346d842dd8c12152c2a48cd518764e3427a86e70dbe243c281872d01861f3c01b802d055a03a40e4815d02be1d643c682dd0c7a185c0eb86c68c13152c2a48cd518764e349cf84f50a86361c32193b9121e1cb401681c9254a1d6c3ac943f0e6a204c20493590c12377c22c8db0a773034c90a460989ea13f4304538da42a063437682cd0a96152427a854301a621143968c3b005a07243a9875b22ba1cd49ac8ce1271a13bc02f8063008602ac0f4824b17814e362a585490a86034c422872d187600b49ac8ce109f6017c005804303d208941198d0b04060864a1f938788120f4a9acd1c50086017a61dc4ed09de30ec9268c28a54b13d40e4875522a24e32951c5f50a92152c36f86ed0cc24e1c6d151bd8a06030c14d8cd51a4635660f78ce09a4713b4277924d0bee336266ac4ed09de35649268cd48ed3158c0eb8503121e016c2a1850109fe152c2a4872d1b0e100c6f7876919c2334c8e28043003630a401693cb0ea61d6c39a805d0156348c667806b0e3a02f46b0ce0919cd348e01b86e7030e) (q (ReplayFast.packedGroup 6 0x10bc0f6802b0f82162429085d5268217344038be50e6a2416212805c8f8310bc8bc81ed00d213ac277840707fa10246fe8dd1289637ea217c0691176012c3f2917909d613bc0eb93d3085e331c016840707fa37f46e8944b082233245f887c108521cdc02e442f8a06043445d87e5085d23062538618885f148403482bd26821ffc40491610eba3324208852107fa32c46ae802d038e072410c821d0502343c6bb842f1a6d22ee8bc806909d613bc6218409080e0ff49e98c53189630fc2e68411095a2fc23f2c1eb05791efe18093de89bf464c1cf40e18fae208a007c0690a4a45e415e800f01c207b4019839f0f6e1d7426f81eb196a1cee14c81c889bf003c15e917903de357a070c525121e140c7048cb5006a32043df400f80d2003c46080e10a06075c0868cc71ad222ec14082931a961c7c6c540e19182003c01980690a4a07b41cf87af22a21ecc3f287b70eba1d043d687cd008a159c2b2863d0b8a1cec201853501c223e421885e70c2a1a3435c84df053e464c619473b80d2149401981ed073e464c62944df996232f439d84ad09bd23e629a91db0d7614542d540e1880602ec07081c91962102c65e873b095a4e9c8ed48bb8a4a075c663803503921d6c39a88ba9183003c0348525121e07b4019839f0f6e1cdc66888bb8cd6314a3ddc70524dd003e00781ef05791cee65e813f194910c62188c9b053e34aa218c28d051232921d8cbe5084a26da007c2bd03d601a400783b0885f0c04038823304190ec61d88525073e0f86a1287ae801f01a40f684530a0600dc1d8800f07c210bc6b182810526350c4b78d82885f00dca14815f229a31da1f0c037194232f4a14815f194a03a413f80c319350ec601780351849003e2928389008a13ac1f0854922c210bc3fa800f076210b445d442f89da13ac2178431164915263d687aa87c314942b6856f26fe32c40e493e1187d0af61f08ceb057a140c4879326857b01a40f682bd19ba149439d839f0f6e1cdc3358c2888670c041ad42bd857a339c46081ed00d213ac2778c2900560ff4671841107c62f8c29084ad19ee101467743e380960e2402284ed09d613bc20888f917c22f8c66484330f821eec00883e30fed0af60f680d307c201a40c684ed0dda13ac277839508564704168920d0886485428a802105a60fdc671841117c22d3c31380ef057a120a1f0c069031a05fc24b83e10a92337493684ed09de140c70483fd19ce338c23b84111779152603480450a4a1cec2a485031ac211dc226839f0f5a45841d8804b1851152639d852507c201a427681ed073e1ecc409854919ce11dc5e3454989da13ac2a448c189da13ac05d80b919ce3814669473b806600d44878c928a930e548e0917919a64e7467d43e187c201a41d5849707a10f86278873a83db01a42a481ed07c2230414f8299120a45e4233846d08b637646ed8d7b155e357a482d1790062149c6cd8c371ade115c8ff8d9f0c7a4762460c3e103da00c4293854900d223046df8c36918345e4018852708b61efe6df8c4287c307b4018854900d2011427684eb09de1efc6d582a508ba366c221920d016e00842eb851507ee365c1f08c368f7f07b4018854901a601a402284ed09d613bc2389221072a4704221920d1a9e02dc01085d70a2a0a341fb8dd518ae0f8629381af0712012c0e4875322c21c743fa83e1199107b62a487bf03da32a42388cca83db4ee4460847103da33ea460c1ed19b91efe4609179196a1efc67348c18a92116c6548cdd0f7f07b49dc463f8a7a32ca2a4c0690a92101c3df863f08ae32d46218527005a012c02f872f0e6e45844048cc9268210446f183fb1b8518fe65e85270c7e1cdc4049341086d1efe1c784ed09d613bc8e0917908864834010851507ee23042378ccb18ae353c6ea8527005a0a3420887bf0391230665e8dff189637246a1841127961efe66487bf0eb5201623184571bb115262a4917903d6339c22b873b880e33ba31fcc4b0c1300ac335454981a61824203854919dd1826069846f19f615260f69214886f10246fe406980d214946068521081223021eec2a324b501a60348ce1086e07ac60d4069886e306c4878c3b086a18241c680691b0e14f41ee8549002601048e28c0d0a2220cc3d791510c7e18622a4c4371836243c0348d870a7a0f7421a8609071a30ec0158549181a20cc3db87af0e6e454431f86190a224d6231fc0450c7a47ca2a4c0d309fb06340bf92d107510f7621a86090e76116c6d18805181901a621a8609086e306c487845d086a18241c884fd086e306c4878549187600ac60c84ed071a0f7431e86410c7e368c25483cf181a01a441943dd872213f42fa84ef09da493436f86ed07ba0bc43314805808230521eec0450ace13bc5f384eb1806241461d80450ffe201c40287f50f6a204c1ee88330c0a338c60684cd07f233ba60dc4ed09de4f8a460c4ed09de50aa21bcc4d0a0610dc7048608886f313461d802d0a4e06bc022838d19aa361c2ec88c119c210dc3fa875303924f2c15091bd090910de2b6937f086e36ba460ccd51b0e17641c68c4d1182149c0d78c3b008a13b4277924d19b2100c6718d470fea15b42b98ccf00e2084c60d875b0f6a348a6acc34f0d89306e61d802d0a4e07249e582a1090a0c0460d4d47918230ec3d68d23906610246064cd999aa) (ReplayFast.packedGroup 6 0x514e0998210a8931bec0cc9448a3a7047c19591d2a8a315d42d5544f837206f4165544d8afe463a327d22f0c9d51261a284db0bfa47d68fa84f2a88f00b43948d1e97db16f45f654418c1e1b02a1fc34513a550f60ef8058a8630bc436e86eb094e19a21cac39507221232a15c1bd072a17c428e489b9132226c28e542585463ee2a0dc2911ed150568a284928ca3179430c464f8ca21b3c32754138bf61a72a07c0a9032550360cc8920a80b138426244758c06035423a51f58fda1fac412881b0c9a1b448fa54038856131a9fdc07504214f8e90084c6a7c32f7c5e7860116194a7e33781210d3a4a7c0a153cb8c0612ba3a6c7910e9927ce4f9935ca74f209440d85fd274d4f2619c9188a77304b427184c4a76f139494353b18602083a9d7c021003a02a29d5c9f31bc14e760778482a57f0d8c95f493f885224fa936c2e30cc524fe211893e9d6346cc2794c1998323ac49ce8fc29acf359c93653a78d361b44326539d85220a947b653898dfe135c279538189b60cfc8c4537d83020b429bac19924cf0cbc9335363898a12fc09892009d63306475d4c2998523ac29b0d24d07a54d661a08a0aa6831a5c34990a28f8b0cdc8c4450b8a1a142c3e25337826e04bc223533182020b3a8c5c0352315164e2c98756a2b3202c408915d0eba45640e352e39d820a3c76652238196488a72dce21051a396a96ac121165e4b52136c5db04d938e61468e389acf06fc6b38e23051a397272cce591c3d052606a8147828e059c0a452d18062071a3a4c7491b7d39661468e58a47f047c7d2c0d5247d2f0e152847117852c5658a842512d93d9e0b1835c9767282c3dd8bb29d633e9475882911ecd47ce03791f2a58b058c20652b1964a0d2c2cb52a589c21b02951c13706394a2e8dd8062a513152c67e915fa2be1592936cd671c6d2e8e2128ba2a4b717f4a2052558c4a3352913c05509160f2a911c30304f5486e78c8c3b1e75483637d85fd0c9946f600993ae94af46f452b82d514e147fe1488f40a3e7054404651c1805638ba8dec2d705b629428c4cfed231235928c9c643223546365228a910bfa2a3a8b2c021011944fe0ee8d98950710945414f458bfa0b6c83e4a639e8a0ce41908a629e8b29641968a729547180c3008aa29bf70b046fcc0c704f137be6c487aa9bc7208c3264ddf80f2084223ec45d08f935d629693aa98eb177c63a4519a2f235d2139c51904e50eee31883ba87bb115c1ee4c418546310266ac6fb19a9374601893b69b9b0a649c44dbf83324cc20b4c49d02d120fe148883e99d711946754bc38a662f0a2a4c4cf0a911cee018873a8a0314d42804dbd8a4a49726ddc521268134362908d0c9b5f134c90d4d618a6635826d1c33b24f5347e0168d1e9b3303d46cc4d938c624d826c3c333266d26e627189b89aef065c9454d7389c24a22419c4e32589205e1c38832836706cc40b4d658e1a0dca422c0d3108933ce275913e857b0af46794d61806a1eaa6a3c1bd0376348e1aa835d1a0f04ac18e4d019e963a942388f4499f714944104cf788ce0e7a675c52f073d339e01e8ce382c203a21ddc51b0a32451401383bb0925338605f80e899bb0fbc050841a99b318e49584cd5893e36ea669c6250575333e4d18425177d320609684c298d70a6414e8e3698c315f41fb4c5389c6111a626c6f30dd613b407f8493187f01440c94c3b88d611c479941d98a960762614cc29051e0a347904c299dca0a9482e4c19983241a41528ee898330a3c1468f3a982b4b9413d4c0d83720e442ac91aa87c312741f04bf184b60aaa5f6c5b90a392f9e0cc870d24a92f0e01a8c6a964b01c4109496f8dba1b9436048bb89d645923e8c1a507091f168a081108a930484217c19902890f863828bf6857f176c135400f854a0a4464d4009801e45e40048069080e0ff437886df09da13bc20485d509e2376c6e48dfd0b9a104423b8bec8013003c20383fd22f2002403484eb09de371c6f58dd9095a10249e98df30b9a10445f8400f801201a41c48045001e1494217890f0a06075c70482bf07c232e46f98dd91a7e06bc01a85df0f8a1fd42a447c58ada15bc9bf8dc687c30afc21785031c12002403481d7001e0eac1ea890f00d20e243e28c9b196a0f8423b85df017a11343e847c58a4a00d43d587ad0f6e1ebc3e6873722a24df43e2866b188630b423b93748f8b126c3e243e1984a32d42268832857f01a41d58009001e10bc487850303ae382415e87cf057e0f5437686df0cd2149445d8cb91be600d41f091c891771bc436f84ef0baa22ec3238bc291771bc436f85d509da357c6b484770b9a2f42217c0d300124f12007c00f22f2366a1f1c4cd1b9d003e00780690012367423b81ed09da2f1c03483ab07a1003e0048d9d00d2243c2818ca91c12366c23b85271b3a01a41d584ed186e0f540168bc7093e47fa004c00f085e00246d383e303ad1f962f386148f8300c468043e3801e1f942178ca9006245e46cd80bb03da00246d3852700d2100c6cb8c3722f20f8c6cd47bf82ba4862004c00f0fca10bc65480690f82140c0868d570f7e00246cb93e526fe341c2b6821925651efe293934110121d74630875f043208741408d071ade1efc69747c1801e1f942178ca90a4e01a49a088090eba0af4018873b03de355a217c0690de21b7c27788bb0096))))) (q (q (q (ReplayFast.packedGroup 6 0x4b6618492d8aa673abc1488f64aa634b9413b53e1a7c24f2c58185fd17994f2e2fd93ca8bd317b42f486f6aa5f18c437b85ed0929527e2f185e10ded0de60cd8707293e0de2a96c195068e0512a95c53d0c3554a633f831caa4f066c19e8376a4c702649314b1189da13ac2778b11162610b458755258e8a1e841b855238c5618a428e55218af62c92927c715249e18a43078662a127424c84f84592101547e1749292aa3b0ecc8b48189083d0aee317913e84bb097415d551b84ae52b605385c12959546638786c0887f0ecc9ab4063887e131a030c06300020182a8bc5550ded44f69b4913caa2b14dc1d455138a7e0ea2094c0e701ca0db404f819302524b32a87c1b9048952b620e91f704890f1e02883c6a68f0b9489b517183360dda89ecb9b06422de288ac0f502213b5678d82191da9036601881c922e203626bcc5351af216aa495c92b083133162f2844095db33145768a4506422972576c33506462bb2662ca69227a2be24e1d11521f9261e4c38a4314ca0ce453e4987930e2bd419e8b0c930f0cd41a18b9a92f7141428785aa9287086c7c7444388864812495c3cb00a2453a3c8ca3f198a29323bac5770b5505ae3d1879f0f0e1e3ca5682ba81c719f40b589c501c6265c4ab867f130e19ec36c86e305da198c4a1820f0d4a1a9c0fb87d1136a25ac49584d90656405a0b5c67d01c6265c128867d01c6265c4e182eb0cfa25ac0d4870312ae16bc33f89870cda1b8c901831f06a2250c49581f7023e0bfc3ca86d70eee25ec11681cf2525059e19181f70e1616bc0b3822f02d605bc9a341678eea1dcc3c8879f05fe059c93c40e386de1b9436c85d504ad0026004805a81bb038c00280dcaa130e44a8754f189b2132c5164cf7805633da620c529188105a62658168a99f14cca7853b78b12533a675c02f19d51d7e016875ea66319f49db532b8c724cc26c9c0fb1b2526e634289b898a30d3c9954bd3843631425e3cbc72a1212645e9551197aa133c50a550f8aa21472a86c70509e5542e2c891990731542624f8bc7979a12745e34ba99412133c5d445618a66158288ad11508b63ceaa74d50929d23afaa84c45908e23ad2804cf7d04324022801c56f0ae2400aa83d02104323e6a394c52700961ca2a82c48701a1540e03593c2aa03114423191109e5311a4230844f1e513a6623584531d3153fe546842314fd53f68a09238a9f714bc7e154f99de23c0422c8ef6a7f302ec9fc52b9981e4ae46b054f7880e1b1aa7ac527224553ce22d87c0a9e314ac2928fc0a9df149c296853321f553b6a76847108b6425aa76d08908ba41faa75d4eb1c2e386422c8e22a9d753ac238845b1d3153ae748845d1d0d53a622d8fb08c171764305517da2fa0f9a7cacf951d5e11747cf54e78a4e1cc297cd2f90951531619294c4a9cb00940de92370271538e0248728a9c30124a6fc52d0e5300b439481c8a9bb104c8d250239f3a408c10b90b2a9b7450408c528b904200bc94554d9842e4342067c5f1019d535e0188e16a9ab14b40e454d3805a018aa68c7ff1b75533e295811a98733a0486d8f91216600bc61c8cfa9fff390410c8e2a9eeb3ffc10c8f74a99b53245028a65065e2d8a17cc11f03ee0be2a65c4a3235d5326a64833b064a296aa64c9d5064627f2a63c49707b1531608f8b3aa987044408b80f7095153065f98442a97f07dc93554bd9e52116478b4b8f971e2e5a8c5c533231552ee31282b8a97306e40db81f2971f108c5c754b78fb61202a29d23728a6481aa5ac62308fd52ce53c833b142952c6337812109aa12caa4cc25b2931500e30191be8f330474a0146d786c2189416b825b0dae1e2c3cc94af99a652b60b682fca95717ec24f84d7237d52a62128b8e949f293c9064c11a2723042026c04d03b54896912851ca94f0cac1968a0ca94b1d0440454a3a8b2516c30c54a18bfa1bec0cd82db26da527e5278bf6a93b3bbc81c828d1ee51f1626c87c4a903206c34c52578de61bc4a40925703d12bf62518afc819f033c223549b8bfa18044dd54998f0a4a6aa4bc3c100b152563118978a9270edc02c54918d2e0d22a47c32d13f927ce26d89f2a91b3ccc7dd828d20c5522e58387bb13d952262a883cca90f3af41488f6ea90b179c13c5479813a106a5b5d47915f62dac1958a0aa9070a3c775409b813601620e1c02d0e52070aa40c05323e92d6e311862516b551fe26784d917910f162a883c4a8b71414a2d547d8512411aa0ad07d1dde0a4481c4395872a5052501c321066e0ce45014b4d85b62d32a3dc70b17b5516e28385c295cb188c5724f4586723d1297ec197066e516c97e8140a5ff065c19b92ff28b551e6a3c89f1064a2bbaa3cc337064228028fac6f30dca1bc436e91f4a8ef01bc0368192a8eb00ec046547380260054054547181960c0c13a546f8afe0842a36c25b253551ae1e983d909460f32a34c0790325519e25192aea3eb155c0f451d18fda10ac8e842d181d60b42758c5fd0e0a47d26dfc4db1d6236faa32c57f041d446e30b911aa8c700e42cb4d958dca1b746ca5461949e3592a2fc3372649464607a82e5232151760618ce8a8b7065c19b8374887710ec2f953c989ae4f223e2c2db0f89516628885150b85515e27385a712dd27464e889cf064a28fa4e8c33706422742a2ac6152259377e18b8ddf0631) (ReplayFast.packedGroup 6 0x1b1434a879b95e62bfc1918a4c870f0e1c6578dd683a7074c68a43879bea0da41b592bd1a7a0a1c18f81fd03b61ba43708367070e37a42028df10d861a4c10e8a4c870f14c418f84c90d2a182c3628aff103e2bcc3ae832303890d5e0fe840903b50d262038de883fb0d5c6f88cd106ae37c40fe9401070d07f61a48cb703fa34f46be83571be20e1c29a80350a660db499d8d1505ea085c63a8dd7096f179430d4349996e07f469e8d7d050e00d429983571be20e5c1b6868d073a4cec0e48d150eb20bd410b879b18ea0d246eb813b018a44921c3cdf5196e07f469e828f006a14cc1ab8df1070e35f44208de9156a11ac97d438786ae37c41b6933b1a2a07f469e8035042e1f9c17a875322ba478c2018dc486af0da41b583871bea0d5c66b8d3c86af0e1c6fa8c35096e45743a98cf51a2a14ac01a821906ae072a25bc3871bea12dc61ad3a3196d12de67a8d150a560e5c0df803504320e741ab81cb0eb21e6c25b813b02ba057c6be8de905ea524225bccf51a2a0864295803506ae072c3ab9197072e06fc1ce83871bea316410c868d1b2235f417a869718ea478c6f48dd7096e37121abc397037e0e7467a8d15043200d4295836906ce0a1c6be815d06ae1a34aa681c6870f0e1c22c8dd708e231f4062846b19d237a21c3c38719ea34521c3c1fd1a7a176c2958387073e00bc62243878ae214ac1c387c303621eb43fa854b1bd907f61cb81fc97e3096c81c4b1189da4b9a56ed2e504f928fe2ec80bb1999209e05f80e9020a497a3c9c17d0316044a3c2c7010242135459d4781864a49ec08f933e8eff316c0078cca865b1414288861a82470cb409147638e2e55f2392d3310806468a38fc20d00ea51a2171c2e30c5e19a236bd4ed29f113f605e9542857f06fca99905b051a3c72134c52b0a4a14bc89142658a4a53ea130c1bb2a1d076e13081db06d20d9c0fe839d19ea34b468282f504c9099e0c5817d023109860ed839d06d209840ed8ca703fa34b49c88d6d050e28fa130c36904c109966788d6c84c309849c78d6c84c3076c56e8ca683b71f0c0fe8d2d03e2368461a8d550a96012415781db0ec61dfc130826504ce09a405c85db18de31746d4426583e235540fe8d2d050a4e8c6d442618f8636842a581fd1a5a07c46aa82af186a01240ed87630efe09849d18da9050a0afa130c7c31b4207f469681f11aaa098413280b918de31746d486430a4610de2a582af0ace1ffc3be877b03b600341354007800e32f41d6c84503e24852020c0412a25001e02d8007075a367c6258d1f0eae465c1fe8dc91a1a10da1d6d18b000f001c62583ad009200221d6c3ad1b3e14cc62588210f6e1cdc01a805e875b001c29d84091bfa087410c8d831a3200ec62583ad1b6a13f401d84ed09de057490c80e901560074a6983cd00b61cdc2a1864b901250ca1d6c007081237f410e8d830432346462583fd1b9200ec29691791bb61044025864b1906057490c80e90156030ca698d4327fa1cbc6b19161021a0eb423b8dea8c97312c02591791bb614ec6e68d630ed237ac32e8b1126520a346a140079bfe001c68c8219042e37f46c1864b054a0a3c641871f1a851a6e8be8d608c9734642018dc90ae60e2c6ff869b0a6206bc625802d0c961fd49df464b808a016a003cdff000e016c9f28dc907161a6c29881af008a192c6fe856f0fea1ffca19464b80e2506420483011b3e350c1478560800f37fc29886e7030e360c150821d1bfa01c499d857b1a42084c1128cef06324e7c6ed805b008a192c2b18d630c86001c96f464b85421a6c298864b006211740e487c10eb20d1c392464b817602e4325469b8bb61764325cd43273e376a2e3c70105b6209c3d193a70f410bee37f93aa8553149c68f92dd1909048e16b825b0c4a19c437d85fd0f0a1e04411883117e20aa4906864b0d3a1a6c23185210b8e1e4c6c382fd05f6048c10c8031038e35243ad45c78bfa19c437d825b05ae1e14418869b0d3a1894411864b0a421e045f8920d055200c43c382b919a6152c07686d70b8e118c26d80db294a15923c2c7850f1e52ba578c4db033246fa3f0c4d124791b3e2698af08d9b1b3c366842d090612cc3ecc7e10fb1560e1b685bf0ded467e0cc919eaacf128c8f54135826a559aac0c0f72aff068408955558d0a55542624b2f965e1a72309c7150e22184aab2c4192aca453aabec2e30fa155ee1d99562aaf3178c2f28c80aaef04dc95684450d120c62abac2ef2ae706a41c2557190761ea41bb556f80760ed41d451698c5a12848b4556d8b7a0efc20f556b8bca47aaaaac3930a6a5552a8ec6dd0db65472ab4c3b315fa1bac20c55678262009aab2c183082a131aab1c48f091a0624375841eaac30ed42de841eaabf1b8c36c86629497106420d86e514954ab609b92ac8d0b1a04342851caabb16dc8a7460b8a62115434a82a10c15556e04e841eaab300fc1d4555780720232aaac5790a39554e2e886f6aaa316dcaa7c7150ba953468b094d0aa9b15c4942554b82be2c5aaa4c2a50ac1551e036954580e6453a912c38f07464892033d15d00ce0814091871caa87177c13555418c8e15aaa9fc56f07d146e62db91b9265d54f6307861117d954ee1b5862f0ded54de02b9536aa7318b43315127a24e07a2a99d533054a0a3c77155378ab20f22a9ac6350925)) (q (ReplayFast.packedGroup 6 0x22940de851703723f1c7fc901b1a921714385858d04ae22cc05594530112390c451887329c2047c4504d498a0222940de8023003222bc1298853011a22c621288a90b6e175438a8711226622c445988a31a9222aa450c8a1051a4bf28edc0890852214a44fc8850a02229419a889ea07306f40db8ecfa1b23e34147904c9143140445281b905b60b5445887e7114137a628d850d0c35346626a911898230bc40f948c18a3614344604501837a06e42808d191141140644f903905de0d5c96f88a304b630440de81b70046145c00c888504a2093c4578ecf1ee214047b7858d1bd222ca767c8af110a304428680230a2e00648ed82991d9e543c6f485aa9d9f22140de8023037608642c68ecf1166376c58b550f837a008c27f8eeaa3b706f428b81bb208e3fdc2808219208940e6a878c1125be228c28d81bd036e06ec45882eb113e096c16b904720723fdc7b091db208a0864442550fa5be228c44f83291109304644f8c11116617f445882ed113e304445985fd11624b7c45181bd036e143428b81b9218e228412d888504a222bc2d5858d208a0a6c7b74c1198224d344395305837a06dc76f828f1d55304609d8023003230426f6c6fd1bd94b7e0de81bb25be0c5418b81770db24c1296fc34d1166227c0de81bb25be21cc28d80250a1a0064455861b01d20354301837b037a3bb40dc8ecd246222841578f00a80304dca0054fb89b222aaa7cc3eb166553be1c7808525ed534e1a891cea99f0c6418a94af8b06463a96ac12b25be0c6c2f792d48cb3194c32c86f6873315941cc94a789f64f1aa48c46d08b64252a40c34f02c92e0e0198b82a8d310a44b354618c56156aa22c03301762e0e5c1839ea1cf119422790e6a81f118422f844b21d950060de81bb0d120c729fec4db0d3d4f56a8e9194a79f3de484e821920093ffe0fb825b1fed23de38a866090c33ffc73743918c4e0e421c9c4d923a50e3e1c7886104a60e4c47b4861871e21829dfc7150cc54d169a29176a7571b9436253a78e2e1c5412b51bf8bea46fa9cbc62f059d4e3e37f84f2a7170d2c3e8535d8c020b6c1bc533d83520b8499e533f83524cf6389834d07094cd6216931f890605b48f853178c4a0b6432652fb8dc61b12973c5890ba93526338819f1a913046127808c872310b49ce438f871e0e441e948f1a29207ca430c861084a10a44788c1111ed4b7e1a59040a5bb51845fb52d58db209e417087d0a4870ccc9215285a9021faa1c9c3910726108ca3c88f0a4f70cfc3c24c83990611942269096a4bf060408a48c785e2231a906c34d06ad464e3a287a116fd45f61af931f0f4e35da88cc66f0e021a72877d33d1b0d437e0c386f6a18f18bc165504182560c52819c2a1053e3cc27acd041051e427a7aac02d0a5a4f526dfc6ff1b7d3b9ea138cfa9d2f0574046454f895a4ea2026c54f009937fe3318dfd8dc61b0a6fac4cb106905ce198817298230e441c98da89673304459c4df186a20d5a6f6c58d26b937ae7df828d20cd37a60468ddb834a0d449014dd7a18e435422990b09b9303dc251848e9b8b44348778459222d36d66da90d7202e08647c64db59b6a3d547de4db5842e08748194da98b6e10626d0c0a71eb1367e12582109b233c1c78684ad1e11360e9e691390196166a6bec5ed088135b679a9065052244826b1c2e9262d35560d08b5e9a930c9ca554d439f3e422414c8f1c9a7b3c447c882a521bd34b669682a1167134b66968ebf05163aa2696c28905463dc2690c6a912f5346617092309a2b13648cf4d0d864e4d72682c07b07ed0afea9982be99e315d42bb86f699df51dca074ced9e623adc1478ee699a70a6c14990d2999b1c3c3344a839506251265ec6eb0dba19a265bd4ef299e3e742908f9a994f183c308851c991b464c88c42e38e2e0b8a642c7131919320e83f844f2111080e005820298fb31743334c759d760a247b6443d80661eaa1dcc391077203ec248843d0a3931be292854b1bdd312e2998c78813b0274aae481581ee18b425284908b9f1a6440a85ce886f176c142843681bb3a5c06e4c45a88a33ea15fc2bf1f3d31060d49114986b15640f7918103d1161603e85850421304614782a1054a3b8259ccb39051a0a7c8294b399e260a1c7764a03a1b211c485748c7894e045a3f3c62f2a3d1a861a285fd0d411d9e192927a8b33086c2cc876723c50e1e26a92d486af1c5caba4349982246020fec71306a24cd20e9c5070a2a186a0bec7e706ae37c465b817d1afa33d468a82190a5a074c1b4836706a60d540ae868d18fa00c494281c683a70da41b685710ade34549e78dc482fb07f40ed817d030a0c7c1c38c7d118e074c09f8348918f101c0b241d383a60da41b389e913d60c8c59c41d383a60e1c63e828919da34f2420d38b1406529c4fd41d3870e31f41b4836b06da37d415187e7196e00c4298884103921d4c3ac875d10260d5c6f8869318822bcc4638ae7155a375c9cb8d3d0172176c17a81d290831ba418f86e10d861b140fe840503b51f9e0fe8c9103b50e1e0fe81db070e324465b438783fa076c1a481fd03b60e1c29d836906d64af469e82870dd2061426488410fce1a5c2048df0908307f40ed831f0dd21b8420486c68fcf132430d8b230bca132c2618b30870f0da41b592bd1a7a0a1c18f86e90dc20d9c6fa83871bd2) (q (ReplayFast.packedGroup 6 0x1e3c969881b0fb2008c00c8de10f0a12d404647858fb2220c6f085f5056640e445a44b58fb206f40db850d0a2e094c2d58f9120a20a3c2038c38813b0acc3ec8067070e06ec80b926b11aa0884159888300ce008c00c858d11ba0234200809c83ff226403388830fb20acc3c2838710f221fc43b866f03ee4d4c09281670f2e1e543c788810f3a1ddc3cf84b524d607fc1ed809d10f51e16159888311321e1447488db0e0253123c2c2b30fb2220c0338899070e19bc090878511a207dc96987970f2a1e3c3a3879d0eee20c4a9684b51bda216c1ed88eb013a212e93588e48f0b04843ec88830e022cea159c1bd03760c54095940111060acc3a4c4db0e910ace0de81bb062a04ac42582b311060c5c33694010fb2232412987849193067c9324749899a21fa159c1bd03760c5409580230032023444c81bd03760c5409588791106500447484d51b46232c18b866d0fb2019c0db81b9056635243ec888300ce22640dd87492036163412988ea8e9322641c387d91106019c1b281bd0452094c47586fd0b1a1a7c828923d10610ace0de81bb062a04ac44c88791106500447484d51b46232c08e83170cda1f641c383650372102c82690171fca0acc11486ff0e911f664418067113206f40dd833d068e1f6482088789107019c44c81bd037623bc46483230676238482088829193019c1c3851b037a06dc28681bb118a232447081f71ff23d4412d828f119e40748c98614919352e4169889911de0e1c0de81bb062a04ac441819706e21e7c6d188cf062e19b4464886f06ca0bc448b87070c4a1fe42d78253122923261c38067113206ec47788c911c20c8c0fb8bf1119e464c0db8f51037a3fe428d850d0c2a2314147901c97e30e1c0338899037623bc46488e1064607dc0de8ff904b62312464c0ab109706f401181bb00320c54095808c85fb23248c988de856b1e7c3b987a706ca02440cd85dd056a05d20ffc70122e235dc4274067910e2264446889d109607fc43880671aee1e8440d81bd036e06e489691db0bea431c68c8889112a2fc4a00888a80cf35dc3cf878f0f4e1d1c0cb888700ce222ca008895264a22420ffc899113a212c44687012632222c9be82d306e61e7c3c7888700cf19c4424806705ca2222033c387037a06dc0d681b90376096c7fc8f631f9e413c17e8e4f03fe074468f802d00ce1d4a9bed3191116226444e884b111a06f40dc888723b62fc4863888897e30b545f85319837a06ec820484b911a06f40dd884b067e0c540958870a47b0acc3fc51db8a3606f40db850d28a9464e0de81b905ce431a899c7c72a05212e425888c85a3187c1684f6f91c2133446d4da3837a06e40dd8317062a1b8c9be4d499f8e3d0c10c8fe89a1b0e1c0dc81bb03ee0cc47e34899849e3432091c8871132048c4454d0d84a2352468688be9a930bac28d81bd036e143489683570c29343621488549a0f06f40dc82df05960b2436d8179070922ce0d49202916322c4459888b068221da459c329065621c2458c887116a0cbc43a48af87262242450cebd05063dba3fdc1b7037230421c3c387049222843fd8425049621a23fdc261049623f2158c2f705620acc3fd48ad89b222422c5cd0d1b9e162a455c49f271122a6a948352914f1c04a9348a58e224c62451c25b02d522861c38261113f10a42118862910b23ac386891511ba3524440487d837a06ec683487390a621fc265887c90a7133c26c890090970c9c44547859096220448a87851211212e385884b110624340908b3a90971634438878511290c964258871064a222a425c323067621da3ecc88d11de0cc446845c980460064046458b90ce500442c454d864e45c2130c0a70b820982280c7d924790e1e44f8501114a464c1c38873113e162c44243878112214c2a68387084a22a42e48429115d172638891948a9b022442983870a9a109445488330db21b942ea850104ad153645988ad0a02229444f854d0f0a21ca2a6c8ad0a022294380854d113e146c012815d02c602244299171099a1e8490e881b223222ac2238f28870f153444f8501114a16242e488b30e02212c4398359032e50041c388ac9097140445285c90b120224429819b1166153444f8501114a0d546a394010cda22b426692648b93169c45785c923b621ca2e4c8850a0222942d388af113e368c3d387470b1715244569401114653ec9ba454d8a9a21cca7d81bd0a2e162c459945311461404452870d0a9a5314439458b8a9a44cc439454d8112140442982570a9a17440db81b90816102420184251152453c0c1817b02ca229c56681f28a9b140445281bd0a9a162c12b88b110a5162e044854d837606dc44f88a11ea23e442b881bd1ec606e47a188850a0222941af884b0a2e21cc7168049226622cca2988a305ee1c349fe8b7f115e1e7c2c585c90a9a1fe29fec01900464b7e129808ca267227c28088a50e021e1445694011146352626d94c49143008c00c92df011a140496f889f110a214c6a488af1142086445281bd0e1a2dfc3d0881b084a22a42db85d50db21c4489988331166228c45684cd1a194b7e6a48253115d352645085010b8a095c0448501114a1c2c4428219113e21cc0cb8da30f42206c6a488b3070e22b4a0088a30ce24ff26a4c501114a1c2c0de851728a6228ca7d94c49143227c0dd88850a02) (ReplayFast.packedGroup 6 0x1bac36e866289eb15ac27a8568910700ac02f48818aa2545a10ac77d03b21c7411282148a0314041c8487f85b6293c9b6438f871e329a43dc38f2aa91a161c78684826b0e3c09a4879871e4bda43bc38f249d214e1c7952282530e3c094484d871e4ad2425c38f2a7921261c794da908f0e3ca7e4801871e2fb23fbc38f25991f661c791848b770e3c2dd4795871e48ca3c2c38f238d1e061c788008ef30e3c8d54777871e450a3b3c38f22811d861c79144804f0e3c013451d871e14723a7c1bd036e06e43a78f4b051a3f523a7c1bd036e06e415291fe8e4f06f40db81b925c63a92367c60309ae1a7234dc4cf17cd19d626688bc8ce7061486f4273833209ca2c7c1991b7d1536380854c872706641c9451988c2439a25ac31f1a590c9602b8c3484bb149ca0440ed81da0972051c0a32879095610c825485ff351c03342278a36089a17bc67d28090996299826485a30b8462042b38a4e1cea031c13100c50ac603892d8813f0e3c1128387013d09ce37f89f284c7135494f42558a5a4562114c5e50a31089e319827283f311a4a8041d18aa6495a0e1c0a5292506b60cb945e835714ac2c84167870e240447393431121025609291cc80cf0e1c11281ab02ce095c033934d0129059e033871102ce0254273930a8357022404a40eb84a6225a05ec2871d8102765bf91b50461025604e80bd10e206640de81bb00ce48dc445811f012a0e1c1b281b7037206ac7a18f630452089c0d688970e120ac44448d0701d506b60de81bb00ce48dc44581b71ec60bdc1c381b91e86089c11481c3111206b41c38365037a06e43868b7f0f4e1e7c0ba82d10ff1070e1c3822704520d940fc41ab817a21c40cc81bd0376019c91b888b023e02541c38023037217240e88fcf05ee070c12a81ab112e16bc4568fe504c61de4118808f0566539444a87c30a3600940dc8891088e3f8c216915711250ace270806684c71e743a387ef0e1206640de81bb00ce48dc445811f03723f940a184f309c2224444a84510d9d070e438888d070e2dfc3cf87730f4e1d1c0558199037a06ec0339237111606e412988970b5e08c404b8e3d115e070a0e8c0ab037a06ec033923711160e1c1b28229044e098c44481d1049e223438682b11c9e511c8274263870e089c12780eb837a06e41c38365111a2dfc3d3817501d60b9416441f985621c340d6c251111902f604a8387004600640fb809d017a02320b3c5a700cd02f612981bd0376019c91b8877037a06ec033923711ba146c05a80b3049e23445bf87a708461d1c46a88d30a92236c33e84e107d62ccc59b86c5083612fc37983b30a3102760de81bb00ce48dc4584095813a0254127825110a210a444b409d817a02540de81bb00ce48dc1c3816704a622344248871112e0c943c085af013a1d9a0b3c1bd0376019c91b8387111a21c44288325023e02445bf92770f3d05061c3822504ad02f604a81bd0376019c91b888a812b06f40dd8067246e0e1c28d8025036e06b40dc8141109a059c46883250b922dfc7e38ff91ea202ac3cf877324d6235412988dd0b5e08bc04b809511a6390c016805d0e5e458438e874b017a404480983b32401059e0de81bb00ce48dc12788590852094446e41418b92093c0b381410b9102763cf86750ce61dcc1178097012a02720a0c1bb065e094c08f80ab1652390c0a0890911d21c2442994c4828306ec0cc81b71ea206f47fc81b91f8e019c270901709b2239c5bf87a70f421d1c3b6814104420a34a7041678b9206f40dd8067246e22c40dd838704a622040dc8fc70b5e211c12788791c862dfc0b380490f3e19d4339809d0ee60254117409d837606dc7a881bd1ff206e47e381ad2032390c2a58527005a1d3c3fb87270ec2098c97a4067804600640fc808d03f20274159888300ce0e1c25a81f704a60bfa25ac4db10ed0bfe0fc82b30fb2220c03388990a1a145c0dd85ab2036163444241ff8f421db411041fb90b6109447241f991320e1c11281bb00ce1f6404481f903ee095c04e84c91106146c0ff885b099a13c421288e9202a239409685b703f507fe1c3806703f207dc0dd87d91132089404482571106027433884c90a362dfc3cf87730f1e49ac9a982ff02de047411785ad09ae13c480a88fb120207ee93083eb083205ec260937702c907e61598883013a135c46b409d85661f64441806711320e1c112809d03fe23440fc85890b1a23740448859243a109424b88d511a64f548ca88d9274e127446f41f9870e019c2c781f903f6226415981ff11a202743ec8883036e12d47c690d70812100c04490af217a2164212869a8b1f226415981ff11a202743ec88830376405c25ac4e311b6067c6e741ff813a1f644418067070e06dc2868517037607dc6868f51202e07fc80d85ab080a171480785332032152c6c48d6083ff06ec0db87d9070e019c0fb8f51037a3fe409d88830a3600942c7815f1da602e4146840718a6403ca799012813b0acc441806711320e1c0118019013a21e443b867102ce4b7c440409d83fe0acc3ec888300ce22641c3809d11a207dc08f92d30f2e1e543c787470eee20c4a968ded10b623ac934884a813b0acc3ec888300ce0e1c0db8d770f4e1e7c3d087470ee61e3c3b692d3013a12d410c81471f1a101c46b8f8308ce487225ac067070e220c6bb879f0f42)))) (q (q (ReplayFast.packedGroup 6 0x5ac529818d0dda21441668259268921462768a89148a1c3433b819f02d60b9452944779a7611dc699484fa2ee2c84931437586ea20de04487fb89de1fec26584cd10632fa421289ba8ff713ac2778675084a317a33ac9b509ae271a313c4eb09de4fdc5f14375830e13240bf81650dce1b7c33a86c682d7189c16a825b02d60dd23bfccb1095a32d23a6ccb9283e316a3a4c74d25951c2e6e384ad1bb101a602480688d3f13b42758e09273e33143bf46758dce1b7c06981d7275917fe1478ca08b9734fc1468cb88b93379c1528cb4801f003c6478c5b051e319a007c00f1a9e0a34665458b8092012c03445178a46149c6654513893e48b2272c60309ba1a72260c8390f3a20dc3ed9334891f189c9ce448d8dfe47b441b8831104a1fe42e5864885ff174caa942fda90e0a94a4142638b3e169428e41fb8b4216a4429416782b2165a07dc29d147d038e24680fb091d025609b86891ba60c642c28023901e4ab200cc09510aa038c04a81fb00ce008c00c88c502ce22dc1a8808c82cf059c3859321117d059e1b78067063e45c43d3879f0e8e1e3c0b3887506a650042a488bc82cf221c1c38067069e22d49a992c71179050611786d32595038e071809510a9038e04a80e304a210a445f40e38d1a02540fd806701c605041ac94010e9105060a094010ce905060a0868d09ae098c0b38f6e84c7132428d802507d604b441982ff0981050626b88f281c7050404a81fb05fa098c27183eb252e04b441984c10cda13940fd8067063e066c071926489cb146c01288e305ff47549004263916e22f40cd8067063e373c2c4826323290bf6033868d06b9038e2c49194812b219404a80e304c71c6427240e3812a094404a81fb232a038c04a80670b4e0bfc1aa86e30cda50042c4884f00ce0c7c0ce826311d223bc37f84cd0d3e20e43f784f3092e1984476889311cd098e2c4819d00ce0c7c1b887a110361c34131890d0d9e2402131c19d00ce0c7c1b887a110361e9c3f7870d012a213c131869f243a125c47b8917106a241a131c4cb099a241a071c263012a094427280e30b4e0254272885b00ce21bc1aa940110ce067c17e44e58db21c4417f40e390b6067c42d885103f602542db884f00ce0c7c1b8879f0f1e038c43783552802162c43342fd83f602542db858a81c70e1c1128067069e21649a9886701c61394360426380ce0254128835d0e224aec0fd4095812a213c03381bd036e05041bd82fd208e3e04146826310f90bf604a81bd036e098c9828291054a3d82164c2a51dbd048e33e92a4812b048c2ff81fb00ce0c7c1c3851b037a143401185170372144c0dd801905a6172415690c705960b2448886e303020c7417e889b012a242c419808c8b93048c42785c90ff60e1c28d81bd036e143428b85130376233444d825b03ee215c14d8f4c8b930b4c0918387044a019c12b837f0b924e2c3fd88de8247048c432c2d32971215e0de81b703763fec1408f5e82470e1c112806710ba048a3fece031a3d098e033802300323a5a091c1230c021ff44484123909e1ff42ff8387044a06f40db90471f020a3412b81bd0372048c9188067063e225c44488710e06096c0ca888b112a098c1a6889c824718f40de81b92462048a3fec84f070e089403381bd036e008c00c825706f61ff48238f81051a02340ae8f008ffb0e1c4278067044a095c1bd87fd03ee0dfc01180190bfa0234033938b06a223823fec1bd036e06ec7fb8f4f051e40322ffc067063e0e1c1b281bd037206ec43485af10ca1fec43587030bfe219c447885705960b2430f86e303020c7442c8677024a21443fe92ca911f17fc43388690ff621ac38183870b5e019c18f82250046006431292bf10b2095c1a5808c8bff1fec4358865109e0e1c0de81b7037206eca0088592462215c16b825b208e3fdc7e68f610bfe07dc3988e4c90cb019c1c3822510b9048e03383510696048a431c62d0cd121761bd8256909f218c1c3822510ba37a412b8067004a00641a880e9118e213a431c85d03f6019c28d8715183a465242ec51b0a1a1862427c8f5085221720fdc84f10c6227c432825103f521f60de81b700ce3afc776828106f63c02431c84f113e218c432c42511f9218e2e4884f070e218c0488067063e21941a7887d111e23545bf81f70f3e1dcc93a88a490fb1094427486586de0bfc3368067063e109447f88fb0e1a2dfc96786ce90c7213c21288b8909f213c44f825110d1213e427885b10ca21bc431889f10d2067c428885b0e02236442c940110fa219c36c86e50b17133442d870100ce0c7c1bb87a110364b9c2c5484f90b621944378067109e0d64a00927b10cd2196432886300ce0e1c469834d06a2214442a8859109e07dc1c9939524d5234e43181fb11a6236c46b885891b7067c386885111b3019c18f838703ee4bc41bb48d780ce06f401281bb00320d3ca948177030203a408948d383f62174033831f0a36009424b84a32402234c265921c91a7019c18f886719e6491c42748959116500444a4123913a048c4444191831a064402c48d18ece044a467c055187d232e2538da491931b6498448b182565202457cff91ec6086482848ad9f260a447b14899814a009a449c19d295512362468cd90c6209e2000c001001a037a446d407075d221605d84388ad70d24a9b932a8ad3) (q (ReplayFast.packedGroup 6 0xe342ef869f0c82113c1c4868d0d7e1814663881903221fd234fc0690e990de60348d530d3e0de40f88ca48d3f01a46a981ed98da04346bf80d1000e38246bd8009080e35bc226934b186501a634f805b121e0a74418800903da32446d58dbd0f6e1cdc0348c5690631a7c4878283053a211427684eb1062353c7028c91244236ac9a58c5690631a7c4878283052a14f402d81cf05a6201431e8831008a32446978c45185920c629e86ed031a0b3c2f38279002e4522402c0d1000e476430c85e71a551a7e402869f106120de06180d119d2001a402c009100a0b4c37880d1000e20c435e84eb02c613a2418c83119960a7462d483185320a6c647480585a61bb40c681cf059e201434fc69f01a2001c418829b28ba353a418c0d1000e517464d480585a6034400387cf285231dc64d827f19491fee14893ee81bf02e414180de80d300ac02f860900d11c2e10c8c588de31bc43858c69052631b2385c299053e354a378cca118b60a54652469f850a0a0466545db8a660a6463c437986f2363c1438d4e8b93315c1478c2c886b381c5eb43899916140a06ec03301b90de614782a11a550dd627584ed001e38142e48c7a82d717642ed816b196906462b7857119624f9464b416ba73e326a068c0d106f2064432e837505a6125c1c485f502d613ac17582e5175210d4383931710561ea48c3419186f200240e78191242910d61c4816b09d627dc2678b5481a30de400480d1071210d46ce934b188d10d621a80d107b2215a21ac6df0dda33021bac38902d636e2068c375031a03449e04375807e03441bc853b071245e40b5818d09da05fc27584ef023203a4010837505e2186428a83f70e1610d4510849d144d10d6267837582d600fc1bc80d1031a05fc08c80e9003a008429d838905e213ac2778be309da2ff430c8c030a22145424e91c507ee36cc2088dc681a30de400481cf01a204340c8c84503e5034634f8379086a0e9429d83890a064ca40688375229210c2068c37902fe10d41d284eb02d621cc1e78009039e06440c6818722f214ec34f81112652034401386f10c311dfe5128429124d1bc61bc816b030e01c48f4914a8d3f0de425384358a760634276817f075212a401f865d02210e261bc84350896115c1c4816b09d6016c281890f27a621446f985cd29e1189e69b84111a6510d61bc9179086a366c621805b1dce002221ac37922f205ac34f843518f614ec01f83a901d2030c69d8627003a0634276817f09de046468e8db127e20f32313cc7b021a0f3c621805b121e357c6d88cb505021094394443586f214ec0b5869f22f220141fe803b1b860ea420883cf1b610e261bc9179086a2cfc1bc9179086a05ac2368c7b224a0e241bc86bb22f210d42368c7b18ba32d46bd85a102d61b9c0c384eb0042030c18c82131a26132c26c821713b910d622b81d706f31b7c37384c907121b042018378871305ac1c4862727d10e2626584eb09b2135c517437982d60de41c4869f082210d426584d909d6284a34fc69f09a61bc21c4cdd508aa0e22378c4eb09de136450e4435886a115422584531b8237dc1e78daa8713370c7048388886b10d4230846b071238246ec8db1079e366a21acde7086a370234fc4eb09de132c50e438988de140a1bcc16b09de189c9f485a706f205ac31393e90b4e0e22313c16b09d6136c5114389899e189a1bcca250846286a1bac16b09d62c7426789ee82d713bc044816b071221a41bc816b06ea375442c82a5053a32c40f88d5c86eb13240b586df0dce100c360883682d70de442c917902d6115c2368dc307fa366a0b5c375011205ac35d87fa82d70dd48bc837910b20224045816b09de219442d869f10ce1dfca25937f0de2074a3bfc4ef04321bc40e98baf26fe4ac468746f186a221aa34fd3a306f221646588cc726fe0ff4283851519521864019852b0c7a0e7c3d7805b22a201142b34379811213ac277837910621a7c37888548d3f0de4418808909de1dfc34f88688eff0de441883db011213ac277886d0efe2152436c4c901121b9c36f8cd10d821fea34fc4ed09d61104977869e9063216422b838922f24e8c65a46f186f20f6c8bc93a30efd0de641884d710b220c423184570de202241ba831f09da13ac27784cb06f226f44d689c712d60d4414c89971aca1e8c66784110fb6231ca5a89c486f3132c42c846308de1bc4044837509da13ac277842517ea2c4c5f5835105322e841bc8bbf118e21b2418c08910b6219442c808906ea13bc433886f06a220c2437c4ef10d72e74212899290cf219c434cb0f084a259a433c31f05320a346b2879f0f1e45dc433842513760d3c4c2486797d20d3c5bd48658d1a20da42dc4eb09de215642a8be290b31bc428143898de213b4275850308de115c2368de71b564e7c220843507fa10246a785d71b8237547058c57036a0e24025805b0ade104429080451119215e2768bc690ab10944da48518012043461346f182ba0dd22d8c10d1bed05ae0b5837509d6135c2658a470de216c454e835114d91bc627684eb152516c60b584990e1a132c1ba831f09d616c43788a9b0c020b6c96e46f189d613bc54086f108462a642d3954e8b6305ac26584d709d62a720b5c4eb02d62a2a04cc0990b6202720b5c4cd15220dd418f835114d213b45448a450e1a0d3c52e8677033e) (ReplayFast.packedGroup 6 0x1f7626d84cd14251f6609987b3825e009a3c2c17b256d1da61b580f503251d36174862f094e33323a5c0f7034204a4088473d967222b475641d789ba075a399c5fb09ba3782396c09f04891c8e11985848e3f014c02781928e3b14bc92e46f7875a1bc60a581928ddb36341478d288dcf0b546b246df8dbe1b9c796846b1e291b9e22984551e391b7ea5e8f368d3f19fc1a686c48cb301e40c9463f8c5e49b2313c67106662bc2302c2f1022d17fe29a8cab03a617842f182ff0b55128631684a10cd1071629681c4800f001c46745e9800e220217fc00705fd177e00386588b97001ca9845c9800e33ba2d8c00719e1162e0038d548ac7001c4134557800e344229fc0070e3d145e0038adc8a07001cac144ef800e5302276c0072a5d137e0038c148253001c0944485800e51da23bc0070bd10fe6003949e87cf001c89343df800e54ea1d6c00719c10e9e00392e4871b001c5af4389800e1f621bcc00717e5090e003824286eb001c41642bd800e155a10ac0070f090806003916683db001c8b740bf800e02fa0ecc0070ded064e003819283af1beca0941ad832e0cdca9281ac832310748ce40d18b0a49fa02dc4fb07cd011624e8b048013003406c400780b603440038407075a00240228d970ac232c202dc0d10802001a022c0d1000e101c02d8045075a075c6128ca9005e064429287ab0f5a1ebc8b0877d22c645449ed83ad184a011466495031836325c67e8071286608949978cc683af00242b08045001203440038c370ebe1d548a894330816369a0c8c5250b1620f20c6c75522a250820c3c49d163505fe0c3875e82d714bc3fd4069a31e141c8ee400f8a221862004c06903e201a4004810d001e309462d81d706ea332c22e816b031a01a40f78c9302fe06c4015804b01760e3406880070e5e1cdc8b087cd0e3a1edc3a5888507be32c41ff8cc707f20e84654417f831a003c62d86091849003e00782a50a05003e0688007080e075c6478031031a085400792210a66137c0bf418d801208540eb84ed09de06440c6924d057a140c0bf82a503b2003c91081b483b313b427781d88323075c1ba838d001213b42778ccb02d632b460d8c5b08ba02ec02d8c250a2e162c01581910f5a205c65481d9a7320f3c2828d0a832306c438e8065008a06c43be87f50e3a07640c88201044a331c9978c96831b075c63982a51b8105fe0eb8c57054a3082007c1d71b560a94638400981a2001c0c6817f022600241c4945d03da08540eb800f1a9e326c69d85c91a5e1214227934a801300240688007031a05fc089816103da08540eb800f09da13bc1d5837907f200fc07480c31a9e34ec23b8627089e2f821bcc1d707561b7c27686ed0cc20f545e341ed801e03440038d3f03da517463f41b5805a06d498641ed83ae37dc1528cb883af00240688007285201a455793c4836b46ec21841878e4610c2004c1b5001e0344003800918663094616829f28ba3082004c1d706f2002402d8069001e0344003818703da140c086945d1a7d07b61bc81b5042a01a4007829f1af635fc32e88050a7610c40f68d6e830f016c1bc858b036a0854034800f193632d40c38cb900561974994853b00be32a40f6c73708b61edc40b41d786f201a40eb8769030d075e02d837900d21cb406981ed03ae162c034800f05ca1f3c3fe821d1a950de60da837919960e9c6c744eb889a32fa1d3c29f001e353c41b8c8e86f30de41d34431805a1fc21d3c00f1a5606d465282a5106e31b21bcc3790bb206d4034800f05420a8c64d8389195214bc22c805b0d3e1904612856319d6331c3d9869327490de60da8215196a379c1508d7a842b10ac8bc8e0906e906d60f8806980d208546b583791aa60a8415181b486f301a410a8d6b001e349c068800706f23284152945d18d10de61bc91dc87130344203800686f308540348d6b001e349c068800706f21afc1c48ca10a820a941d38c690186338a1c4c0d1000e1afc6b4850700b6011427584ed1c0a357c2ec838d121e14fc6ab91750f5a2d7467f830122fe0084109437980b601a4068800706f2243c29c853f1ad2355c0b1804500d213ac276800f1a4e38146af82151ad617641c691750f5a2d742198cfe86f301a410a8d6b01a2001c2758ca1054a3804634421580d2003c69380d1000e063437685e70012073c16787cf04ee08543788ca10d7a0c0467f93710a7614d46ab8d690432462a10ac069001e349c2f386ed031a00240e782cf04f2005c0e6400f80d2003c1458289050e16c40c381b5921e32820c3c0d1000e45e44878503001232d40868cb9080e32a4226934b1849003e12c81b500d21b9c0c6817f030e0de406980b90522003c6a984310632363c8bc8d7b1866177c015805b0012044c6198049008a034400391791af60e3432e863f0fba14546c5805f0e5e2d7410a8d02801f0de4007805b00d20a446b5828d1942034400391d90c7a01140348c2f188a32446ab400f86f20a3405c80d304b2034400384eb03e2003c55791790d7a00242e58cb508a23094015804911061ccc39e942f01b50de612c83790712140a2d8cd6b03e2332a1c4c0d1000e50a40348845071217fc6b5438981a2001ca148389051e16c436f80d1000e50a437684970cc213b420383d9178d0e2606880072852016c4228517008a38240da8cb51996))) (q (ReplayFast.packedGroup 6 0x18e34080629943094c00c4c9b8b46167412980190a390af60e782bc992f13548be45cf8dfa173a649c34b25a91a8637d86a0991f1594a10854b1fad323614f82a11e01322e763828d1fa10eee129801907753226150828b1ed51dde166944f0eed284e22b8a1321d931fe2f8933722712d3690484c6909b513c42648e791ce0b545a64c7d8196064a51ac021026628d263dc0f7255e1bbc61a42a9855239f225fc477097d31e63b0849087771e541dd49f7a45627dc92086de98ef27b457a833f161931ce3b0848700b10aa686a8f8d055242da638c62d1999319e3ca81d893df27bc0ec4c5b949a319c520479194c61e42539cc5b287e29ca139c33304e5171e19c85c698db1c44363466190a6198435181d898d30c1413b464f8e0a1804327851298cf0cfc4e74b478cfe2d1a630c6e50d8d316e19c833713c53166238845d21552a5e3838372951f2a3c62d8499152d2a3e62c8a8e915322a41ae4c5fa312467c4e942bd8f860af262dc49f18b3127454442018a1e145431d8200953717a454d4c578baa4654630485b830a216a4fac5611f2527ae50689eb067a27d2629c06729de0592623c32f13d505fe739817f1fbd311618880cb04f927a6191833b13d1310e18d812f10ae0c5a620c68927c5284626d8a10987f1bfc8e14c3987a617a4a354c37a3724cbc00d83cc85f7136c17d4c3589da54d428e46358c6a156a619c3690325250e4a1821d18652cee2908b3a9867250c10c9018985f1c442ea86e529ed2cee2a58b3a97e32fc471a4c2d806e0eb23eec7dd28fe2862517c6e10de61752514c4cb145d0e26613838914520f32613c05501ee0f325b7cb6f1e9130962a5915f19112f8e5f18219043a3f1a5f8cbf11c9130867fe8f73043241ea60ec6db1a81306e28783cc982b00d46374bf597ea389c10d8e2c97eb086410e8e429287250c7ad4b41911e04ac5a047b38a7e01e43d94bf38a0a496258dcb1b109103ee01580fa97e3085c7404beda9b240ba5f5cf8717663e125f3c087004d2ece2b98bb297c73cfc10d8f42976b14ac23586912a152ece0358411282e50d25bdd00b042e41ea5b7cfc9042e3fa25b1c583041d2d7e02580491fc12d762c181d896ab03dc31d484190820cec1a3832f16d92d065a08b9b06622d8a5a3c7110d852d0619e832316f1283619a83410686283259fc59d0b461de45274b3ba2aa018259cc48509fd2cde2bc914e966718dc9534b2f807e5452590c30104ee145459243bb8b0e14721dcc3bb0772364a58dc037022d27ce0438081108d14be2978533276e3f12249c20113e5062e377818b09252c4e341831c96231b8c58848f391e614fa330c8530cc10c262c183089623161c31b4b058d124a8a250c71709412bc60978193018e0c7256ec3f926350c26184820e953b083410780150a0e452231fc7170c7d2a6e00383ca952700840544a8b87f21864282863a95030af41f34a5da7e609e235bc6ab0d6d294e9b18440949f18dc0ec4a478dc60c141664a3f9f023d841488eaa947b128cac04a298946044a486cf7f121a3bfa513c70f07bd288e5d98bb681c7203c0714a2194363e642378f9e943711b42388fbe921324248904a1388da1b7a4fbc6df08e248aa4f9c6830a3927be58886350a392016676880528363ee2368c19d11261b4466a49c7a46a017a4e2c4cb09ae2ed233ac675099613344dd49bd871e15a24d5c423135526b66098c8c88771a1421d499788ee0de61bc92008d6f1adc0ec4359860e05441ac4937926e11b42379088926f420c23890a2924f11ac77d49178bd20f2231bc6370c66147248acea11c8e086471949118d0a243e09a84c48b0316040ec490d851a4112485c6550cb60762484c47108de43da483c6bf06b924067cb8eb708da3eca47fc1d9063a0e9c31d48fd874e187247dc30706a523de1838079283123ce183819291df08941c3836d0d6a16842d484770a3923b60c18189013e54148db48eb8d521ad40ec48e98cae197c0ec48e796820b5c5cc48e580ea02a246dc8db11ca437432290ce91cb190c32390d291c74e3440148e1a8fe284246fc8530cc52376082810b0325236e83e90790c8241d221bc6430a4610da46cc3d309160f6246bc071299e083246ac06f0119234e46384a718f9233e0e787c3074e0b1c2d8851c919b1c3c36148c5830605ec0b2488f918a223c50248c5867a0cec50c48bf82b6054c0c948bd894e18ea45cc8b9067a0cec51448b9975e0d1c50448b788ce33dc5c187b7001a1cdc44148b5a3760182456d469163d227e0d09156913b41f41528eee91371d9c2c548978d5a0fe244ac3f90a3922467c384111f09223e1a38b9a911b14946f7488b8092152c8ad4889853a3e4a443c2bd03d122166d286670a6a214a259c879032512060618026816b02d4059819288ff1fb43f487db0fbe11fc24086d102da12ca440c499106a4c3ca5a487d824219bc59744b78a7612da437c7790d8121b652b8a3d14820b642574867927624dc16c894690cb219449e44bf8d0a12fa432c42514e9216e37484c485bb14c416e4859854a434a42bc3a704f121565968423162512f625e88518b020fda422c983084a2dba2ccc5710b3120f64ba8425168d20dea54898e90631a14262482d89e23602413c133004d201667682a5051a41823fdcb0908462c023f8c2191eed) (q (ReplayFast.packedGroup 6 0x5ac5d68dbf0e222d640b081f318ba25bc2ea4b59975a1c446df81f318ba23243614b4396862b8c16d82d516b12eb66ec8bad1b7d37666ec8fb702d609444738f57268d37666df816b034203940738dd89f6f05ac6df861701ce03940d08dd927c2379e8549089214e3f747388521181537661298019145e0f4c0a580831bcd36fe129801902d6339e7af920a975b37940f94b4395c62d0c16b8bac9537027c46e418f8306063c54d4a0f884a283a647c0490a9636fa0b5c16b0c0f33440f9416b84a605ac0f986072aad05ae0b5840b145e09441299219119200dc7b288d5162e2a1403688dd07b207cc62e8ce70636533446d932c82d7094c205811719f21e1490b840111923074aae92931eca46f47db816b04a2239a0b5c251022e485c67c82531f92102c8de84010f0a55744648f651f6e30742e281f31bb2518c9d1835d20061a3438884e1122e4be4067816b0a4216444069151191d3f2620584010f0a55744648d9719f2485c08b84c904a63d948de8fb703e6518c18d8497299a487441b4fb7894630e4a3587110a224f8c2744fb38e0a1922571c4af15f20b6457144ed81ee13b2770cfb3053a0a147704fb39e260a0c8294fab80ea23727cbc033005e38527cac7790d8518de31b92929eef092c8c74f758ece482a7b7c4d92601239e4738f6e8cb301d432c4f6f895e2b8416c8af489ef3d9489241c589ee469c0e24f6ba71a1d5a7b2c01722c93d7e04580830ecd3d5e99584a89e9b121458b4f498116020c3b381109e2b14e40f940fb8c86148c07d4edf891218ea1d0c46b0d220e8275ac4450dad3a5e00e80a91425392642087909c8f480436b4e298d4e177a705c3f92a5526f612980190b6616d44de4695a68242a434a90a0978b2f1421289a898ef1bfc942938e93af246421289d697e32fd45f840ff81fe31da6e1c19d271d0e866e183a09c130a848444c77814a525a49bcd3b18ed249e49b8ef1124e3c025aeccf516ba2c92703c291207538162b88d1a9c0740248524e018ae237de10c8f549be746643d54c9b912e1a8c2f48c9a9bdf19fc1a94ded82c225ba6f4c24b0b090a2e14582a31dbd379e00380269bb342948438fdb1bab35ec6374dcf805e31ba6e3c7ab294e22326e1d199035535fe01780351c5530867ba90868c1b18346bf8c209b8314ac9e391c89b7f47f42b24c839906424a6d6c52d1b5a072a6dece71054a384a6dcc477088136c66d8913a9b6736cc14d82851c5136ce72e82811c6d2eee4d0842517752fbe2b88f5497c310945f0849f09322fba6d8c49f093226fa5f0c97d084a12745f04187895e127c0c345938b26071a6d5d08123163de26d3d06d23163dca6c4c01d1b11368e5098278986b03dc4f78c350dd655aca844d4f807e0eb2669ccd31a9d36763538d9b951607626cbc1a90e320e12542c5b704a6551c58b430986fe0c240ec4187830e12ba4a3ca85128d363e2e684f49abb17046c74bed9aba2fb410e8219202935766ae8fb69b1f029c1224d8d80e621426c5c8d5063518ee0ec85e90c75362600d81390e3d35fe10d821d1e9d35ee01780331c252dee93f80ce82d73bf484290a702d6410a306cb7b1efd181e039840c89f3183427c86069a230f6c6884a85884a2a126b7cddb0c2d35ae65a8caa9ad301c46afc23728dd35767ab821b1f15355e12989629aab39ac3488e6e9aa7032c18d4cd399a63e2c14b8fb8913b22747b94d4f9ef241d4150909e9a97284c13d4d478e2e1f426a0c801083128a626c84d7145134ee69d8b9b068a281269fc28d20912d3e5f0929b169d32d628a8cb49a770ce419b8a189a6f4c045c84d33a6d244f45864bd98996135c5ec4beb9ea22fac7a14d2f88ae42aa696d4e91f291c862a58720889f113c2348eb4939716ec12249b19396108c21489b09a4f349c7cc4d2b9f563adc22e8fb89a4f43e4147905494d33b4c7628f0517663c1a39ec4b50e7922e645c8a9114d20cfc4ec4d1d99523e3a68cc6ad0d46293a689c5c12911344609084b09a1f0ed41f6851c94cf10945334d0d883a4932607c29f181d34160ac815103252c463758b1097f309eca2c84de9397272c2128bf898fb009c509c0c718f927de206841f1a091b7e4fb86df08de284a685c6ef0dc2198a683c28d054a3f52681cefd1efa0a348214cff8a6a16c435185aa99ef52142f38c338196031c6198276995b1c3c3314c3ba43630ec6564cf1871e13a22c0d45907f115f62be8580962b4c0457c4965962a10a4211896499df2c3c2118b1e99db0d1c19d8afe99d7184410a4ce38b0615fc4854cc5998a2502670c6b91af130d693e8c349877486c61d846d223d332e38788de949f0dac527427d861a502c13e4cc789b2135c50c4cc588522a32660c6eb0dca17cc400445388a6443a330c70f0cc132e69808992996b14242d54a1f943e10944964cb19002107a656d0fd08de43d2654cca9053e0a1c7744ca9a09e0a347874ca79eca3abc1448f8294ff25042128a7e994b00b49dd40fb88ba03ea23ac4dd08e9139624d935c89a30d1427244c189a21302539c45b28891b3e37f86ce93d305ec8e54129834204a24e8c9e913a128365068a7293d30cd44f4470b8a5a1c2a634c707262d31162f78c688e9f06648a9469f8e261a7a289c7050a25098e65082628e4f1d3c39340a381e6028a340c5ef1889) (ReplayFast.packedGroup 6 0x171456f866d0d07144461b8af906d21a0c1d38d2318852be61aa85bd0e7a0e9c3e181db194630546c2466d95be0f6430b849707a6174c2e882631afa0ed42aa882f088219b256fc4af15be2be48a192548cdb185c13285c50b1243d46be836905fe19b443584d727963b2469694eb138631dc016888b084a4d7a6bec3551af943d67ed8af88e4309943904857a1ea215a4d9c12702c925de4bb89b32592461a861c06d01511c8669689c30e423b2276fc5771dbe16c280ec45720fd3f862d88fe09c6338c474f828f1cad239647286368a070e3c42985029c130af40f44ddd879e106a652c6db20391a6637d8698992f066c93980b091cb233c599423f847e2392642d0d32186117478547c18176115c3e04c739e1a3e34146904c96633be495391f4963b2cc458e4b6d8526382259fc36b167d298e9a8888884fb01e413e46358a6232922decb6d14c50296052931c8aff16f431a44bd869a3212120c57f048101ee03d84bc890306f424048f58032094c47a49038032094c48140eb81d600621c4c389079123fe1b488fe873314941cc4b4d8d0a2d32629c01318e52a2e36d8a8a877314241dc4b3f8e222cfa43ec1a318a5135626a887c919f06f446746f7806e1bda0cbc197192d21ee29a887a8c9f127c3274c41826e31024d6c2d3135934362018d0d021a0bac08782e503e2095c20e8ddd08061074204840b0116464c4b24d0d99a2100c2058d0d048e06a4459933b070a32d436c86dd23323d948928785229e37728ccc0190116484c55580e504f64662686c4030812128c68682569bbb24fc1d88925135e2594300834101aa3c4a514ca291bb94666893912d12c9464e1b680190e7a203c36f83b10b82029c509912695c73f6c57149ab853641b21d8c3b1085226aa8c2c1f327660f5a8bfc5c1224f2a0c4cc5039a4fe19f41f9941893eb27d485a4a83876e449a49fc93f1505287e81c9450924b287c2148925143d42e62fd90b8a2fb26641e6517983c209124fdc34113a20ca44fd5177949a136c4e7517583de357412b516f9abe07625b6c33506520d0c5b64d5384f2354c13b5167a6b229ba74cc0c31d31459689890889d33187474c8274a2bf107412b4d0d9a1a07ca8acc57b28a64b0a8aac2eb11653f6e6968fdb29d5032e13c8277019647e28a9c1dd04ad311e4e88ae9188e2902120c24127f5452e11e825695c72b8c58a514585ca4452745c73d11120b9413c4c8d989e187407a858a913b07749954889913a3a2c64688891d59323614b82951d7d227644e8c8d1f020a8c7554fb78db63eda8a1c19d12c145060ce940c9d170a64149829b1e2537ce6f98e8aa27b07a40f94ee19dc2505289dc9e904ce40ce01e83ac9f630f4c9d981f29d6f284c13a485990b240cca128eb688a346dc9268244889f113c7d884511d7d063e0bd818ea16f3c347c682a521b1405e85b90bd202e2ecc7f25117876a16f420c44bf8a22216c25f48599e1621647c550cba29e106c2de83ca96f72dec89c5011a0222c226f5cdeb1e6d3cbe400914e88d3114423490ca8a333cbc88b845d221911ae237846a84cb14641328f9f0a463e6a893c899083d444678182a5216943d61b48274a1e704d45d64999804e2264aa2499193222662876cf19051a415a874c28d1e052b963128ae48047008c13b50e780ea439602880a8a1bf127459350cf83b632fc3dc4b7d885210945be50cd923a10a44f850c78e0a1932549cef9075a2a4c0744d0d9a1a0f4a856c02f006638326e2cdc5179d42ae3568b678b021862504caf916ce0cac50450a5961a2bd49c089ec9173121c92645ed917239242f686de88d711ac7814491a3d61bbc2484a19a6ca4294a478a18a14b0d141958b78a1270d9c1b48e489323108c2148990a10b26c42fe89aea0ab104c1e94c178e0a1bfc3848c169fc33f840ec489981422262820c04f083d40e636e93aa8a2f284c28b501d8dba156a809c6db25f5249621189248c6b0efc31a44b9897213ba808c42912c5018e03182748ddb1bb4651500b8206064a0abc157029e064a804c29f05423c727f1cec9138653aca738d2c9fc30af42e14fdb93f23b22230c4611fb53f5e3bc86c49d3317bc555431183260c446a54d7d84ee1cf23b0c67d1af9146613285310a4e43f224ac7610272009c24a80510325114e22985189be73a6474384551d212c7659184cd1639114ea07845308d637ca229d40f08a643ca598c4cb09ae2cc26e2c4cd179111866e2845f08c242d26e2d0d308d642b2248c0f709221b6c7eb45ed9ba6033c2f645199b8a146487c844d22213f6e86690d908ca42ba2f6c317062a17b499b4a0394063c327ebc6e30dd627ba767c61d04f203c40894c8999123b3a7e8cdd325813d467c395031ea13f267e48fd71fa13f2614f8fc89faf0a348c590489fa33ab48c58f029f930a1c8c58ee2991332247df828720cd3ede37186eb0dde27ba619cc3304f13cae9f08617126e1f7427490d89be711548724dd98fee482a67ccf8d05323c3264dcdf30b2905ae129801902d61c546ec89bd1f6e21dc2d1859d28c2237c64d8cf91c1731740f94dd99f6e17440b587151f6e37640f98e0b18ba33e24e1c9c321d23cac22c8f189f6f05ac38a8c1d0cc63d5e9d181f29bb3198c6dfc6290c56098a5d6c685098d2d6625383d88c0f0584914416b8c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef60d3837b06a60da425180b30aae04dc277947106ba19fc0f7824903e204342538253077a0f0c325c25301562ff47ed8cee8a53041c0d38485063e0434253849704a602ac1e7803b080e14a404d80270a1a192c60c8d671ada2be4393464b895e21543dd887487872abc358840d234a366a03dc07b0c960f0a443c1b913e5192e05981a7110e0dac32548878166093c1248523092e069c443803927464774aaf8d0b0a0e14244668a89075a25dc7708494910f02cc0d381f3039e1f0c4238873820a1bda423c06713e5148e0d3835d06a61c3c1b4867f0a46192e07a86f72289148e1b481a70a4607cc01c83ad108d148e4438a811df2485a1e1c24f00f602cc0d394c3006e0f0c0f58c5d1afa0eb48a681850dc21ba445486c312ee239c6a843c380f6069ca618105016607cc0e787c30ded0c2e29d955880f70bc403d40cd8d9225da03dc08103de07c417582e50952041c08682d3092e069c12980ab061632dc1ce80b5023a01ec07f83c30c2e2d6c2919237092a533468e8ba3019a13242c08a7b0e0a317a2c0cbf11a920184945854b0e6e192c85940cda46e533403380ab17ce32dc06692051f922fc4457928b21d1148e24b8253063e2abc1a98137025e1254286948d14da1734511450d90e62f9a1e1c1ef095201ec07f81f1021a0c2c1ce82eb0166125c0d383c300ce125439e8a1317cd12564f68a4315ea492458143c3820e07c4086839d016a32dc17582e5078501ee08381f1021a0c2c1ce80b5023a07bc12482eb05ca0b4c05981a704a601ec57f84950c2e003c1e4850d246e2e3c3fd85231115143630b8aaf0d620d4c2c081370c32141ca2d89f6892b094c24a850c95ff31fc61985110bd60f2497c450d8e7a1fea24accb70787125c055831f28e20d4c09b8c0280f7041c0f8810d06160e7405a81ef04920bac17284a90166125c0d382530026007c00e809b0786314c244850d0c2e2d6c03d840d155e1abc2708c9f092901ee5ad811d05a601ec8d286730df21ac418b87fb1117533468e8db7161e03545d1450d996e0b4c055850d099234dc5718fe3138634b4a758ec9194630dc0e0928b111651c42e690b28a1b094c055840d0dbe01ec8d286730e361b24a388ca316050c2e0f781f105d60b9425480b3034e094c1fe803b26de101c284850d0a7630cc82c8aff229e03fc36e896f026a0c2c7954aff85d6416457f904d004d416608685571152216c3b290930e7a2c746c0504d825e04c41a986c91e552bfe17584a9021a0b4c00e8c53171e1fec2918e8b15fe403c08e88a8a01f36dc5c7947f25fd2e765d28423176d29065ce84231755273e6238a45139e491c5204fef91520c527f4d08329223bea6e8d05921fe43ec7f78437210d209e08281bb017e2374413853e9b7338f47418e5f086e393a6d1c1cf0f86445490b83e69b0b0bcc9ef4d7da6561f9c254400f8a0a003a6adc6bb1ad5354e33e93629a7f25dc8bb921d14810c2e1ae835306161b0267fc8e11a6d01e603c830d1ab6352a676c53b26512876a7884d90996108c50e4b4f97521c341b987a30f0e33b42118b4e99db2ffc94d8b56993f0da4a298581193d1ece08387b30aad33662f380ca994709945fe4a5994262962294c6b10b024baa291c70528f509a6134852321fa14a487d45238a42148c87f47658dc21d924bbca0d12ed299661b89d5066e299263bcf8d1fca42bc0da8e7c98eb5334903893698b702040438766988734fc7c14c37866a0d045024ba39746173453c8b751696096c4574b3ba1be12ba511d21d14452be62e68b3a908f06dc01c9149108e142457c4c1b95ea2c1c521869b13d9300e5fe948b095d2ff615f928b1acd25de4bb8c5a94b3368ca2c885693a732a463a8d1c8657296419589d297d3145431d4bb9841a083c00d8c1a878b372c1228d5d07892ec686d8f390546448a5d1cf9121663a040da8fe896b706140c18b5a97031b8c36c8cfe96b7284ca4249fb93f6311a5a2cb2b1f8214a47e14b2b8a4e148c2908fc4961f2e3c97e8db695ff34d41ae4af980e228d256fc6e90d8509f60c98a1304f92a266d193fb1aa52a1e7c6904d1e1a374486a4a6d9f7a3cd4146906494d71894a4a4a518432403a45dc8bb004d27ae543894881c7336407149918a860f32070c2f107b2128c24b899101c235e435d8ce10a6a17d416982eb05ca043430c93290bca0f4c0f8937904ae225c68985c1076248148de89651f92210c3368705066a0dcc3d1882518d219345fb8b5b085225e24c8c3d9132203840f7937905d6343412b83d30d6a1aa42f484a3021e041c8db819311ee357461c801323e526461ec80e112f60bac4c8835506ba0da4095825707a6128c8db85569323038468641d5809207524bbcced13d51a0e1d98d408cdb26442148ba281c3169c070450194d62944536850114b1171e5448acb17024d4c5fe40e185e20f6425183d307b2125c12581f103de09441698acd05ca038430b83ab0ba617442e29301230e1e8c3ed85c70cda1a0c2648263076a15546be8369105e36e433a86df084a2fa2336cae725562caa2e3d3010992067c2d283ab0b12006426684d712ee109433683b504c62b7c58e85c718052b7e1f584be8cdb067c4be85c7161d03861e983ab07b2125c3368aff175e2ee45d88b450c024aac07083e08cdb185c1e985d30ba2) (ReplayFast.packedGroup 6 0x30609188510d8102260a6900a80f71b7437286c2804b022403d80c104ce0bc401280c100f61e4c0be86ef224a03148f58bc6804b030403d826705e201ec1ec80c1081201ec3c9826703e2307c370817d0dd20da4379836d06ce44941a9938507fa009406283a3080e1b1c2c384912126185c3768186818301ec06081a713d230b408b40c1818204dc0d380b3185904de033807b034e316c08940c185e20bac03d9191060e030447d8137020602d209bcb2100e206ec03d835d06a619fc0d3935b11a22f1c01c84951abe04dc40240c185d60bf489280c3018222a217ec07b05d60d741a981a70226479c17e9528860f01ec1eb83d9034e0bac01d80b3075a044c183835300ce316a183c2eb00f6069c089929523ce03cc12483171fde0bf60de8c5a849b199c666861a845317a41e542038ae2080a097d3cb15462932043c4d909ae278a03dc1a7016601ec67a8c2d010d026e29085cd11c636ea043c07b037627cc059807b19ea04bc04381070376069c12493bd01361eca097c07b092e08a409784a50946122407b9239016633d40d3915706f201c46af824d016633d40d3915700f20de40388d5f092a09240f8873d2676161430b83130819093667a830706b104be03d81bb025e27ca09bc6b11b3504be03d80711abe33d4059855705fa04bc170824d0706463ca578be8825f01ec0388d5f016633d42ab82fd0452125c0d388fb228a07bc67a80b3034e09240f893852676463c2c28137025e32dc283851509de18642068e8b09922b8a114c3cf04510de60388d5f049a0e0ca578672862f33d4038918f233a143c1c443138d5e1a94339430791ee0c1c35b930685fb33d432b865f11d20c4c5ae422980f64dbc2838249231d05fe17e906b1f8a0a3479e411b8a5e046a07fcf990432407a03dc07b19a203fc03d84090166069c0f981cf0f8605fc616852882ff03fc059817f03e6073c3e181a7185a211a0bfc0ff03e6073c3e18249049e02cc0d38523185a530a07fc07b081204341ce8107016a069c24282d30166125c12982e505d60bc412481ef01fe128c1e9843500ce0de42fa85351af21a8c6708229265242ac0438317076e04d40bf8c4714be27ec57689d10a0105fe23583bd240a375c2b0817e877b0ef4543446b815631cc68e83bd240a17b42938680877b2ea48b98a970e0a1e8c3cf88250f1e2fdc2e34379816610d4204825306f225dc1de8445081612e436f8cef29fe0cd452043bd92ee1cf41de437988120994059843507a60e740d3825306f209642228c331d6e32d46e9840b09721b7c5a78c7686f3019c204839d0166069c129873d08d60edc25c8cb5010e0de409a8b1d15c512e62018d95229d11ae2048cef0816280c23589f4886b10241e9839d034e02ac483835d06a651c435d8137025e099427786df086a0edc2868ae3291a349c71888b5102d10d6132864a81ff07bc12482f105d60b9403d8409021a0e7408380b50166125c0d38253095212e424a84350b0203fc29a86a326520c5ca6644359ad6102c7958fd10e7903fe0338409073a069c12980ab0b0214d467093290c3242ac6398d1d0bca03fc0438135086a54442af88e10bda1a0670a928b1e0517b62368d2e8b030474204839d05a61cf475b86811ba6102c2018d950d8a453c37c900e89730bc417582e500f61024086839d020e02d424b80ab063e0d741a994710d7604dc1328c0280f7093c25c80ab034e02cc03d85811922317401c9125229a0eb48ee80c111521b8437481db0a3e1b0c9459093186116060db89f28a53069c88a82491f6112e603d80b3034e07cc0e787c310e6221a1e1d0071ef6086485043bda46e311a03dc3bd021a01ec25380b3092e069c05582e505d607c40f784b90c2e33dc91b83c30b0214a44e889fb0655160665b8c47139e2fc46a494e31f222be47c745299a3a32dc2c08fc9194e4a2c71643c380f6129c25c8617077a069c17280b319ee48dc00781ef03e20bac0338107021a128c24b825301560ff41e7803b080e0f0c29d809b0eca24441148529188e273c80b8bf117d629a46778b5f29be115c864452984a602ac2948a5f1a3a2fac5348527051a3f3c72788af0e6114a6639948d14da17345b544b983de09240f882eb05ca0ef4083810d05a601ec25184a70166125c0d38529073a32dc2ab85ed09921c7425c8ae28e3b132408e8541073a019c0d3825301561cf42228c331d6e284c2888dd309d2021c6ca8f95224e1be438e9301173a29048b389c30c0234b42e6829f1e791c7665b8d3d18be16044a145ed873a094c05586c90bda1c6c3948d3f17e2352403094e30e6e3ab47c18f930f6e288438e4729834e1214129873d216e29647e88a1303861432294c1ef03e20bac17283bd020e0434169807b094602cc1fe83cf00760f0c203809b00ce069c12980ab0d9225dc2948729163a020442d88ba8e531cf412c8fd1143a2d3a294d0b71fca14a473e94e11f190ef608681a7228a0ef2393cfbb043240c2294ce9d1f7a440c394911c877b0dec083810d00f6128c25380b3092e069c05581f103de0d4c1b48557090a04bca38813709de0ef40e1850d078632dc29488c117cd14a65fe8ae287870ff46ee43bd834e0dec1a9836900f6128c0598557026e13bca38812f06ba07bc12481f1021a129c2948cb707a60ef4a35800f0c95)) (q (ReplayFast.packedGroup 6 0x1b84205810d27221b14204817d04a60da41b380e11a6620b20c2cc5d06d61f3c0ed8c2b030a009417888f719d2185c3b2865f881203820edc7c3039e076c993817c83b70c2c3dc836b0f9e1f0c0e781f3030a1e6c1b587cf030a0c2c0ed8cf50cbe117c4ed88f719d1197e1b4836b06ce2d245b88c4b15da197a4edcd81042e345a0c2ccf5030a0d9c42ac15d11511e6e086817d0616076c3dc853306d61f3c3e1818506ce433c22f8855189230c40af8c748d2b1a5483e90770d2241ea3c8c51d0c6f079431b40e381c611122dec5bd0f221e6a4ebd1e702c91e46346879106620cf45744907920e181417889d693b3483c0678b1293af275c0d0812b120e039c4ea91370cce47bc8f48a3493af068448380e700e22756012801910910c560958e990629090620c82410835274611981f2920f009400c81a1120e3d7c1c649cfa6ae2f024e5c1f3008205aa4e3c4a7123300945e049079232241a4a0c04103e52466073812b06d22374072809f004a006444c815d020a06842e494cf009e1f9c74c861d0a2a12e222ed0eb21fe117478d4911804a2502483c2f10f09238665e8660919b17347be48bb837a4f4403e8c7c886710cc44447d98fb247e20b9c5af0b1a05ca23fc499085a132c23f8fec909f057c29748099b964d5c1de471f80420054104872c8acf0c946e544ff804a06ce12b837b03e5017e4708f7120d2017c7ea854b1cba01240128527086214044fc872f0e6e1df440492f519fa50cc2b28567044a41ac2e282d72676095c8238ffb06f6085c829405fa0d2017c124824b03de411c72e82331ff608ec4708f71109e3bb40d9821720a61c7c27f90610cce551ca1641b380be08cc72e81ef208e213c77681dd03be091c7fd8225037223847b88d4d1a3e1d4c8ae886d0366199c82f80730fee14ba427c8e11ee200b47fd82b305321d6c3da8cfb20b610241fe906b117608642e68dac8e3f35340ae852e831b149c0c68d1e8c8f149c68440d98c5e32b202fc84f20d223843238eed0e7a1c7c09d8e5d11c23dc401885270ebe03643ad800d0e6a017a38fc84f11c2191c39e802520a641a47b88e5d0ebe1d6c3ab87b5232e33ec82d803b0812101c2cb906b20ce3fec34b870a8c8f0094427905320d223847b88647162e48640398ffb20be085c0508e5d11c23dc410b85271a3e1d4c3ab915d232e2f4c835918b1199191e47b803720d206e44708d4d0342052c38f94cf004e01b424288dd0ed2040c830866714c6411c32384ae91ef00940728f64909f23847b88d4d03de213c01288f702ba00dc27f921911aa01b47fd88dd04324184835840b09e2419a47bc02503de411c72e9069037223847b88eed05661d6c39a860920ba15649d98da305a24a9c0ac82570db61bac1ae8b3f0ba9213e4708f7120d2397468f875b0e6a213c776860920ba1e1490b855927660c946d182d1249a056418988a8909f41a40e78e5d006e057418f88e11ee2347c3a9915d22c60094046921900e63fec82f93a92a0606cc42791e291c3397464888e120b523a602489c719f9238e0128256886b07c421a48e183d63f547739068919b102482d48c18a56326a45dc5710ade40aa45ac9ef045122560ec85df262a1e02445d3150c321e042f28c7885170a2ca3e8f00910f1b240ab913515bd21d638885d490e7068427748718832453c1e7929490df1b6c6fe485ba0120c5a42ac0490a011fc680087f12119164e296859290a3003c29e8894908f0f146d048278a1e141c98a886e902f077c12b47b384ae1e4e11c81f28e9306dc12b81eb13951ca61918aea8e4f557c360425584aa1c2a0b7cdf104ad05160b781448e3b0b1c0f446f3a402114a376c80f26924b02340c121247519ce0e787c3037233aa050c0251232028421489de8cbf096c69446578c5a129433445c783ea073c11540a184a6171c43889d50142275c1d28ac91eca2662325cd9d0c2d17b63318dbf0ba9171e01289d70b6e277c21480251231028612989d513ae16dc1ec89d901421324265808713ba169c46494f88143275425389e10946276c31189d9092e16dc1298919033a54343f487df114a278c66a82d30b8e453c0bd818901422c5c08845c787b60fac4ee866f2605160e9808b968b034b648b742058ae208122bfd0ef1aed14a636e8c608a470d8404887488a3f11b462542c383b20b0c2e54501805a4fb20ddc1bb0ece1402286c0e701ca06ec01388791f5512e608280e701ca06840dd850c88d7141c28f810b020a009400c83970a52039407384b908d61436280801b00ea04a441344b9872e14a4072851f0afe379425c918b0a1a148a2bfc51f17f63a8c1cb85290a12042c086815d1d06086c0af86c91d3e1a5c53e8a91299648246f945298a3e14a4297c10b020a00947a6452983b62fec62a4523820a0434012801901063762286c5070a3e0414009804300363be425c850108d6085c0ae8e8317f642d2280c2130422027c2c544b99f3e2fec71b446ba04a2fec725443583d605aa1e5c405143d0ef69d9904103d10ede53c842912790e262bf86848707139c36443798a0e4b821b6c58304210d6646b812b27090cae20484070d910c5e8888f82862701c48ce43078d222f3a17ecb73157e52fc5de42678aa253720d3c727223904de1608079032503460688b04818b27444fd832b188d) (q (ReplayFast.packedGroup 6 0x280c53283cf1e0a36ec3ff916118460ff47834a6586da3c0c785840709e23c32501c36d00823c0a1b6c36d1c2920b62e68c1486db00bc1e48f1123920db475681eb284e3b121b6c3c91e2214ac7878cfb0f6e1ebc39b915106da1b842188ec48dc33c2c1e48f1103de3bbc2e6954086db06fc2b083c91e221b8410c8ed300e2357c4168ec504661f8c1b6817d0a2a141c0f788890bbe186245cc2191a491b861e48f110a56337c3ad87b510410f2670a84091e063c3c29286e107924a2a370c1eb1dce3b12299c3af27650f2675683c90dc23b121e4cead1ac21ebc8a887ad22c614cc7cb839718c63b4c501888d2842150c78280570816100c7868f070a9e540c784840f11720f641e44a039da6100c78389f9884e540a370c6e11c29204e5328a4315ea0cec4f6475982fa280a13fc29304fe0a5475444f9a5d60f4a159c2b30eb2204c14c864308de1a4427c439daab214249bb417d873a10240be48c38a5a27e21cec02526f5076e29288c282fb05f421a81da82fb05f41ce4a898a6a22143ca85de950f121ca084a839ac21eac2928f7c8437086c10e82171db5086e75e821b1d4d288e511902294db226420d4a69893a5432528d19722a246a20fccc59243d01a603481f908de115c88742f585ea1662511ca23043a2942511cf5304363e0a184d465061123f60129010912f14743bc85b10d8d001600281ca8ddf1bac37743b98a2a0ee237bc17d0ded213e60f88fc908f1aec44b47d980ce1f62374c17d0a5d1a060be884e89a7134c340451b814e211a1b4c36915e1007e00f8a2286231ba4188443b8a3610ea52fc36d254129660bb8b5a847f013c11f4a418af6494a3e1c2530032073c3e1871118cd1bc601b808d02aa05f43784a2f833e00948a043678a42371a055c0ab17c10c261b383088ddf1bbc54543b98a360ee215ac6d50569288e0098a829443138481c43118bde0c42469c17d1e9913b60be8b388877144421d43f185e2234a131c5351a31062e2db924509460ecc57e951d031613b41318c1c871f0e3ca8c43bb8a3a0fc41dd4a1f8c8a1a7250ec2d512e91fee58087fb084a355a501c659042127ee178866693ef00fc8a349f588aa38624f9d31303e5225e67288970bce08dc8ac45038e1e140c66549e383ee0cbc59446fd852615820b9c6fd02e5170e2ba85c2810f028404384db152127862e68f5493bf1c143868b98805300a404649dd88522e5a4edc2192019233e10c8ed88f370a9487e47658816231225cc12d07d61034418956f1495063629a85aa830b0ec426b89b080d307e428c406380d23cf40318f1d1c4620b476684b900c63c740348f3d1e76388c3b2879b23921edc3ae81bf0ebe086410e8edd1e2606344e881848ecb01a479e87651e4a15bc0318f1d0f3614ac8bd8f3a8f37018c78e802f1c451d9679d80691e7a018c78e8e230eca20b43cd8ebe905b01242958bfa830b4e140c28f008ecb01a479e80631e3a1d948c582190e463b72034c0631e3a01a471181eb1e763b9c766479b83d63b32034c0631e3a3afc0348f011ac215843d688890502458c02f840b1e6e100c792879b24fe0c0476e854f019e3cb23cdd52122723b742a78f2c80d3388c0c68f3a80c7388c031879b1e75018e01d94231e7601a4416818d1e02018c75f84091e7a086410e8edd1e2627449c2830100be0a043af8b090eaa0f3c8a88dbb1e4120b679d8117031b07c40f787651d7d01a60318a791e7601a479083cf1e62063475f81f1022d063668f87650a4e1d548a8954103de3c02034cf3b031a324475f406380d23cec71184351d7e1d940f78f011e3a092c0318edd270a1584444818585020c0402f406380d2388c21a8ebf1e3a00bc0318f3d0b8a15c410c88c080d3061476e882d1d7e092c034482d80c63cf412981851dba00ec1fe8f250ade01c46af8e230b8a3d5410e8f1302ce47cc1258211270a143c1808f3b183a17543b2912903de1ddc0f4418580c63cf42b88e230b8a06140f58df71d7d06167118c911d7e1d9479d40639c463cec03187651d7e07c40c240638496094479d85d104a600640f581ef1d7e149c0318f210ab24ecc59f882d1e2625dc0d08da2905b094c00c8b3f06ba05648a240639e76388c2e294210ffe4584664841100c51ee64058205a2ba08123cdc5cd08123cf23b2cecd0a961d9479e9433100e1cd421847659d9a1b842048f1c8dc300b4293925089ef0a0402f44b983d63afa031c4031e49008e4078023255a018a1c4c38913dd10ee318843a878f19bc2668c3e875f4604467932a80b7458c8b0804b0822016c1d743c59b9635741e383c485974934165446b8cda26c419e893e88b311648b290a288b311ac84a8459210511ae898845520fd010e0f8804328c64b84283815500e205f401b84b913a9010e00c817d006e13dc0a586e10eca094447b88dd11320ec427b815502fa05743b2801905d61b8408284851bb2010c970850911ee324c627835703d6057c6688c9118ba1e6c9e5846b21f242d434b8dd08f3713dc0ae8765003205f437088f7006e052c46e889904a23174668815f0d9226c23b2c1f10dc213dc0a58c9102fa00dc0f5816b04ae23dc54d46e189ee055400c8037010607c4424436ba5d214a410a417d82fa076e012937882fb05f43e181cf145e0616204816a82fb094c9bd81850dd2) (ReplayFast.packedGroup 6 0x3ef42368ebc8377068432c81ba960319fc6ac47278e1e1c9a303c60710dd1e6607384b2891f03d4259436381de0d8c3f687e90fb61cac3cc848e9423331c5088bce95ff115c38a82530032183c30887950ba915d608181090ded115e129801908ae15d457f860f0b3a2a263518a888cc3178c17f457588ae2bfc38a86550aea197429a82530032183c3ca866095ff177c22b45ed867a20da22bc4090ba2115c38a81ef0bd9115e21a8c1081770a6405d845726e52be61e7928e81bb149414a846d027e0372578c2191a3d2bb610e8c0e95d714d435685a10b961472571c5e901ce226256fd4510b9235e21cec02500850c261e7839c84fb083c184853f0a1e145407a8b5480a7014c0f1827c95bb14d42ef86ad112911a61f4846919092b4e46491ac95a3129c3334acf82560d2c0b24acba6ae095a564cda302d52b1e9f08062957b0bac4714665813e095a314c6290cc913560ca84d495730bb46a3418b83162af2553c1a1235d254e12b82ef07e207ca0c5c02512a6062c2148ace8317062c38a8aa728621752553c18b094e0e1c2cf82f11109062e5648ab9157a2b24568802512a6109456385b7031622945658ad3093a52845534ac9959e009421489529573094455c4abf8b9a0d9a548c1bf043d29165228335067a2c8a522ca9106722912533cb1f24b6301a2adca67127505f6974855b02f92abe11d82568a331b246f786c080d314640348f2900c528fe2df8256859328fc164806315470a3402f42c9851e0b222dfc5bf22f127d68eb806313ea387228cc0690a32018c22a8f2695271d7c01693d6912f3aec0198f9a82fb05f444b4a8982fa2a221c4c17d071107b60be81ec91c305f4470436b82fa0daa32cc17d0cb121460be88508c9705f4325489582fa2252439c17d10e522d60be88b48b0305f42c042c382fa0b0a114c17d045104de0be8136950305f47f0450d82fa1432532c17d16cd02260be8088948f05f46cd407982fa01e2514c17d1a9d289e0be9032942705f475b49ef82fa3b7a13ec17d04f9055e0be8156938f05f4549451782fa145a4cbc17d1c5122fe0be88be922f05f461a463b82fa18ea485c17d1a9524160be8d8891e705f450948eb82fa2e0246ec17d19c5232e0be8d048afb05f42be489f82fa23aa417c17d13dd19860be86608fcf05f447947c382fa30e235bc17d0d6d1e460be8adc8e9b05f446e469b82fa245a33dc17d150117fe0be890a8bd305f444f40b582fa02d22efc17d0bfd001e0be80068b9705f42f442ff82fa0bfa2e4c17d0bbd16e60be85ca8b6305f42e4457582fa16c22b1c17d0ac5155e0be85568a7f05f429f44ef82fa13ba26fc17d09bd12160be848487f305f41fc43e782fa0f9a1d6c17d07590e9e0be83a686eb05f41ba421582fa085205fc17d017d07660be81d8832705f40c9452f82fa265a276c1210d35125683690751ee613ac8394477879e10321e4ca29099e136426d8c04871f01c40e993a313a20842188d20102fa516423b430f85020a6477443038536018a138c17d17f2008474b4243868203541e4421384260bc4656421385e2084a065c0cb246d084e0be86110e1e009400c8ccd094e1294121827103b20854714867f0cf651841ab8257078a084c00a88f085530d5c12b4271999a009400c884b138d090e66684a7004a0064121884b1781090e0be8ccd0ce638a41ab81e111c5036606c835714ca05f412182e90c5e32b4308924b0bce009400c83750f21090e138924b04864f3400b801d27be03d43f3802500322a2c2598f648487090c138c0d906ae2412121d24b04e2186c0be83030a7a141c282824301b20d5c48389770fce492c174862f004a006431e91530e2a232c6d283df105e125c252830f19e2372c154860d092a1f742978cf8860703641748cbd120e1f9c11d86e90dca485ca26831a8487492c13887e705d2009400c82430aa615a42ba85350a39090e174924b04e20c0c06c83570fce009412183de860732acaaf42438e2a454a06cc30315360364121430384860c0c06cc6bb01b10c0e0be85ff0c7d090e925824306060b449ef80d8860705f412181a901ea1f9c92580250606064c2768a8a848703d43f3924b05d218bc0128243120e09c4523835d144e1d3406c855300321af4308884b0f8616ec8d2936f0819090e07a87e724960ba4012835506a6139c0d083110306013c12186a72abd090e0be870f0c5e00641ef82bd04860e3c2dc85c8862305f43878d4b0622510206cc2e901b218fc54dc35d120e0d52154c08705512a2e0bd93bc94cb1f9c501c02522a5241631787e705d200949df915289271b8c24944b382fa0684259480385ca15aa370c01704de1dda27dd2a7168511ee6878f2e84834d5c2c2824087d33c3c1e4ca651e1a280c7568e15005a0f24788852d06da3c0c2e683fd1e0e15bc27d87ff100e200c8b18735232e1644346869100c612dc7848d9108f60fa4005890489f7280c7568e1509f6347c1e48f1104323b4c0388d5f06da3c0c53283fd007600942cb88c5229e1d7c2e6852d00ce36ec27a941d1e0a18f476287e303de54dc926850711120f3c44544fb94060f247888ead14ca3c342e6852d06da3c0c3ab8755232e45446dd9433283a3c1427d8ec50b221b8434883cf2706018a532c36d080e3c0a501cf0f07923c441b68f031c2a)))) (q (q (ReplayFast.packedGroup 6 0xbfc7db84a88d37457c5e0455d8c2e4f2c0314297852e0a54031405d80ba39a21f2c3e50f79017684d89f9213a17342ae805d1fb207ac7bc869b212215bc40f8f55200a0874038823320ea0834180856721165344611469b8e460ff49e78daa8abb157484883fd07b115764fc909d0ade009402e8fd90aba0f641eb85cd03d63de440f8f550076401410e87e30b2e08cc83a84070a2a05749d9909902ce1a6c5aa49f980ba3f640f58f790a4e27842049081005a318c8028cfb0f5a1edc3d7916122c61cdc8a893dd211654dc2079503080642424f0c40907b101764fc89e1213a2a0c02e8409210231bc67d84270f5a1df48b18cfd2a06089499d9004950700bc541405d809201744f0909d0e6e1edc67d8a83881242024fcd091080642442a5909d2866201c3da83fd19f642024f0c1cf03e6152ca1988070f6a33ec64890808ff31fe46f1490b9fd2524480e48bd87d655a244ac03521591f1e019803123810a8614f82a100c513de018821d053e45b227ac8eb0d5a0fe457544ab853613da040ced71d72086479a406d810201c40368a3e88233d942cb872c82cf059c778840909563aac77e8eff0a4217340b38ef10822141c29d806307fa101c77a8efb0ade1a442c8880d22a213d43f18ed1103e384a27acefd1dfe14842e6941d1d8510460b38ef11dfa0ff4203841126dd12ae0b38c911de1059e77e852509ea3bfc70988210f5a458c3be84ab02ce1f1c20188951da227e477a489583d649c476144ab82ce171427a8eff1dfa3aac44a8d610f5a1df43e38ed1042e3bbc2b08d5b081612aa3e3ce132676318c1128cfd1d8513d60b385cd1df9059e1cb84f502ce3bf227ac4f51da2318c7618dd51df913d63e38eab006a22f410c82171dfe3bbc2058efd15061eb43d7856122a213d431e8cdb095712ac16448bd8f8e22568c58eaa8f8f384c77e802f18de07ac76141679dfe059c77885cd03d6375476141679de217342908eab1ac21edc3d8875d232e22e47688e13112a059a208cefb1dfe3bd420684111de60f3c08b44118b9a148420883e50f7a308c70943e58ade1f1c8cb83e5099a164231bc4a31179153e01280190a0a143c31b44ab9df6458c2018ef52752153c25580cf1ded2256755852b10421ebc8a880351dfa07cc2e687e306ce13d428385150d1a18f430a41679d563bc466f85610432059c768427b834a2b3a0b3c889059203e61808b2500e22c8428a889504f6488c485801701f202d40b348779846104489987bc903f15cc10c89e09033066c92a45bb8caa2c8c30786110b7515562aa83031b7915567158c6b1c190ebe99581e5075d0b2e8c083cd0aaa0b2a3e6cc9108690926974824920251abe35286af03b1050608f81f70281182e369822e8b4700944a991e123de19ea2cec8770b3a168c2888a891995128617784a08bb305dc92f443988723a2474384671d2910e670b8e1b089a3862002c2a10a62176430584ad1032207c3e6875d000a10e24f6cb07183604844f64b5d86063ae414e8fbe9593092c56442298dc618b41144b5b824205d25aad09f1ef242745a7c52d05ba1a447b54b43a7c22d245818b7104b6017a59cc02d29ad2ca62db83eb2aca121c6d44b11a4c213a2507c1a1298521f64bb8aab0b790c0e14c8302904f21e42d847f783be04a23cac1050216121400c86e90de2013c3fb4053809e014a0afc15f09be008444a88f2826f04dc67b476997c62dba34dc6190c5e0b9c126459b86fa242a0dec6bb004a06f2247c655022d09de4b289af05b619b20dec23d04ee3d941a685e704f2038c8a993a305ca07ca071c5e7047a09dc7b291bd069a488c35e86b10d4e06f460e8b230f2a16dc29d840d00e6315c2cd80e307a62a1c1ec40e38d36038c24b8865106e2eec92482c3941e248a13bc5e7047a3d9413d423d8bce06f403f876906a21ac435e834f1b0609ec13b8021003a03e416188cb047a2c8c1638c1d2a36209c1fb42c38ed2179c1a7827b002e09dc00e80210d621a9c1a881bd16220b0c247823d847a21f48a54b118bce1da41a7827704f603e400e80210d620d444658b1116460b3c11d914b232a02a2588c769069e179c13d802104ee03e446588950d7a06f4588853b0819225611a820c8ed3179c3b4827b024e4f7c0d084e702c921f62db80a885570cd4155476982564bb443e85070342494c3b48cf690fb01fc99446f78d461ab412481d905fe1aec03386b9004a06843bb85c1047a10247af86f7242603845e04777804a4d3a124c5e10a6a186403fc61100fe1a8c35d80670492167442982fe84931c3c03f86a304921aec03381fb83f60762124c60f0c22079c124438784a600643ca4249804a05ba0d1c01300362752059d55b159501fe03f86a70c22183c05981e7034617fc0ae8116816701fc0a8815927461a9c38780b30bfe0f7c33d81f2816701fc1a8860f0c22009400c80b283cf08941c385ba834701fc35385c90ca619744de821282bf08dca32407f920e01fa059c79504ad01fe9d1807f02be4ba4042caff042501fe60882f100fe376c03386110e1e2bfc12b8aaf03c21de444a811680ff0bc430781a30166242c124887d049201fc04281a30ca6079c3bb852902a6074243ec70f199a47bc974862f02a619ea0f3c0670c221c3c3298895042a1a940f3887c96471ac435381d8961f) (q (ReplayFast.packedGroup 6 0x10c0f9415793b20b3a0a6c025127d0466051825101ca039c0d0802500320d5c08c84a70ac622645e04119814603641ab8247034227ec126814c8147039408c8157014627ec0d0802501ce32f48d781a318ba274400c824d049605bc8be83d682df0f144e7415782de04640ab8025197a553c12b416f8232055c4fd802502de074c00c88851ad505360a683e71c15055e012811902de055c48380d906aa078c62e879503e5078e53187cd04ad055e08c802502ae078c10784a7161a05be03f8cad02de181a107c1e302ae046448381a113f609349ef807f24962b9c0e98129155a2bcc52685bd06aa083c0fb8fc71ff20abc7fe41e382ae046401280a313f601fc4b8842904962cd2051c0e501ce041425384a50fee028c1e281f306f206ea0abc11902ae129c47e81e30232055c25284a70d1a241c07280e7004a006438a84df249608fc282850f065a237a11fc7fb2a9e20244f941e38232055c25388fd0b6e1fea0abc68d0232241c01289fb23de17d40e981570b7a32f437f823f0ce22ba44af81e30852378457785892a9d08fe65e86ff00321a740f1896108522bec442954e83c720ec3d4819f06ed055e07381a109922c741f989d4825347841f34119825204640d091af07ae13e2094c7950251053e58c842512e104a608c814f01ce06840f989f3025213e43e680e501ce009412b8c91013e028c1ea81810e9904a630b94cb26564f8402088e7211e09a48448e7100962fea08cc14f0c2e039c0d0811901ee532c8d7848927c208fc16781f313e6239c0208de6823313e408c81e301ce03940d080f50ab2009400c805710f20f9c130924c8233143427c814f0c2e0394073802503e627cc3e681190252098412b412981ce309c28291488233039407381a1004a046409486650ac6055c34a89b08a1b13e428681050ad6153c0f1812924624a4c1e6863300a232320f1c0e501ce009400c805703c649322b5c50d020a15ac3fb93b28ad7009427c850d079e0414094816b04ed143627c93470a1a15ac64881f28ad70394073924d04c24eca286c3d909f312a45e39347110d08fe6e580f701ca039c012801900ae54dc0f1c8990f31053e0128019029e03d427c81e3047e1e6227cc0e7004a27cc9189293047a181a11fc025003203940738899013e06840a791370a1a532c2a7924d047e095c97687110d3615ac45c84f88ad7039430392a709be37b403d450d81ca039c01280191afa12a40f188790a1a2b8c976856a910f239c02e414f834200945a38105110e07cc3fb82570b4e095c0a7838302c22b4a0a7c00f07ce05340a747f7804a00643fb414f801e095c1f38711029e4c2a443cb47020a068407280e7004a1f340f589f304ae317404f8563110d2d2664883d8968f068408c81c3804a00647af412981ca039c01280191132070c25940a3804a00640518128855300941544b398342009400c8f48935b304c4d6805c966318248fd94209617397c8388ffd20f221dc8374a8b866e0cd405044ab89563d6245cc50916151e5601287948e5b14b445c44938db2124a0c4c189151518c6079811085170a5c14543b98c620ee200ac0150e592c1e1a78b06847b1bdc11e46e1806a2ce2010c0210dc1194629d865080f3060c03c401f803a007a21dc5090875153e172854e8ffb01243fe43bb99420eea428c6eb166112e627184b8836f06dc4284b3f863e31d24f7c51513dd2cbe01788c0828b06540a2407982ee01e2130c26122fd2c86142829d1d512c6e031805f05060b22330c5e10cc12c2e28a85e7166523364668f7e960f3144129823d168d2b3e0d494c283d3091c0f44acba36e2c2a544c07128e91cb601080710e592a0e0b3829f20f50db614c829306d929b614e829b1d7929065a48b9105aa2c0a50eca1d131d27669188633189d2476a3989c6920b51e400c8a6c83f71c3c0fd459d80fe03a20b7c0190b3a05ba126c5050a2218ac126484f8bca294a28cc51906b9213629d85e7070d21269808b9a82831dcc3c781408fc7045c0df88611cde087472f87bf804a1efa317c62f10991c0670390888ce70edc21f893e84531c3c6e582290ce654e235fc7012ae24462097c12f2319186e20c8a6d0186330205fc067243201c40a581550902009c46b8235017d170e1f68d408aa70fa4a4e829905063d8a229c1a9070a019c25f86dd1b2e00942298848897f005458d4461807a045a229d54717810b2e01283b6858f179c0de861a857b0af49ab8abc857b1aec4598aca8373093c12381b90aa6170a0dcc24703de07ac16381b90a6e3ec45e041b99782091c16393b303de376c0dc871305960d3435f86a906fa0af470489050b4214743f184be859707bc45942c783de078c0f285a10b860b1c35488b2858f06e438981d9149e0b1c29b82cb07a62f020dac91d12e2257c9e58626811302244fc865f27ce07c40868b2f0bbe06d2044c9f90ba6174408680250032042432f80e701ca2cbc2ef846106f60534044835514822264172884f160a2eec4ec845288c304344fc865f165e177c0f881b584a207bc178898727c23a0c85a84611f2606d47f549f9804a197c5e0933915791ace1bd8d228cbf009432f469b8ba22cfa202c4050d360f6435f86b90d66168403385a911be169c3de869b804a1afc1ff85a711661a6a3f1c3fb07a51ef60128d0c85ff) (ReplayFast.packedGroup 6 0x1e9c5c28747250205145ad8c0084c303dc8b44195825a28940ca84cf04c106566038025076204b451283d1175626dc0ca83ef0f4e1fbc7f68a69076e55a45ff43ef980e0f445d5918705b62c7a096c4e702590f461e8857514490f461e884db099e3024130c26118010f4607083d117960b3c60383ef02390f461a08b1e823b00944db9375170a0ec40ca842f0a9205b408e8c010d120f441f58bff098e188c534849d23a10fbe3a287eb0e861f7c01289b7032a0ec45e582cf180e5434534849717fe0eccab183d12ad210ac6888c00859f0bbc25380d9059d0f46012854d076109260699144825b240c0d0804311622e1407087771ebe0fbc0f18b1f065204b49098c010cee0bc460387050492068402188b1170a00944db934d242644fc5d582d316ae0f448b843ef804a232c05383b087a3189445143b787da0fbc4818497093a2ffc07b83b3076e0f42130c025136e09841f5842517c9098617b84e11a6a19f49dc8025136e10945e58be5117a4a5c4278123008a068a093c08b014e1704130914f024e10040b2457585d6010c4818ce68ad705043cf4563876615761f58a4a8a9b22f45e5453f8086482a022c9f90cbe0112286c04313ed10861d9828a872b44bc58943898a96076a17fc3f9196508a6346855c83bf1c3c6ff41199be201fc38781191782139c58082572a3617049ab81e103be07bc114411989ce169c08c426585e21294638407d808628f203ac07500fa1082022c1f104a2040c02281a10b4e10241c4813b05e20b94012801904ca0bfc3b28f5f01450bfe2d385a50b3e009400c8355060a3d7c17f83f284cb0bc456382f105ca09442e282d3004a4f8402f8265095e2bd44b18ae1161a2064581426581721f1c1328c191ace0afc14681ef191e34045c14389808a0bc437b8661263501162d385d305e201142e88790808b174417882e50206094416981f103de25dc1ae8025003210242058f650b3e169442b83950e7a1f7425787fb214a0e240224103821200940218102840314fc100875889f31c648ca44df93b642a2269c3fd083112860219218891313346e1447b893e2f3a23ac11f1a29118628385150af235021f9c0432afd0f2e29694f4877308ec9d943b7874a0ee491243959f1a42bc85b85608723019c7eb437988c24c4a131c4a3088903a6061804301d1045629a82630b5503ae8d9924281c32a340128945022a2a540ce849901c22a849c487e90fd61fcc3ef881b0f5203ac050837914c21f84338854d153229bc2718395063e1b3c524437981d602845468025128a067408a8a950932038455093890fd21f7c3f687db127e241c54f862307962a640e9c4e3250103ae5468025128a067408a8a950932038455093890fda1f4c49f839115320fac9548a61255a074c52440e1804a24fc1db811501d60de40508391153213841f58d73252e354c69a80a5026a17941d2812301c2068a1c8ca8d09b2009449f8945084a045454a8499033a04841f98a9f01b2295407783910d9a1f5c3f4922c87e7048408a8a95085a136424c85130c4605a444087ed0fd20eac3ed87730fbe4d5c24184b109a628e40b8876b0c150de6012893f076e045454a8a8d093225140ce81a106f24b1c3bb84e715324d5c053842d075613bc440910d094e2a7a1e5c42d0932135c98f439586ae2a7c0218a8d022a2a5413d81e314c204b40b48a98862b11ec65842cf8e2e06a412385a2822b2a3418a80a109b2045453782cf072a2a7c16d8a48872b036452a82d5149104561ca81150796084c54f43cb822a292426c8025128a067428987eb0e8a474c53083c5869a45521cac61f0c7218b452a8a9f0a26127c3f6882514920b5c30090c6862b009408a86730eed0456550811509ae2a3208aca8d1542045418a80a105960f1454f849f07290f1607b802522d224fa1cac4a305a61d3c3f987a91aee46c4537431581422a8454682cb062a29bc2508a9f093e51245244115804a25140ce811505a60b3c53782ef05c22a7c52a9255151904560d08043004a03dc08a84a3076d0de626b84cb15424b1c54c431589b60b3e98082cf152a126454642cfa6020b3c54f849f15190b3e3168a79004a2bf449f42c986fa095a134c26905910a2e11f83d284d32c6c14d8b20847f14dc1fd841d083208fca2883a510ba006420d87770f0a27dc30d423f87a614dc1e5420f85163b820f1c0432621074e2158474837700ec54488d50639068e01281770302234c90b416f804a0424081c10311a5058600c88268297010c463411980fe2b4a073d0b11fbe1ff473940e5893a2fdc9178a6881470e34509404381ca33a402140898b8a323a021c0430146039c2d3808881cf052c0ae80a3119231b402182eb05ca092c08c83150b7a03941788617183a043407381a1004a00640f688992186020c003839507ae2f1c9f090d282330574021810305ca043407280e7034206ec29f851502563b3c18c40a380862af402180e501ce027c2ba40438146091c0b78043014604642299347230904660b78043034204649a381f302524ecc28293fe8233028c1a5816102de010c9a681190c2e03940d09347235e07cc95e8129276614441ea86f3168505be02180a3269a046430b80e503424b84648850902de05841a58c4f268e46bc37983d9168505be0518c9107b2114a021c0250f2a))) (q (ReplayFast.packedGroup 6 0x302c7f340b59f1e462c2b0804f128501e601284a0809f01c47c78137006e040c83c82810536413c86e848100f21f3c07e80b524321bc411e9253009e18bc6b841379f1e0fa44e98299054a01e483c90dd0bce04dc6fd80b4826f0a6483c82a521ba04dc92988dd262904de6b480710b1204dc1c081d5295e084412b85ff09a1075609b810307d214b411282331fce0ab4203815b21623d94a428e7f03aa1bd441042ad826e01c415690b128ea14ec11e9370855b43542368c650f5a1df40ea948503423d920eace7f055a07522d2c037017d167e2368cbe8aff2e9c212899c8ad7156c4a38a7f13d61f243d387ef1155153e4ca8425173d14ce489899a84fb06a413e4503837a185a26ac2d92a9d134643a8d7088e30b64464445785b2465221ac0711ae2367a20fcc990c3e4ca20aac019121e4a1c8de405382aa014a205c40f28d506de98a81b685f317841fc8b2306fe0d520ebc471189506264d389631352268419c819f093e135c75841018ce2075a010c099004a00844ee898e8133277c473854f01ea040404c825305a6008441b8b99172616dc495849d10ea14fc1f58937140a49bc5ca410191ce0b4c080809904a6277c0108b99131e20dc2db88c910ea2e6c29f8a05126e06245ca926f0c8a13520c4d261165227a2010c02500424d5416d90108043239c07a802513be0b4c04c824b183a4a4c95381cf04b214fc010818929922dfc3cf878f0816260c4a8892305f224f2205d4c90132109420580a114ea296c2bf85b710ea29f2205cb7f0f42206c3cf87730f4e1fbc20589e50a26062a205c0990bba024436985ad045621d40fb8b7913fa136c50f874e831353245bb89a714f62b0c50b8b7f012215aa010c8e701ea0b4c29f8099183a4a4c0e7802513be204c01084af134e4cb45618a1716fe02442db87a1013a21d440d86d317be13445e6402191ce03d4169853f01323074010929305b61fec4f69261250233a40c443c78132465441b4237a70e0f1c16c80450d76168401280670d4622cc12b85030b421aec03386ad09523edc351882f05b2011445992f922962abc12b82370bca1d240f943c787ae0b6448c82d9057b009415e42d9886a02661e38253008a0264205805d0032167c442932d05b220f42d285d30ba21a52205c5a5008a026412980190b3e22142e985d10a6631ec5e342d984a60b641288836878f14cc2e8841f013201144f4409984a2102424b8533080636a420584570b4e094c022858902d6092c0e78865178a17b44ef88370132066c8b887a10eda088421283c7177e2aec93f81f7108902664cf809912a11b3604487208d3b14440f2861c8d37010c50740938122024c55d4695808a153c472468980ae51aa2f6c5ed17891a0e251924c8a6710d402285331b9605ac02285331b962502299c5330d0517b62f688648d0701144e545338b4a14ca21ac409086a092c2e985d10b3e16941298019008a05ac1e98fb10ab22392299c559008a17442e9824b0a65154e37286dd0dd601140f9823b150106e6192924c8367095c0dc81b28927011408b4319863e16f424983188a6300944a943a99566498c5a94289808a07ca13fc55304fe059c14f82891ec109360208109021609341858666849b01040858109034205ec28688151df232f41eb824d079a0ff48a7404185e2010446383a9007e01040a583ac8753010425389e8808300ec298924b0752010494785050cce12942b48025178220240f945318c5a0bc43c2811101e614c425284a7004a2f041fe90ca8a63358c4fd85e71d9d0f2e29883ca8cef3e8c7ad8bb31e8d113e2278d2a811334b415081f91a5a0c0c76486d7008a046c01294eb0dc2270c04481b283f307e41f4467392ee04ac2de458184121602332c0710cc3009458b45938a4245ac2c9411d849e047232fc0430dd118e602b83d68c6700942cb463191ee17da316c03f01d1187eaa7884d1a89186e012885c8c2b35c446e838e8c172a5c3d1882518d1181e475853515bd178e4508f7e8b470a641408eea8aeb1aec2ef454d8e6a19aa262c02526a9099e0ec82670989014e05f805303e50a8e14f82a31c6d133e7b482851f71131e28a85e30bce377a10ac84b042910be73e8fe521ae230c7c643f58c2a39242f1831887df4e145f643ed9c5e087474743d18a2a0fb4341421b84360fa21dbc0732aad0d7e4858166867f1f1c75742cf973e2d945d281691741098670b828d1ca1072e6c28e4c832f232c45f86c8832b469c0e5412d9df218c208ec0ef08520b3c4d040ef823a0bc401289b7025a289407083d1175610945f280ef181213b4600867d023a1c3c4818265032a212c30786110b9207644298bcb23c209341fa8b4d118d065608e8bcb094e27ea077c11d025a289434680ef17960b3c5d5411d832a301c0968a2501c20d1c01289b709b60f4408e8bab0e8a1e844534195981206545e5412d825a15d45d5412d825a302401289b7033a0ec45e58197029630042668a4514ce1afa0cbc02506de4a0c12b40ef9812136c09d802517960ec458f826117fe03bc27483eb222e02945ac8903074a0e8c879850d118d03be19f86ff004a26dc1d880ef16ae492c12c835f0f4e1e7c0cb878f1802361c9408b8486bf00948b889b6832f0cfc3f787471fda05140cb40ef867e0d7c01289b707620674373936701de) (q (ReplayFast.packedGroup 6 0x2c1c19a8728812703440a2836f01320b642e2804f049e024c306810303de2fc41f487690056323c04bc5270a423e42049c25301a205141b7809904ca1e843b6879f0ee6093c02781f50b0a463c9c2856d012e088410f852101262544935899f0162023caae40b1828a094c068836f013209943cf877312a2067c3d0876d043e258c0e089a710be06bc02782210a421e9c3a387a30f0e1e0c2e2822b045e152ca0e86d50ffe201c3fa873f0bf2207424f82e5012a25d44d180ed04be152406d82aa812707d412980d1028a0dbc04c82650f3e1dcc3d38739009e17140cd8093012202c40b7822a8127463ca2681cf011e0c4c04941cf828a03445618707154a0b64027836f0132171464b928910ea07bc6b88ac50bfa3faa04bd18f289a07d412980d1028a0dbc04c82650f3e1dcc16c804f0b8a3dcc0f98e5f0a4e00b40e7809715862a9443a8d711e8a2b1204bc22b045a024404b854522b5099654b83710336269a127c04f01a205141b7809904a624f453d8a3703361c1c3e480910f3e325c3b9826503e6171c127426585b2013c2e2810303de0fa401582651f2203f47a1827b1f0509962938d1f0ffa1d5411891510a8a1592127c2d90b8a3dcc83d8ffd0ae2207c597907107fa41b20d6ca4306de0b644c3881306422c1c52d416f805a323a0a2c0d1028a09445cd8b9904a6263c04c89870da22e420a2c25104a61c441e340d18b8a23d406882f10086339a068c0d104a2261c0a2871514220bc40a48669092e48720a4c2d91839051638a845704a2094c41b40d18e2a115c1288253106e094c08c871508ae0b0c12882530232034438a845705b2333c5dd954f137a1fec16981ac81a30b641258715024619f4270861118da0b1c0688352813b093c077809d004a05145cb814917ba046450a8f6f093209945e84149813a05145cb91870f4e1d1c3f78025134a03bc0b784d71b86125c24c8bd1154e28541708148828b00944d2824f01de0d5c0a282d5063e285426c830917ba370c3f5874502930524584430981de0b5450a84d902de093c15d8bd1013a48345ba8a7901b22c245a593750f1251b204ec24f02de03bc012809d120e010c08c8b7517ba135c16a8b97064e487424b849913d217642f48bd085ab03bc127802502322f7426b890716ea19c44d2819d06ae051418f94031611027604e8b0901de285406a8145049e0d5c18f80ef142a136401289a5033a091c53c8ac1028e02443a1874502821fac5ba9389241a2f7215dc7170cad0516127871702de03bc24b849910c62f4204ec0ef142a136401289a5033a093c0b78b970e1a2f04170921d06ee125c24c87a717a21d1c07b814513d22c2416a932516962f549cb82bb16d2073c56085ad01390b86a598b96849f03bc5ed824f142a0b845cb849f24920382170cb0901de2f6c1278a150a261fac3a284d905c2035416b839316962dd499e8bdd068a051a170c24f142a2f6c0b780ef05c22f7428987eb0e8a22cc1a68b0907262dd2183c63102cd0b865ed80ef049e285424f94491611093e34d816f81de0b4c0b78b97230e067c3d387ef049e28541708bdb115620d45ee84cb17aa4b1c48c42e19612093c50a82d302de2e5c8c387a110361e9c3f78025060e04645ee424f85a605bc5cb91870f4e1fbc077851305e22f6a0b7c37b008a0b4c0778b0902de28541848497049e2e5c01280430b064f2426484cb17ba2f0429488c516d22f52127c24f134a05bc50a8309092e2c2416980ef06ae0b845ed8b4b033a180419c430982de285458482d301de00944d2819d06120d5c1708bdb1696180424f8339a4aa18945ee90c70e2620a439287ef1bea2f52184c16f142a010c0d08b0905a62e5c8c387a70f421fbc40d830717ba139c4eb4307804a26940ce80ef06721b3c455867117b6241c5ba416f961205bc1a080e082df2c2409d80ef01aa05bc1f442ad98a20d3c11e86c884f71734637425797b237120eac043242504de02288b3004103f620380fd1f1613c47c640fd9c5a102420383fd1f223e3409b83cf01fa013a09bc4071f1a04dc1f493831f2611bc2048f910d220cac5e74137880e3e342048f9107fa00ec716804f01fa0c241e78af91f123e4c1958455060d03f62e685211f0e3e1444883e5184502d6012893080c349fc52f8b632531013e012804f21b6102485880fd008a41e47c78061006e1584140829b209e43742ef823d22990186022907906da1582027c0b507fa03f47c7852d00c239fc016804f038e1d5c8cb90bf23421d6c39a875322c63f9c02480250e62220c21383e92a06128480c404f80c203f473f8fe700923e3c296802d004a250c02784a103920fa43ad87351105018605a813701fa00940308943151201c411981d480c302d401d8137004a018403882330b2e075603c840704ae09ec106406181fa3e3c2968e7f005a071c3ab91970eb61cd43a980b52032458c73f83fd217e540c8d0842700c102d607e80b4826f03f416c90db026e02d605a90b0826f04dc73f80fd05b2436c2e28f8f0496075480c821192862fba0eac02506b22a2209bc2d921b639fc12581370ade15c485f8585203104de16c90db01fa3e3c29685c5005a3d544a1804f1ad201c46cf8c2f0392553c2838757080e465c86a85910d221f9486e40fd992203f466890da81fb42c40f58e7f0a56) (ReplayFast.packedGroup 6 0x2eb2368c02510cd1b3e00c89168d7f00646a0469b804a46f234ac02510d51a4601289b08d0b00943bf4669804a259232bc019149d19160128924876300941d84643804a32e231cc019105d18be01288ac8c5b0064418461f804a555a305c02528c517e600c88de8beb00643a545ed804a23522f4c02528d116c601285b08bc7006443d45e180321a122eec0252a9504d600c81348bb3006442945d78032212a2e9c0252a351746012949a8b8f006440045b5804a47ca2d3c0252665168e01289ae8b3b00643c0459780321de22c1c0190ecd0236012808c81530094054457b804a25322a7c02512cd149601289708a3b00944b044fd804a25a2013c019004d1396012894889bf009449a44d1804a24ea250c02513111206012898a88f7009449c4457804a26321f2c02513050f1e00c851c872700944ab4389804a246a1bbc02512650dc6012894a86df00944ae4345804a253a19cc025131d0c4e01289a8861300944ba42fd804a24f2170c02513450b56012899e859f00944a842cd804a26fa163c02513750b0e01289b4856700944c942af804a2612155c0251b610a6e012896c84d700944aa4265804a256a12fc02512fd097601289cc84af00944904253804a24b2127c025123d08b6012892e845700944914221804a27220edc02512b1073e0128928837700944e041af804a26720d6c02512d500660128018832b08640ca870a8357137c7c0419b921a168c2f1418580a20f5a0b7c42901390456475884715d502fe2368d1a80a71634033404d80a638b40f881151ce6013c02680bf00a638b40f58e3d1b7231bc62e8f9680cf024c04e404d809e17347408409017e393c02785cd1d02011472f80531c5a07ac71e82af0a9605bc1f482830a7202e42e280671ce614947cb81db1b721eac31e88eb0f5a1df43bd804d04d613f473a85d71cf22bac9cd416f817e014c716804f0b9a3a0402281eb18ba36e205fc0531c5a0e7402780bf1d0204547398f9701db014c716827b01d904560298c911c5902fe2048e731f2e013c05f84091ce6014c716838901d902fe02780531c5a011472f85390c7a190c9948e8280a702fc08a840900a600940278e810b9a149c6b48a8901a20ff425084072a9e04ec73b83e91cfa15bc5a78e830a764e6c73c87c1051a1f94727405380a6009402780bf022a102474085cd00e22a241fe84a1080e39dc1f488c51cfa15bc5a781911d0605bc592851511ba4baa0b7c2ad0309014e72f81bf004a02fc08a84091d022744203803b151239f41ac805302dd045605f80671ce6066c740804505b215ec72f856105360a041b68e831c9e1f3c29a85e7022a079c99d419b9ce600d405f804f0b9a20b48e48e3d0f6e1ebc3d882330eba45448cb918f0ada06ac34681ef1cbe363c12e863d1ae23a0a05fc04f037e390c05f8e73006a066c7408bf10b9a15c4460419b808a0b6472f856105360a041b68e831c9e00dc9ef88eb004a2aac6c540bf817e102474040bf9c8606fc5fa8571017e013c29385cd0b2a20443ae92b325a200ec73a83e915f2025a05fc04f1c8615c42e681bf17ea3a0c05f8d74830300d4a2140bf854a0a3c1f4862d1c9d025e0818409080e06b420383fd012e42ec27890bc812f013c20383fd0812317407e819b0d1a06bc0c085cd012e207c1c780bf202a1d548a89540835f397c838881f071e3ff20cdc4070336017427890768337101c204819b035b435c27890d08337013c2048c5d012e02fc0c4c5cd0eae29443aa40bf809e101c185853b006e060462e80fd004a0b4c3af8af1050207cc31c80bf1ff2030c9b8859d2651060673d84f11cf905be02783e9053200c4a6a875522a20acc28f8e831ce600ec0278dbb1cea2be42788e7a81db07ac71e40e39e7e3d6c7138dcf1ea5034604980e304a6034416c88c9080e46f438884570f85038e27380d18e22094c16c84570126232443a8ad304a21b1c2da80e301a246f41a981bb28d5034604982d90e222324363824b01da07bc60e8d9905a6094c00c8ad30c620c7c12885f501a2115c58380830116210c0ac8151147a23442ab8497275e5044640814510d6153c16783e1084a208c4b98961293226020a2c7070c162a5c3d1882517ee25e42128b5081db0b64388809311921b1c129801910ea2b4c31880e304a2092ca2687cd183a339c4548353030206ec1668fb081a30b6457f88c92a3102c607a853e8133363420640938f9a092c04980b105b2094c068814506de026418f82650f3e1dcc0768951127a05bc4d48711160e465442294bf133d05be346818881db0514076825301a20dbc04c831f04ca1e7c3b987a3104a05bc0cd81ad178a0d5442481d304ad06b616c814504a61c445838875232a515c43287fb177617d42728c6905fa200c41e419b83420b6406885c511ea094c24b847b0e2221d48ca8bc702a23d7c62685b082df05141b782d90d1a066c07688c904a6034404c831f04ca1e9c3f788ab02de462412b8833177505be12980d1028a0dbc04c831f04ca1e9c3f780ed11561a341aa84f102de2eec0e98bc882df1a3418f93e10d7d03b612980d1028a0dbc04c84af10862f7c1aa932d03a62f5c9f091de8163024c12980d1028a0dbc04c831f04ca1e9c3f782d906ba1c448ca80d104a60b0c99685131775024e0a2836f05b2024c4c38813035a))))) (q (q (q (ReplayFast.packedGroup 6 0xb22145c45109c20b6465a920112f60ffc02284930516485c1d786d28927124c228c4e106f100761ff84e105b225ec00b801d0e160f8629a83af8a720b261bc80c3031e0b641d787bd080606cc02281f312f610741648da2875f030c253818e86f3063c06184a70186063c16c8d790c621ef20c7c0c305b2181c1bc81b305b201144bd818f0e2e18fc2b49539101224ac2bc8f150b55063e1bc83e106fe0b6465a81b30186011422885390b5651443ba83190b8627bc1d7818e88a30de412383e106fa0b644bd804503e6368c16c809d062623f426285fd05960d0c06184970b12010c1898429045611060cc82fa87c30b6404e831311fa13142fe82cb068632d44bd83790812011427c90b51d06013c7738feb048e07ac52e80f5035214fc36a888886f30b6447e80c3092e0de469d82d91422487414a431388520c4a1bcc0450487010c59c41b385b2246406184a703660b641bc82430b121a440a683b10b4619141a184dd0d42035441c8747028d0de612181b305b232d420480c3008a32ac0a580430342128c34886f5076208a43de8379124e1b5c271844086f309dc141837f06960de402f424385b219a20d9c2d90cd20b640a681b30d761bdc3228341009e0f8462e824307610f860d986a301860b642a9877c83670f8466884f9018612ac35482d91232133c2d085a9008a172c2a981b303e618e4119845089f301141078de52259133e16c86ad0d6a13e21f0c2d91232030c1f084cf0d5a13e638787bc899f0f842d085a905b2246406180450956133c2fc87bc899f179c351877e87c3011420285a90b4250e435a86a907c212ae16c938712310f8616c84090b960f1ca1583a70aa6379436f83b086f3091c1384237a28a21b209bc535046e0a2a094c4ab00b9030e4f080c305b223f2061c3e106f204dc02280c305b244b447181f305920dfc09444ab8956133a094c04505b247848c1867b1a4204a21bcc9e1008a0f844e88247008a04dc0618379225a09a4230d1e110a90de633384af23c2045c0218b3f1152236a09bc5750bbe04dc02288b2826f10241ec804506f2177c35d8535008a16843b3813705b2177c35d86f70186118406288e32a421a8c35680450b421aec37b853508061a6c58586cf1a261d32230c5a1008a48dc4e894528187030c1f0c04506f1030e1f080c304f2521413a846105b232d4261c045098511861f080c3008a09e408b84f9006e0f84061827905b20a242f582750f021d24230889f0fb113e616c8cb48987101434f40c38186124a230c04505b2274447143e1808a0b640f9918314050f5616c804502f6029c90188e2877b0b6448c433f88520b3a145c2d90c0d0636145846103190c6616c85ab28a22cda151ca4119fd0a564ee833884c70b6430786a30efe0af2030c58500c1097e2de835507d106ee08b824d07a905be0b7879482d74c840dd82d90b6e307446484f904be045c3c29217233655841e7816b15920684588824b0f9a0ef465b835d254e25dc13183e909860f2485790c5052a4fe212fc3e105a60b6427c85b70baa0cfc0dd95510b8a0b9412587cd03de321c12f85bf028a32dc2a086250276162c2e886730632078c40784c9054604bc3668b15148a0d0c5d742a3828a018c32686e129d60a8c58a46e1991e01245fd90fc8c9b3fc45398ff28b1717140dd82d909f2321c65b862507a6041c1aa858b082a4b122e8c1450ba118960a2835d12ee1746027804d07d2323c7ef8f432a923faa2dfc1bb0b6e0ff443843e183764a541ec83fd2ab90cfe24b81bb252a55741fe94c684bf0ed465241bb80862a120d7c1af1056097c19f825d0dc206ea12dc1a905d646ba0ddc7050c4a19342e88524835f097c19f831f0f5206ec6b281ae83771e2c12f833f04ba14942df8313094606ec16385d125360f8412d8829016a1fbc28945bf8b7e1b8624f82c68b7f0dec02e425b8696149412d8456867f097416b8524852b0cfc2df8f7b052a3e322dfc29f053241da19fcf171d720db40b3417d8a5205f20a2c8950dc20cfa08ac8cb0b7e23641e6401980320452012c02502890ab601282ac8b4b00942d2414f804a053a2bfc0250afd15ae012856a8a67009429947c7804a28fa0d9c02503651f0601289468633006418c4155804a05523d9c02513d51ec600c8b32842b006410a43d180320f421dbc025076d118600c84608f3300948724421804a108208cc02502310b2601282c885170094145423f804a08fa0b0c02502c109de012827688d700942354795804a28720fdc01903f51e46012891c897f006425f45c38032170a3c7c0251511156e012855a836b00940da4411804a104227ac01909e916ee00c85ba8f13006444d423d804a08f23c0c025155d05f600c817c8eff0064575477d80322b723bdc02512f91de601290e6896700642594271804a09c23b5c0191ee90c5600c8314805300940144767803223823b2c02528e912e600c84b886d700641b5475f804a1eca3abc01911151d3600c88b48e9700646654749804a205a39fc02528751ce600c8cc08e6300948ba4729804a21a2392c02514d519b6012866c8e4300648934719804a331238ac025219919d601286748e2300644cc470b803243ca37fc0191131124600c84908deb009484246f3804a271a378c0191f6d1b9e0128f648dab009446946d38032) (q (ReplayFast.packedGroup 6 0x36b414680e11c9a213426a9328832b075c715803101a6060473084091cde14b472082131ce215546aa8194800b075c0e58e71030239842048e6f042a39941098e6b009a38ac27b821d02ce00142868e668397060473084091cde085473282131cd6013401d81cb02ce13dc0e68e2a839706047308409042608547378e6d0b9a14847328e6b009a1a5c185839d1c5608741188e4105ea072c2cc42319ad21694070801f01a21eca10ac18107fa3982109c181080e39820ebc181192239820c0c181003239ba0c0c1d7073a38ac109804d043a32fc0eb839d1c56084c026821d072e0602109c1d7073a35fc2c487bf1c82218410941d7872e08540f581670b12398471582a9043a2184026821504664e141808e4d051a075c28f8e71046239aa154ce2b1cc2059c154859f1cd50aa67158e6104622f0c7384231842a398418a8e61055208c473342a9995e162410a8e610a56059c21e87b70eba07ac7158aed009a1af415481808463116c226823102cd0c560f58e6d0b9a03bc06885891c5632fc154c38f10c1060673082a9030239aa154c46d08be095e0b3865f00b906067368e610302059c95c829f01aa01340b180a083031774200807120060602118c68100b9085671d8e6d1cc207cc1ce8d7b04f5084e2b894431cd907ee18c88c683cb00f45684113808606840e1811283bf2bd428e842508522bdc0b58afa82fb095c2128429140a281c0b58a0a82df16b4118409d807a1c9caaf856903f5006e00d84de80ff174c334407585e200f400c81de807b00f4176807f022e2bfc0b7403d807a006404e870f00ea1b1c17891ee80eb00f403f8aff022e16ec471403d95fe183c3088653007a2c8c0f388e2807b197400c803d013a184438786c70552027400c870f0d8e19fc308836b0a522bfc03a865d00fe00f4307817d03ca16e413f866880eb006401e809d0c1e184438785d7042619744cb85c90cfe0854154817d00ea08cc96d42a9981a07ca10ac213007a2bfc32e8653042a1d7c3e342138c0a01fe57f807f0dc6084a03fc03d00fe0bc40f9809d00323be430786110e1e1b1c0de924b1c12079c12389d10b921182042c24d16b100f63089149007a0214329848e82df194c109409d8c1e184418a809d080e2d6204ec2a90d4a1ae435e870f06420f7c2ff835711fa02740b7912a8643183c30885c712310aa635e860f0c220c840f3838705510c8635e83570c221a9438781d90bb218ac2e485ff07be1af4307807f018a032c105832123c2481a190c27914ba005c4784319849a0f6218ac38711490bbe1778a08823b094408e42ef86420cdc4ff40e58e0a0392142c17b0f2108fe16c823e80ab0a1402a41018666040210ac61104290b260de8cd8832f00640cb42bd85b2351215dc4c30979096e251825a855b0bbc15d42a380320e0a148c01929a507f600c81fc85170b642ea428980320ab2142c2d911d50a0e00c83510e26468a131c43304d108fe2f083ba82830cbc0a0400588aa0012025c04b1b9906ce021876a831f1ca40b5862e831b101c9c186c88273070c45f4137919e3aea028c6750c85006600c80510b5206cc0c683bf0b2e030c24382d90272238c2e084f5083a0fec09b81fb008a2274202818f11ce11620c7c01902720b6447181b3008a06341e080c30bea04dc44e9283092e0a8a09cc01900a204e435d91548273006402881b30b4204dc2d4818d077e165c1e087130e9a030c2438045080a104c69a84171bb60f1c24586f109861b142f9837d11e6064c0378138831b006402885a9008a10140d982d926ae0af44718713031a0e441ea956c831b011400c805105b206cc9ab88e3057a130c1a487131bb633742d085a90de2030c354889f06fa171c6c98275087604e433d84a50032014416c88e3026e16a4022828925c22b3a09bc1b301860b641d98137084101460d982d9031e0ecc0c64019808a00640d9837900a21e1418c405581860b642e488f880a300641f0401b8852038200cc1b305b2006499c88e28033030c02280191bb61ba200cc1b300321aec2d48045080a006c3c2805106fa1a7c16884ef14261ce4201914e80a306cc00c80510b5201140618785062a558420286bb1672485c25380550d521ad42d082d911c60d4c2e088ef0cae0e9c36f88ff01de08cc00e85e880ab0b641e7823e80a3011421b8018803b00740318167050a3b8c760934b1c21007600e805f05061c047ee934b1ce10076148829d0e0239349a58fcc803306cc00e8019018500762d485a1008a098c3a54019895206cc1ea85a90b420b6402287bd099e0c5409b801907f2179c8f287b1077222cc2e9401b803a0a2c00d805105b225ec65a804503664a0c471929719a20e1416481770bc5014633e80c30366133c1f58d730d8a34d40989410803700741de83ff00364a041ad82d912f632d404581512626178c164401b85b225ec1e680130036015402888cb01190ffe00e828b077a0f4c16c8cb507f614dc3ba9362877b01140d992c7034635ca145c04507fe0ef41458452877b01141de84378d7616842d4874b0952030a1dec01d05b232d41de85770af24d8a1dec2d9003a01142d5853903e6372c2ae83bc87ff063c16c88e307fe0fac0d943ff9442146c0d9428b86ae12a200ec28b002e4c4c00e43af80c63b8c21b8ec6803b1384145801d1976) (ReplayFast.packedGroup 6 0x5ac068824b00760144a26918f270a135414585070a2a26e42038613016e1efc1808d67029e063c2578b1d0bf63a7a05bd18f137201341ac80cf01d227d4522869480a3034423880b700060ff405c847102c64a1c0688b6102b200ec049816b0496348c1d1937116f627d40c7855505a6070c0b088cb030a023c24b80350d2a1dec3838c9700a102e6068835d12ee0132001c003012600d6a1884d48007004416c85c5017e000c71a8035017231bc71f40b981260f640b5803e800702fc04983d307b20b6465b816b01a200442e280b90006032413d888d1c4a150c34440c980f22252001c2d9196e024c0b580d1049600442e28e270ae203240268bf50f66156c2ca88c1064e202c001820481930d741e9815102ba05640a280070b62223446c89908173125c00885c5231600d405c85611ac208741b380ed0f5e0d748a88d8f0bfa032430b8e4a81930b641258585258902fe04983d9092e0b6465b816b01a200442e28e8f1c5e02e472282d9049616147428e2f0022024c747807107a60f6406884770bba05140e583ed009a4b141ae40b9843215c43d987c10ab6067c6ba872d10fe203431093ea816f21f4026406b81d2045a008c251002201ac068835c80d7013c128801101a225da008c01104850126149800480230b642e280bf01c603441fe803b049611c40f8815504a200447d3910722163a4c02480431e4601ac02781871c0240a2035c21d0d2e0a7c0e240499f4e1e3c814835d0421004605f825103de038c0f8824b017238cc08181f11f760b647e0847107fa00ec0aa80d11d7600ac008804f0d2e01240c185ed0256557494889430f6501260f88ebb1f76013c09f82d91f821a5c015847107fa00ec0aa80d1009205ecaae87b31286463ca2688d70a0e13542bf87e5066a2d147e180cf08fa3eba024c0d102ca0f22008c1f11e8e01240d882d91f820e2c01d80d10b6a061c7ad835d00d6020c0ac8677000e009c05b80110f96540ca9f840f095a16c40648fae817309440f8847102920b6412580d101c617140c0856f032a3a6c7aa821d034e013c03c918f270a51340848f3305e6046c831911f0172042a0cac1810ade094406885c5032a013c10e84f71eaa35d470f8043141906560c0856f017e094423883fd01c600ec0aa82d9049603442e28103030e34e435982f3039a065429d841e839b0864396806b0f71065676c8b4f206d061e08181f108e20524068918f289a042408d8194830302fc128847107fa038c01d815503e2052416c824b01a24474750802d030201e4a2684d5030e042421a819598322c720c3d18f0a0e3ce43c7911d009e0d643f283cb22460f7406791128303094423880d1030221f4027418185b240d405f81ef1fea038c12883fd01a20d740498bb3220a11dc08940e3880e02fe16c80d10f9a061c05f8fc101c60944049856107b21a0464c8f671761038e3e682d9017e3f040c380d1049611c4206825100e6161481a8093231605ac1e982170302013c69c835d02b205441b4808b000e009a05fc0e3030e462c08180e3030e1f342e28ebb112e02fc7dd84011f4e15bc5978e32817f1f342e2846d017e38142b68f771eb5038e0c382d90f9a32dc06885c5032a07bc128824b1c6600bc0e681031d7634e47b3835d1f7604ec45b8fb503ae463c0718571074232647e141d78b8a15b42d9868702360e847e141cd830e1f340ca8e33005e092c06885c5009e250c8c7856d1b821a4c30a8fc2832b087410c804f0206073476c824b0329073610e804f0432061c16c87cd196e0344125819504a224547b3835d034e04ec28f88b7054a40b464c9036832b0ac40388103030e1f34068918f28de0834180811b1832312c61d82511ecd061e3e680d105b243ec7cd8187043a08640279021049635a403c82b1270a3a348c78f1905e60c0482b80b90216046c87e41878f9a3e6c16c8cb7030e20443ae92d102063c620c3c2d921f61f3465b85c51a4a46848108de921c5046e2ff8d70821718d4147826c82134ec41ba93a0810b1f340f9403f89464d82007c195007e14ec04280431232042c1eb811b021250dc379800f075a1d5c8db411b9232042c1eb819518ba07cc926811b030d042e086810b032a00fc62e8043075a1e4c379419598ba246456683d907a61a0c0f94085810a24620c3c24d0a764c54248411b8a1a0f62055c1df030e4c02011c73d00460a8422782ee804702ac222802281571cf444482e5101e013c8f5814908d203bc06185cd1a79008e39e88890156073405584691112065417390b700ea006401183e90e7a101c08d81d7062d008e39e84e900460fac1d841d78276241c5c180b704e9073603a84c9039a484446282e70342028a0e6c4c907920ba43764195857a02ae234885905562f1c055842902d603ba07dc04d009e41dc86c83e901f643120c0c0770f31026e0708a75084e0bf2018c2a502cd00160c08e61000a00ec0184005800a1efc0ca4031800a06540eb8e2b030239842048e6f1cda084c0b3803101361a346aa8e7105620ff46b48e6503961f8c2e48616839714849ec409b830239842048e6f013615bc1fe8e648137075c71581811cc210247378e6d0b9a14842c888110eba4b4416e809b0fc639c457c8e62832b001418381811cc210240eb88611c5639bc72085710062065429d8e6d0b9a))) (q (ReplayFast.packedGroup 6 0x2cc1da8597031a076e0c285c101660ed421f803d047a100462891f7043e2b2c0ea86b105f218ea0c6c185014e065c039808b0b05061e1518351030a0c7c24b80a701f6128c012c1c3030e009410a40fb80e600d2051c0590103103403980810a2214541fb95790d3651aa040c03d0c310166040805907fa065404ec41d0309020602c803b0102020c0d2809d06f60574285936e813b02041fe8059080e065401d928f043a02748a7818303c502760d281950dba154420b87d1244e07c402182df01461cf4106408187fa01642038195083a020401d928f0dce1a6c3b2878f0dd217b448286ff0e22432c37586dd0dca121c2458267090a1f741c0837d0636286407d408180764a3c2038409031a25bc1a895470ec9016604e8c91079e087402c81db029a22cc04041db80b20f3c04e821d192206144e883cf08120534040860d00ea09da02cc3cf013a087413d822700b20e8c24b814d038608540ed84a3094e00940c3405983de040c203803b0dba1044462921100b212ca113c24704f5076e2038409039a0d0c0ed832b0a520bfa10ec3fd080e134c66e935708361b743b28185118a040c3e8409d99220f3c1d183fd007602742698cdd26ae1afc052829b049a089c8fa409d99220e8c203814d03860aac15c837b0e260d440f9809d0c6207340e281870c02035425182d100c6192c11d821c857300ec0e1831f092e085425184a7030e009401a8083248e0712012c2d305ca009430081cc855732441e783fd01020dec15c408187460ff401d82bd0386101c20482cb00e2020c37482ab038a020406a81cc859700ec01a42bda22e33749ab86bf014a089c89e42b985a6125c0c2841d0946129c17281c303b60854145818727960092029c05305690ade1128184856b0c4c03342b181c210a41bb42ab838a13740ed400f88520bf2001c003001d026e001809a8037000c00d407f800601fa14ac003052906ee00181ba83f7000c0fd404180060102133c00304cd0aa60018310854f000c26240ef800603ba14dc0030c35038600180e084ef000c13b428b800611aa036c00300d909ee0018abc84eb000c3bb40b3800602ca138c0030f0109b6001853084b3000c1654253800609c2128c0031405093600184fe8497000c3af423f80061d22118c0030e7d088600194a2843f000c398421d8006299210bc00316750856001866c8427000c38c421180061c52106c00311f908160018b7c8403000c60b41db80061a420ebc0030d0907360018668838b000c32241c380060ec20a6c003029906e600185d28363000ca2d4195800624620c7c0030b4d061e00185a2830b000c471418180061c6a0bfc00313e105ee00184a082d7000c5774165800628020b0c003171505560018b88829f000c554414980062b5209fc003170d046e001829a8217000c129410980062c9a076c003176d038e0018ad881af000c11040d18006076a067c003167903260018ab6817f000c59a40b98006279a05bc003156102ae0018a2a8153000c5194093800628c2042c003171901f60018ada80ef000c5964065800628b202dc0030499014609d86e7150d00fe1818a6d1f8900d60d9808c804712ec2ab401180ee02a2001c2510126000c1ec802300fa1e3c16c824b02921f34068800301260f5c011807d06ba559c92283d902d611c41fe803b0dce0e8c203801112ee05542f285f1079206e4644842e804700d43e6809302d6000c1eb924d010a0bc416983d901a211c41fe803b0206479c089869b06ba0f34203831b0a222fcc529815500460f240554035812605ac00183d707b2092c5dc87790f1e01c401d8788802308fc2234003806a024c0b58085007e00d401d805f08e20ff401d840702aa1f3404983cf00060144068801105b21e3c1e491031f42440440f902680a300d43e68093002217141d5800307a6016c293802d00a1016e01d805b00bf020c0d9405b87fa1f3400887650f1e1ba4032805f00b621dc39786091d4d017e00882d90b8a3acc7d4852116610146a10854d100d00d604984a70f9a000c1698497012605ac06882d9049600442e28c870946014417280351656096402f80b7066a35943d1879f0f061dcc05c80bf191e00ac01682a6817f1e8c3c3929b056e52ec15c816d15ae0ad416640b9984a0ea405c93c90ef502e62fe8024816f067c2b54051892e1f34049816b01a211c416c824b002217142538c870946000c01a8b2b00a20b4c086810f05ca041c02f84b502fe1cf469187e703ea080432c87590f321be42b68c2906e650843d088070eda4acc39a866b005a087a02fc14f031e12bc2fd8ae5033e2072028c2d90f9a00445958093000605ac068824b0b8a02149b081b900a20d744bb80fd225a2a4c0a7818f217212ba028c13b008606841348da3029e063c25785430bf608a42b2805f0056529461e4035812605ac34a803507b20b6465b80d10afe000c12580110b8a077c3018c870946197c9b0814500c6022464784451a0e340201ac093006a000c068809302d615fc34a85330bf60e942ad847105b2092c1fe840702aa27140288db5231e35c47df9121043a4362028c0d1012605ac34a847107fa0e942038155138a14cc2bf85fb16c2034400882d90b8a077c30b822916ba2cac6f58fbf2212448406b8c8f21464e8440f81ef1f95000e05c80030126) (q (ReplayFast.packedGroup 6 0x2b400680470ee2036c09e817480030ff465b809901820ff42ed8071028a0e7c3db87370e821c8c71989430c12037c5fd8fa31eda0034000801101b6028c09d808d037a03de020835a81330ff40f78071028a1004391816718420f0c236839b0f5e45447018099193a3d3c7bf88cd0ae250cc6c78399176a15142a386fb0d1e13c43fc40998e4607bc03883fd028a059c20083c3184211b41cd87af22a2001465b8e0300f21fc400887b70eba183404c81c90182066c052c5e7011a01042cd408d837a09441ae808982b233da008c0570472105400840798f5a1edc8b0873727b9017e01c805e80e3010c47b912480df34b415081f8808301e438b807100de006c1a6834b055a03640d4824700820234374811d03460294044860b04c502969d181f3065a0f9a044c69b0dce022413c9201160a13a436f40898036142458985f1072a4774044408d8dce12fc8f785ed0c66023418e8a35290a18a203cc06f00f20d2c37385f680f306a4038811101ee1e14168807900de006c1a5869b0dce0d34052803903d6452428483b71866310408b8059022203dc373844909d2042636f801c814b006c13481f3060a091c1bf8e08813332fcaa481aa812b53ac04c89c280f301bc1a6861680e30dec037c2eb00de04ac9c586d9063601c403c8039036501e6037812b27161b6418d807900de091c095938b0db20c6c8c78ab9012a35c4065406f85d60294330866500de0422052c2eb014a182c01c85ed0213042418d40a586ae0bac06580a502131b64ab940cb9112006a05fc429015102963738095014a091c04a80bf03460c6a05fcd71231d029616f94851ae2091c6ef40958e260d3433f8019239e1b0c04a823d18a102561a682bb0d36091c04a920302ee533c8fc944d0c16463c35781f30a1e1c7204ac34d098e0b7c0659315231d023e1bd81f117e101fe2708019252e048a00dc0a5003501de3f687db25560eac20d8419011e1b941b1401b81c2006c0c281df014a08340e6928326ae10fc03b83ab021211fc077401b824212bc12380a50236067400d9155035202fc03f88ab01dd01fe13d82430fd61d143f4811b029e02440bf834709b6050403f814702d6092404a412180360d5a04ec0032661006e05281cd013a04ec08d819900360dfc18f8247029e0d94048820d024a01dc03f812113c61d0c3a2872b02d61f7c3f5834d017e52c40b78488824b04ec08d831f00320fac07784d902460d6c05f92ad085655a4084844509322c142c78dc3048205b43f683ab296d048e1f58d730246138469a81310ac6504204ec0a50236006c1bd817f1bb602fc18f834b02d619c404e81cd06fe091c0a7814b00ee1334092929d0a461e5c3f7879d091247c4106816f892e10ac23c957b0211052e08d88330dc603bc26b8893095e47bc24b91bf0cc502760ce80a50235006e18f801b013901fe03f817e813b077c5bf87a70e8e061405281cd04224a0c03fc54900ed006e00d81ef063e077c5bf87a70fde1c340cf809d09e6073403f81d3069e2c7204ec01b03de0614052820d039a01fc21f834f1536085a00dc31f03be2dfc3d387ef029612bc04e83550036125c5a3401b8e1a067c279801b039a02fc0e984cd00ed027604e814b9536052c08c41359b3207cc36d86eb036e21ba052c20d003612bc25381fa803710a4106863d0a9e127c05281ad0996006c1cb83a3026a149433793cb02de13f4311842d098211cc34c87d50b9a20a47d9416f839a08341d983d10de2519a09ac63d013a07342a782110a261fa43ef813507b6107424f81850f760c7c8aa409d839a083400c818d0006027200dc20d085205bc0b8801b0006149200dc01b02de10a42a7863d008608a200dc17102de10a42a780a5035a132c10680190c7a100400d80030c2e14942c6890882e305bc214854f014a06b426581cd003218f420e840d06e2139c2d7801b0c2e14942c6866f27963a8c87f85cf0abe4a2a0b7c4290a9e02940d684cb093e073410682110a2606643f687e90fb61dcc3ef813507b610741b885af2ad213f4311842d1102120c1d58171083205bc5d9822e826b048426581cd041a36bc25884fd08560ecc6e440a58852153c24f81cd041a0064381863d07d6029420684e309c2084429281b50a261fb43f58825103655a427e9577063e061a052c20d039a0fac0529117093e006431e8397074a0e8c09a84b90c5a1c2c17b8211099210ac292851327961fb43e98472831b0d440fe84e7054619e400192eb0819061e31187332796126c2e6864881333b24773809882f348c494981bd2451054652382470441045636087610dbd03062e680ee81473aec14e8fc28133270c2e6845c81031e6c78c4033a7660932011c0030c2d007e358864a8007000c1418351034a006420082910a520ff40458043013226cc3904003803e1004001401f81660a8c273801907fa022c00f807301821c3c0ac8151030a0f641e98007030e0452001c3fd003e0064001853d0101000e00f814d0166007c001808b047a00f403983fd030a006434681cd04ee00cc1ec83d30146141428388ed07ee008c679403382ce30840cd8d0300662afa059c4e7051247da00fc1850b82007c0598179047a10040ed8c510d4e47dc10f81d482f30ff40c280a70032065c2a0817903d600e40dc8d5d11763142059c1850b82) (ReplayFast.packedGroup 6 0x129c004800103e64c5400d8c870cfe000c25182e50dde043c08693230aae33dc09992371abe1abc02c806d066a0d040be406d87d231cc0068c4308da075a004c04105d60022032c02b11d1002604181a905d60024251807700ca0bac03680710032324400d81a900020b443c28d3100fe0074277809480db06a4036800980120b440234009800204140ab92bd001101b60d4805300da091c047406d80ee324403681a90e2600041688785022234c40798085048a1b943e140858352044407882d1192222cc00d87130946000415491dd0a0a14240d881090c6e1ada032c0770e26128c029801900ca06a425380ef010a45541bd8247025a094c0048c91011e045435587c2811f0a14513400980e20022042d1550e260064000837b0d7a1a9c0bc815080cb019401a8077092e129c8aa80ef00360c7c26c80d5011e0214071923f0191023e06b923f02f502160cc8091028e1d0c3a281410fd654340b0406580ee128c02981650156129c077809302d201fc03240778946014c24b84a7040201dc04780a901de02141978474811f128c2538077011e10a412e8457058e0cbc08f8fa50035023e029808c80ef014c24b8077011e075c21484d7049e08b40e783610ce20cc42fd86230919023e2c68347033210a413982fb055e17ec240407781de135c047874f0fd6206c03b80d7020205ea03bc74f0fd61d140cc83470a92051c933820502aa034c09f83eb05a201dc067408f82ca024c08586710662224a046c0bf0169020e0008f5680db091c54e4053848e020c045805303e206ca029c041270a016400c800100160dec0478a230ed232dc605400384ea008400c800309ce01642064035800252b2006c00d01de125c384926f030a10a41619283038500360068185092e0004924810d003603541f480511aba0852006ca2f001a061401084972492136402984a701da00d4a864053892e4924384922d006b1fac3b6803504290036077800d038600d60c280011aba07d454889d0801b1dbc3d2927908520aca003c0390002001c20886e50dba1a6c0108053011a107402c87c2800f023420e824700a601640f880390042003403c815b02a6001ca35806d00690036046805300b20032051c297009e01341f4802b053a02664748fea811b07c401c80fa80f301641e9405383e20e7408b4021848e01cc19c80670002108c16a8d5d014e008419d833d064608ac15a83e5016608240c840218002019c0298339002218f4010918708460b546ae81f503fd014e0ca829500a600046ae841d250602cc03982e109da08aa039c42900cd017e107801a80af00047054051830a08d447d855680230a9c17882a70022046400b800a80970a641f4404780121e145094011854e011c0f8801103e200f42b4861f2a8e0652023c2a70002304201fc185044a152c3a8401783e200460ca82b500a6019c0088185014e170414a842916d20cf40cf83e305c1004600b8a11002200fa00bc247056a019c19f81730082005a01fcab900862b3a00bc42907c9004602f80f6801707cc000c00b007e010400b801100320004962800d0d7a0d6a01fc019002e002c000803f258a0d4a01fc00b002e000496281850466002c0088239011a2c1400b8001276a1032017c071022d002e0f78011001601c40f5802700824f3466b86e70ec635ba013c27f0035002e0f58011002e0614119801917e2183465b8a2303c21e4c128823f00024a2c5fd882100161eb43db91630eba009c017803f08163d4201fcab505020db43e788ae805f0004128818503d61e4c1198017003218345f88cb714464a2c5fd800b10421eb48b18027005e078411f86fd007e1a340238fa91eba102ca81404792861b2c1b38427192900fe0f581850466005c00c8bf1196e288c5fd860d0dfa000412887932516002c41087ad22c6009c8ae822503c208fc01f86cb0816325201fcfa91eba15cc10382f30b79009e473806700ea014c21380271682223c09c81e2804f43049e1901a802f07bc0388059022d00460f781eb002201c4065401183de07ac008823f0496005c0ae88cb0012031c0458083004d005e00b80370bda00440c2823301d222a200bc011030a08cc0f0827103de07ac000811700b200641a98009060a005c2f5835d0d6e103200bc5870a820f1a008c1ef00e21e140f581ef00e200241be837f0082091c0088193058a074428b401183de01c490b400d80321032004c269003500060f5840307fa01c4391800100123b54757400987fa000404c8cb703de100400690fb1d1e43dc7ce878d1b9a012c05d829908c611bc00490e121d643c402890fe801b0ff439195070e460ff420080ff00e21734006873b05320864722878d1b9a062426e8008801b0ff4200807300ce0f641e980570ab200d4251946b002e03bc1f58442800302641fe8cb703de100403980710e460004006846d08ce069c21e87b70f5e1d748a8873b14363eb458789011b763e8454380170069003600083fd196e01c40a287230f561ebc0069151026e17346c783670c7a08a2000c3fd196e01c40a28723073e000400680c1026d0036391807104361ebc8a887b70eba02641fe8cb703de051479c8e211d7a01e40e48f1f007e066c00880a480030ff465b8071028a0e7c3db8741013210042ed80011f8238d47de8cc301ba4a2c5fd8223015e)))) (q (q (ReplayFast.packedGroup 6 0x1061ae8185006700cc1a9403f8016396201dc00300a100c6005804d053e0a1c70840239d960a347e9400d8036002c0df800d06f6040c39e400d83de003408180450796006c005808b037e05146b38063057e0a3c9288ec0801b006c0f78059008a0f2c005808b037e040c6b38c1900c620141478641007e3b02005c00d0016102400d81bf048e01c402093850062012c01d860d004500ee175800c80630034038800b00b20dec08b40238812012c0028167150600b414f804f07fa072c838400d801a002c0118030801b002c018853b0bce06f46768081001a196c32a8185188a079c0ec4031801600ec0df8031008603a406540438062002c01d81ef01d2006c150804d009e0fa401682a5011e3faa018c00b00b200ec03582e50016101c07c821f0206016440780690385008e29d8074801700c4112800b004607bc03b80430042000c03785e7290a37e41f986e680df006c0e08103054201341f4804f054a0262021c077101e006c0df8023008a32dc0f782d30062091c005804300de1f3c52c8145038e1d6c3da82f10c2e08f416480a1046a03542ab83e908722a2c538864f19f6020a037c1bf020601ba021c0770036008c0f7800b00861f3c65f80e7053e020a021c0770036008c02281ef0062091c0058087257a187402185150bde4c8c0f6830d048a01ec65f897701cd01de17280238062091c00581bf03e600040ee801b0046203c32f87cf19a6199c03b84eb10da32fc2329096810f32fc0434075a65201d49b8403184f600c2041cec71e321ff470b4031837e07cc000803080ef2db44d590b48063038400f800e8047006c0258167053e06fc6d340138b9a164a005c00b0206002c32f83d90046140c00581bf03e61a7432f80e9002600c48c181e88063002c32f81bf03e600040118031101e239c6418a76806306fc12881f28047002c32f81bf03e6199c3e782e304a1002e041803106f6008c00580768107045c005c031037a32640054023837a4e82005c0310bce488c0de9439001602041be837f0082091c1ad913904a6058c94692c500464154041400b837e002c12c4081837e07cc0de835d049609440444031810200c41bd80f900ef087c1ec80768103045c018c03106f603e410f8077011a0202018c031037e07cc000918a811f061411288e88103006c047800303de02443fe808081233fc41528ec6811f385c1528e90811b000c8c54031803606fc18180311a8500f6328803d096d022e1528aa2810f06fc42d404b8526012a042c1bf061e340a041c6530b9215f4345406187d20a347e7405780060f62023c247001100ce0de86b10a7600cca94858104161672019c177030628a48f34025848e014a00fc0090309007626886d11ede2442004c0090e2606a413a82eb04b600cc8aa933f00fe00945478047003a197c89d401d80120bac99f807f0e2606a413a825b006645540128a8f008e34c40f5801f0142006c3c293a300c214bc00e80d513863b2402b86d680c3044407887850142006c00c86eb0dca25bc27084ef0be6007472380d513863b2402bd4eb1dce0eba023c057242e011c32581d103e5015e00d865f257a04a4325885103e5007e13a812d003632440f991f527ea007c094865f008d0096175802480130024019c03306ad0026175800901c20096001802e80130104004802500c20bac0018117168e460c02b8083085202340d7832f11b5020e214825c80c310a422b400980120184214847a80c3002417580190006163408b8057085226b4240400985d600640298009000616340b981f7168e132427883c900c240ba004c2eb0012090c050400980121c242d7825b05d6066426d8333023e020c08b80d302861d0c214818f0e4a4daa041c497025e189a004c2eb035203d48a291830a7e034c24b80090142021c3a7819901d5014e029818480670bb406c84a707e200cc0dd405380a60ac203ec00101ea055c0884053810601f40294083800218f4136801080a7038c214805280fb014c0418085085201f2042c01b00a6022c13a80848117014c17588b3267e0c7c0c5923f08520322029c26501060dbc0c5801b093e014c1a282db01160e2498082cf099602741c9408b893e1f12029c37700360f1424f80190af60ca491f83891bb60d4402981f107dd020e041826506ee061404580d10b1a1a3400c801b0bfa0d0c04784410711023e029911a81171274167825b04d5020e041808b030a0bac51d8053168d022e0c2819d008210a407080c90ce20cc4a55818a8107020c042c4290171020e0c2801b0852136c0ce80e30bfa019c12d814901ca0b5c05b807f85a2197c8c1406f80361cf4407806e80ef014404d406d808a0dec28c40518042061201ac7e507e900ae0c2802104b1009621484e4801b0b0469c835d053609bc045809f1195001e99492068007002400180070309000e2538009030a089400c8001004a000c0c0800d00860684643801b06aa16f412f804f0e7a34f4026802b11d2057c5f1400d800600240c28025006a210400681c4800700240c28025006a000c00d80770389009600081f30946129c0048185092e041c087805100060e34053828b00490146004801b00da01dc0e2801b021a06140008d5d014e01442ab830d0e7901de1a0800c80db002400081f3190e000c036831f00a2003410f81c480db) (q (ReplayFast.packedGroup 5 0x84c06a80a1013a21cca7686bd06bd008e5a4801d800e06140f9800103ba038400e801b0046129c52b40238016001c466401d800e06144e8811708c200dc0744005803a0fc400e8023030a006c1ae822503d6001c001865f190e02c40978a5700c63f740028065214d008e5a4801d8036001c0f98a9b0016061400081dd01c2001c52b88cc800f0bac01582eb003a000c32f80070342041c0c2814d014e232c093401d8226001e17580070006125c25382e50027038405084290039001e175810307b2002c0f8860523ce004c29d804101fa00d400380c4802709ec0f881ef080e002c5a2801b0026033407e40138016089494a806d06ba0d4c36e868d05e608c438f9393005230644028d6711d23a947a0883f1e9500364e880528017006c006800b00e2009a005c1bf001a07cc0098247005e006c32f80330062000400580090c8e159c0114013801a006c00580130086006c0068013004e197c00587bf08c1009e00580848027004c006801b001606fc29381f3000200fc013865f018600f468f802d0ea608944e8915d008a0a4c140850120a2080c7fc4045837e01141438da6808b002c8c5903a807b0124026402d807a06fc005912d004e07cc000802d1a3e1d6c39a866b008a0a1c140906f092a0c949794045805a06fc0f980011a3e1d6c39a866b0f6a002c8968027008a0a4c82491c920a10116000800b207a40ec19284eb25e640fa01fc1bf001a002c01f81bf001a07cc00d800b000203840df826904e201542e6819a806700c4005800505323842009c00d0036002c00980330087013c1498287208500ce00d800b001a004c042865f037e00ca009c1bf001a07cc000801b0016004c013912d0cbe0614128822513a2010c14380968087006c00581bf004e44b402d800b0812185c436868d208a09547fb403d8016017414982812095004e006801b001606fc00980051b660a0414c853b007a394c708865f1caa016c8ec93151cae167422584fa802706fc006800b002600fe32f8033830a2744230403185020a340b3402380163b9414c903c802706fc005801b081200340cd81f30002347c3aa9151002618f46c74013837e002c00d82690812066c0008d1f0eaa454401686170d1a004a006c2eb008a00340f7801b0206008c01f8043009620b40184023820600340f7801b001600cc8768d610f6e1cdc21880228067003402880332315014600d81ef001a040c0058c8b0ffa00ce02b80508063002c130400d83de0034081801b001632a40188061005a023a006c00d030a016417881130066185a030c00b00c20a7c05e406180160182025c00b1cb5010e0058e391c1d) (ReplayFast.packedGroup 3 0x34000825103f6295c0058a0d23f20312009c01f0076125c15b8019003600b4001801303d63244011813514ae095c01480a100720052014c03b003603541094023894600ec00d865f190e00a2009c1f304a2004a00fc03b094e096200ac1eb0946007c29f81b301e601e401180148027129c121803b092e004a016c03b04b100a605182131d6a017a010c02100a500261128008803f089400f4015802a014a013c22504f9008e68980528017002c7b9401d80163dfa002c00b1e9d000e0038005003a07ac01180030cbe3244013818503ca1e1411b886d034248c4949939325ad009e32f801b092e095c00184a30f0a))) (q (ReplayFast.packedGroup 2 0x9c03e878514260c241f2801780063ffc00d40158002000c008800b00360b5c0d4933f00fa0c22009c00300321a342c6800d001f005c00e400d8002000c008800b00360b5c03f8308801701cc004c0470001000e000802501c2002400740018032001c009802b022e0e740038b4723c2000c15b801b03e6) (q (ReplayFast.packedGroup 1 0x6a4229933f004e01f418483e503ee005c6988004801b0ad400680030032163400740138002000c32f80110c7a00840058013056a00540d488b3267e) (ReplayFast.packedGroup 0 0x32001c00480670002004c00180110c7a0084005800d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36952 : (runProg 6 (evenMask 217) (s36952,get4 s36952 0) p36952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h48 h68 h70 h76 h84 h86 h88 h90 h102 h104 h106 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,Z7425,(R u1 Z3 1)⟩,⟨Z1039,Z5135,Z1039,Z1039⟩,⟨(R u102 (R u70 Z1959 70) 102),(R Z5844 u106 106),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2981,(R Z6702 u116 116),Z2981,Z2981⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z4178,Z7647,(R u102 (R u70 Z277 70) 102)⟩,⟨Z1290,(R Z5392 u86 86),Z1290,Z1290⟩,⟨(R Z2211 u47 47),Z6154,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3162 127),(R Z6837 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4654 u106 106),Z7772,(R u79 Z557 79)⟩,⟨Z1478,(R (R Z5543 u36 36) u90 90),Z1478,Z1478⟩,⟨(R u49 Z2517 49),Z6306,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3268 63),Z7117,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4838,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u88 Z1649 88),(R Z5687 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2743 113),Z6518,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3563,Z7237,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R Z7450 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z5172 u106 106),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2029,(R Z5960 u68 68),Z2029,Z2029⟩,⟨(R u63 Z3023 63),(R Z6746 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4318,Z7683,(R u79 Z341 79)⟩,⟨Z1306,(R Z5416 u86 86),Z1306,Z1306⟩,⟨Z2276,Z6188,Z2276,Z2276⟩,⟨Z3203,(R (R Z6881 u68 68) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z622 15),Z4757,Z7851,(R u15 Z622 15)⟩,⟨Z1501,(R (R Z5570 u90 90) u106 106),Z1501,Z1501⟩,⟨(R u49 Z2542 49),Z6346,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,Z7144,Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4861 u36 36) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1737 u38 38),Z5727,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2787 102),(R Z6558 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3615,Z7261,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,Z7573,(R u65 Z71 65)⟩,⟨Z1171,(R (R Z5329 u86 86) u90 90),Z1171,Z1171⟩,⟨(R Z2130 u106 106),(R Z6006 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3085,(R Z6781 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z437 65),(R Z4414 u90 90),Z7710,(R u65 Z437 65)⟩,⟨Z1370,(R Z5470 u36 36),Z1370,Z1370⟩,⟨Z2343,(R Z6224 u116 116),Z2343,Z2343⟩,⟨Z3224,Z7055,Z3224,Z3224⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4792 u86 86) u106 106),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1517,(R Z5598 u36 36),Z1517,Z1517⟩,⟨(R Z2593 u116 116),Z6434,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3420,Z7175,Z3420,Z3420⟩⟩,⟨⟨Z881,Z4893,Z881,Z881⟩,⟨Z1809,(R Z5765 u36 36),Z1809,Z1809⟩,⟨(R u127 Z2852 127),Z6600,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3651,(R Z7290 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4012 u36 36),Z7626,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1241,(R Z5360 u86 86),Z1241,Z1241⟩,⟨Z2148,Z6110,Z2148,Z2148⟩,⟨(R Z3118 u116 116),(R Z6819 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z484,Z4510,Z7739,Z484⟩,⟨(R u76 Z1426 76),(R (R Z5511 u36 36) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u102 Z2382 102),Z6260,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3252 127),Z7096,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z716,(R Z4815 u90 90),Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5652,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2668 u36 36),Z6476,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3500,Z7215,Z3500,Z3500⟩⟩,⟨⟨(R u84 Z950 84),(R Z5086 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1887,(R Z5817 u106 106),Z1887,Z1887⟩,⟨(R u113 Z2940 113),Z6666,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3735,Z7344,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3800,(R Z7431 u116 116),(R u1 Z7 1)⟩,⟨Z1063,(R Z5141 u106 106),Z1063,Z1063⟩,⟨(R u102 (R u70 Z1969 70) 102),(R Z5851 u106 106),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2989,Z6710,Z2989,Z2989⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R Z4262 u86 86),Z7651,(R u102 (R u70 Z288 70) 102)⟩,⟨Z1294,(R (R Z5397 u86 86) u106 106),Z1294,Z1294⟩,⟨Z2223,Z6162,Z2223,Z2223⟩,⟨(R u127 Z3166 127),(R Z6843 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4698,Z7814,(R u76 Z603 76)⟩,⟨Z1482,(R (R Z5548 u36 36) u90 90),Z1482,Z1482⟩,⟨(R u113 Z2527 113),Z6314,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7122,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4846,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5699,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,Z6526,Z2753,Z2753⟩,⟨Z3578,Z7242,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3863,(R Z7465 u116 116),Z35⟩,⟨Z1142,(R Z5177 u106 106),Z1142,Z1142⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5968 u68 68),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3045 127),(R Z6751 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,Z4338,Z7687,Z349⟩,⟨Z1310,(R Z5428 u90 90),Z1310,Z1310⟩,⟨(R (R Z2289 u106 106) u112 112),Z6196,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3212,Z7040,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z646 79),Z4762,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1505,(R Z5575 u90 90),Z1505,Z1505⟩,⟨(R u49 Z2546 49),Z6406,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7159,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4867 u36 36),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1762 u106 106),(R Z5733 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u102 Z2796 102),Z6566,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3619,Z7270,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3911 u86 86),Z7578,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5337 u86 86) u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2135,(R Z6014 u68 68),Z2135,Z2135⟩,⟨Z3092,(R Z6791 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z447 65),Z4422,Z7721,(R u65 Z447 65)⟩,⟨Z1388,Z5486,Z1388,Z1388⟩,⟨Z2348,Z6230,Z2348,Z2348⟩,⟨Z3228,Z7062,Z3228,Z3228⟩⟩,⟨⟨(R Z697 u6 6),(R Z4798 u86 86),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1525,(R (R Z5610 u36 36) u106 106),Z1525,Z1525⟩,⟨(R u49 Z2597 49),Z6442,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,Z7186,Z3458,Z3458⟩⟩,⟨⟨(R Z888 u20 20),Z4901,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1814,(R (R Z5769 u36 36) u106 106),Z1814,Z1814⟩,⟨(R u40 Z2862 40),Z6616,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3668,Z7305,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4038,(R Z7631 u116 116),(R u1 Z212 1)⟩,⟨Z1257,(R (R Z5366 u86 86) u106 106),Z1257,Z1257⟩,⟨Z2152,Z6124,Z2152,Z2152⟩,⟨(R Z3122 u116 116),(R Z6824 u68 68),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4534,(R Z7756 u116 116),(R (R Z510 u90 90) u106 106)⟩,⟨(R u76 Z1430 76),(R Z5521 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6274,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3256 127),(R Z7104 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4820 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5658,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6488,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3521,Z7222,Z3521,Z3521⟩⟩,⟨⟨Z969,(R Z5103 u90 90),Z969,Z969⟩,⟨(R Z1896 u38 38),(R Z5822 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),Z6674,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3758,Z7351,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,Z7435,(R u1 Z18 1)⟩,⟨(R Z1072 u86 86),(R (R Z5150 u36 36) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1978 40),Z5860,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3002,(R Z6735 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4286 u86 86) u106 106),Z7662,(R u15 Z308 15)⟩,⟨Z1298,(R (R Z5402 u86 86) u106 106),Z1298,Z1298⟩,⟨Z2238,Z6170,Z2238,Z2238⟩,⟨Z3194,(R Z6847 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4722,Z7839,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1492,(R Z5560 u90 90),Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6326,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z7126,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4851,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5710 u36 36) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2774 u38 38),Z6534,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3591,Z7246,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R Z7483 u116 116),(R u1 Z43 1)⟩,⟨(R Z1154 u24 24),Z5190,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2089,(R Z5986 u68 68),Z2089,Z2089⟩,⟨(R u127 Z3056 127),(R Z6760 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4362,(R Z7694 u116 116),(R (R Z374 u6 6) u24 24)⟩,⟨Z1355,Z5440,Z1355,Z1355⟩,⟨(R Z2317 u47 47),Z6204,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3216,Z7044,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z657 79),Z4767,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1509,(R Z5580 u90 90),Z1509,Z1509⟩,⟨(R u49 Z2550 49),Z6414,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,Z7166,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4882,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1789 u36 36),Z5742,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2826 63),Z6580,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3635,Z7282,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3986 u86 86),Z7586,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5341 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2140,(R Z6022 u68 68),Z2140,Z2140⟩,⟨Z3097,(R Z6808 u68 68),Z3097,Z3097⟩⟩,⟨⟨Z455,Z4470,Z7725,Z455⟩,⟨Z1393,(R Z5492 u106 106),Z1393,Z1393⟩,⟨Z2354,Z6242,Z2354,Z2354⟩,⟨(R u63 Z3237 63),Z7070,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4803 u36 36),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1542,Z5626,Z1542,Z1542⟩,⟨(R u113 Z2632 113),Z6450,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,Z7191,Z3465,Z3465⟩⟩,⟨⟨Z934,(R Z5076 u86 86),Z934,Z934⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5776 u36 36),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u88 Z2889 88),Z6624,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3703,Z7322,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4126 u86 86),Z7635,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1274,(R Z5371 u86 86),Z1274,Z1274⟩,⟨Z2156,Z6132,Z2156,Z2156⟩,⟨(R u63 Z3128 63),(R Z6828 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4560 u36 36),Z7761,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5530 u90 90),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6282 u116 116),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3260 127),Z7108,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4825 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1627 u24 24),(R (R Z5665 u36 36) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2707 49),Z6498,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3533,Z7226,Z3533,Z3533⟩⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R Z5112 u90 90),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u102 Z1905 102),Z5829,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2958 113),Z6682,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3763,Z7361,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R Z7441 u116 116),(R u65 Z22 65)⟩,⟨Z1083,(R Z5156 u36 36),Z1083,Z1083⟩,⟨(R Z2024 u104 104),Z5890,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6742 u68 68),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4306 u86 86),Z7678,(R u15 Z320 15)⟩,⟨Z1302,(R Z5409 u86 86),Z1302,Z1302⟩,⟨(R u48 Z2243 48),Z6182,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3198,(R Z6873 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R Z4752 u86 86),(R Z7846 u116 116),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1496,(R Z5565 u90 90),Z1496,Z1496⟩,⟨(R u113 Z2537 113),Z6336,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R Z7134 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4856,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5715 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z6546,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3596,Z7253,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3878,Z7567,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u88 Z1161 88),(R Z5324 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2108,(R Z5994 u68 68),Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R Z6766 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4390 u90 90),Z7704,(R u1 Z414 1)⟩,⟨Z1363,(R Z5457 u106 106),Z1363,Z1363⟩,⟨Z2328,Z6216,Z2328,Z2328⟩,⟨Z3220,Z7049,Z3220,Z3220⟩⟩,⟨⟨Z669,(R Z4787 u86 86),Z669,Z669⟩,⟨Z1513,Z5587,Z1513,Z1513⟩,⟨(R u113 Z2574 113),Z6426,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3397,(R Z7170 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4887 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1799,Z5752,Z1799,Z1799⟩,⟨(R u127 Z2846 127),(R Z6592 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3642,Z7286,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4002,Z7595,(R Z139 u68 68)⟩,⟨Z1235,(R Z5352 u86 86),Z1235,Z1235⟩,⟨Z2144,Z6102,Z2144,Z2144⟩,⟨Z3109,(R (R Z6815 u68 68) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z480 u12 12),Z4490,Z7729,(R Z480 u12 12)⟩,⟨Z1401,Z5506,Z1401,Z1401⟩,⟨(R u48 Z2361 48),Z6252,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3248 127),(R Z7079 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4810,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1550 u86 86),(R Z5636 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2636 113),Z6460,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,Z7198,Z3493,Z3493⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5081 u86 86) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5782 u36 36),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2920 49),Z6656,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3718,Z7338,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4146,(R Z7640 u116 116),(R u65 Z237 65)⟩,⟨(R Z1285 u90 90),(R (R Z5379 u36 36) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2193,Z6146,Z2193,Z2193⟩,⟨(R u127 Z3151 127),(R Z6833 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4621 u106 106),Z7765,(R u79 Z550 79)⟩,⟨Z1468,(R (R Z5535 u90 90) u106 106),Z1468,Z1468⟩,⟨(R u49 Z2511 49),Z6290,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,Z7113,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),Z4832,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),(R Z5671 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2732 113),Z6510,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3542,Z7233,Z3542,Z3542⟩⟩,⟨⟨Z1026,Z5126,Z1026,Z1026⟩,⟨(R u102 Z1955 102),Z5836,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2969,(R Z6690 u116 116),Z2969,Z2969⟩,⟨Z3769,Z7412,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,Z7426,(R u1 Z4 1)⟩,⟨Z1046,Z5137,Z1046,Z1046⟩,⟨(R u102 (R u70 Z1960 70) 102),(R Z5845 u106 106),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨Z2984,(R Z6704 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z4186,Z7648,(R u102 (R u70 Z282 70) 102)⟩,⟨Z1291,(R Z5394 u86 86),Z1291,Z1291⟩,⟨(R Z2212 u47 47),Z6156,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3163 127),(R Z6838 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4662 u106 106),Z7792,(R u76 Z594 76)⟩,⟨Z1479,(R (R (R Z5544 u36 36) u90 90) u106 106),Z1479,Z1479⟩,⟨(R u49 Z2524 49),Z6308,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z7118,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4839 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u88 Z1650 88),(R Z5688 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2744 113),Z6520,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3566,Z7238,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,Z7451,(R u65 Z29 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z5173 u106 106),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5962 u68 68),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u63 Z3024 63),(R Z6747 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4322,Z7684,(R u79 Z343 79)⟩,⟨Z1307,(R Z5417 u86 86),Z1307,Z1307⟩,⟨(R u76 Z2277 76),Z6190,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3208,(R Z6883 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z630 15),(R Z4758 u36 36),(R Z7852 u116 116),(R u15 Z630 15)⟩,⟨Z1502,(R (R Z5571 u90 90) u106 106),Z1502,Z1502⟩,⟨(R u49 Z2543 49),Z6348,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3322,(R Z7149 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z786 79),(R Z4863 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1750 102),Z5729,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2790,(R Z6560 u116 116),Z2790,Z2790⟩,⟨Z3616,(R Z7262 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7575 u116 116),Z88⟩,⟨Z1174,(R (R (R Z5330 u36 36) u86 86) u90 90),Z1174,Z1174⟩,⟨(R Z2131 u106 106),(R Z6008 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3086,(R Z6782 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),(R Z4416 u90 90),Z7718,(R u65 Z440 65)⟩,⟨Z1371,(R Z5471 u36 36),Z1371,Z1371⟩,⟨Z2344,Z6225,Z2344,Z2344⟩,⟨Z3225,Z7056,Z3225,Z3225⟩⟩,⟨⟨Z694,(R Z4794 u86 86),Z694,Z694⟩,⟨Z1518,(R Z5601 u106 106),Z1518,Z1518⟩,⟨Z2594,Z6436,Z2594,Z2594⟩,⟨Z3451,Z7177,Z3451,Z3451⟩⟩,⟨⟨(R Z885 u20 20),Z4895,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1811,(R Z5766 u36 36),Z1811,Z1811⟩,⟨Z2855,Z6608,Z2855,Z2855⟩,⟨Z3661,(R Z7291 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z4018,(R Z7627 u116 116),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1247,(R Z5362 u86 86),Z1247,Z1247⟩,⟨Z2149,Z6112,Z2149,Z2149⟩,⟨(R Z3119 u116 116),(R Z6820 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4514 u36 36),(R Z7745 u116 116),(R Z485 u12 12)⟩,⟨Z1427,(R (R Z5514 u90 90) u106 106),Z1427,Z1427⟩,⟨(R u102 Z2383 102),Z6264,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3253 127),Z7097,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4816 u36 36) u90 90),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5653 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u20 20),Z6480,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3503,Z7216,Z3503,Z3503⟩⟩,⟨⟨(R u84 Z951 84),(R Z5087 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1891,(R Z5818 u106 106),Z1891,Z1891⟩,⟨(R u113 Z2943 113),Z6668,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3739,Z7347,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3810,Z7432,(R u1 Z8 1)⟩,⟨Z1064,Z5145,Z1064,Z1064⟩,⟨(R u102 (R u70 Z1970 70) 102),(R Z5852 u106 106),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨Z2990,Z6712,Z2990,Z2990⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R Z4266 u86 86),Z7655,(R u102 (R u70 Z291 70) 102)⟩,⟨Z1295,(R (R Z5398 u86 86) u106 106),Z1295,Z1295⟩,⟨Z2224,Z6164,Z2224,Z2224⟩,⟨Z3175,(R Z6844 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z604 76),Z4702,(R Z7815 u116 116),(R u76 Z604 76)⟩,⟨Z1483,(R (R Z5549 u36 36) u90 90),Z1483,Z1483⟩,⟨(R u113 Z2528 113),Z6316,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z7123,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4847,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5705,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2766,Z6528,Z2766,Z2766⟩,⟨Z3579,Z7243,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,Z7467,(R u1 Z37 1)⟩,⟨(R Z1150 u24 24),Z5180,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2083,(R Z5970 u68 68),Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z6752 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,(R Z4342 u106 106),Z7691,Z353⟩,⟨Z1311,(R Z5429 u90 90),Z1311,Z1311⟩,⟨Z2295,Z6198,Z2295,Z2295⟩,⟨Z3213,Z7041,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z647 79),Z4763,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1506,(R Z5576 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2547 49),Z6408,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R Z7160 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z792 79),(R Z4876 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1765,(R Z5735 u106 106),Z1765,Z1765⟩,⟨(R Z2801 u86 86),Z6568,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3620,Z7278,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3915,Z7583,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5338 u86 86) u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2137,(R Z6016 u68 68),Z2137,Z2137⟩,⟨Z3093,(R Z6792 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z449 65),Z4426,Z7722,(R u65 Z449 65)⟩,⟨Z1389,(R Z5488 u106 106),Z1389,Z1389⟩,⟨(R u48 Z2349 48),Z6232,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3229,(R Z7065 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u70 Z702 70),(R Z4799 u90 90),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1529,(R Z5614 u36 36),Z1529,Z1529⟩,⟨(R u49 Z2598 49),Z6444,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,Z7187,Z3460,Z3460⟩⟩,⟨⟨Z889,Z4902,Z889,Z889⟩,⟨Z1815,(R (R Z5771 u36 36) u106 106),Z1815,Z1815⟩,⟨(R u40 Z2865 40),(R Z6618 u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3670,Z7306,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4042,Z7632,(R u1 Z213 1)⟩,⟨Z1259,(R Z5367 u86 86),Z1259,Z1259⟩,⟨Z2153,Z6126,Z2153,Z2153⟩,⟨(R Z3123 u116 116),(R Z6825 u68 68),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z512,Z4542,Z7757,Z512⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5522 u36 36) u90 90),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6276,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z7105,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4821 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5660,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6492,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3524,Z7223,Z3524,Z3524⟩⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z5104 u90 90),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u102 Z1899 102),Z5823,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2953 113),Z6676,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3759,Z7352,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7438,(R u65 Z19 65)⟩,⟨(R Z1074 u86 86),(R Z5152 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2015,Z5866,Z2015,Z2015⟩,⟨(R Z3012 u106 106),(R Z6736 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4290 u86 86),Z7673,(R u15 Z309 15)⟩,⟨Z1299,(R Z5403 u86 86),Z1299,Z1299⟩,⟨Z2240,Z6172,Z2240,Z2240⟩,⟨Z3195,(R (R Z6860 u68 68) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4724,(R Z7840 u116 116),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1493,(R Z5561 u90 90),Z1493,Z1493⟩,⟨(R u113 Z2533 113),Z6328,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),Z7127,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4852 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5711 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2775,Z6536,Z2775,Z2775⟩,⟨Z3593,Z7247,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z7484,(R u1 Z44 1)⟩,⟨(R u88 Z1156 88),Z5191,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2095,(R Z5988 u68 68),Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R (R Z6761 u68 68) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4366,Z7695,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1356,Z5442,Z1356,Z1356⟩,⟨(R Z2318 u47 47),Z6210,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3217,Z7045,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z658 79),(R Z4784 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R Z5584 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2551 49),Z6416,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3355,(R Z7167 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4883 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1796,Z5744,Z1796,Z1796⟩,⟨(R u127 Z2834 127),Z6584,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3637,Z7283,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,Z7587,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5345 u86 86) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2141,(R Z6024 u68 68),Z2141,Z2141⟩,⟨Z3100,(R Z6812 u68 68),Z3100,Z3100⟩⟩,⟨⟨Z459,(R Z4474 u36 36),Z7726,Z459⟩,⟨Z1394,(R Z5493 u106 106),Z1394,Z1394⟩,⟨Z2355,Z6244,Z2355,Z2355⟩,⟨(R u63 Z3238 63),Z7071,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4806 u106 106),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5631,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2633 113),Z6452,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,Z7192,Z3488,Z3488⟩⟩,⟨⟨Z935,(R Z5077 u86 86),Z935,Z935⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5777 u36 36),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u88 Z2900 88),Z6626,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3710,(R Z7329 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4130,Z7637,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1277,(R Z5372 u86 86),Z1277,Z1277⟩,⟨Z2157,Z6136,Z2157,Z2157⟩,⟨(R u63 Z3137 63),(R Z6829 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4562 u36 36) u106 106),Z7762,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,(R Z5531 u90 90),Z1447,Z1447⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6284 u116 116),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3261 127),Z7109,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4827,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1628 u24 24),(R Z5666 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2719 49),Z6500,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,Z7227,Z3536,Z3536⟩⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5113 u90 90),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u102 Z1906 102),Z5830,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2961,Z6684,Z2961,Z2961⟩,⟨Z3764,Z7387,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,Z7442,(R u65 Z24 65)⟩,⟨Z1085,(R Z5165 u106 106),Z1085,Z1085⟩,⟨(R Z2025 u104 104),Z5918,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6743 u68 68),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4308 u86 86),(R Z7679 u116 116),(R u79 Z331 79)⟩,⟨Z1303,(R Z5410 u86 86),Z1303,Z1303⟩,⟨Z2245,Z6184,Z2245,Z2245⟩,⟨Z3199,(R (R Z6878 u68 68) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z4753,Z7848,(R u76 (R Z617 u68 68) 76)⟩,⟨Z1497,(R (R Z5566 u90 90) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2538 113),(R Z6338 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3316 u112 112),Z7135,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z766 15),Z4857,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5716 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2779 u38 38),Z6548,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3602,(R Z7254 u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3879,Z7568,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u88 Z1162 88),(R Z5325 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2121,(R Z5996 u68 68),Z2121,Z2121⟩,⟨Z3068,(R Z6767 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z415 1),(R Z4401 u90 90),Z7707,(R u1 Z415 1)⟩,⟨Z1364,(R Z5465 u36 36),Z1364,Z1364⟩,⟨Z2339,Z6218,Z2339,Z2339⟩,⟨Z3221,(R Z7050 u116 116),Z3221,Z3221⟩⟩,⟨⟨Z671,(R Z4788 u86 86),Z671,Z671⟩,⟨Z1514,(R Z5591 u106 106),Z1514,Z1514⟩,⟨(R u113 Z2575 113),Z6428,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3413,(R Z7171 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4888 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1800,(R (R Z5761 u36 36) u106 106),Z1800,Z1800⟩,⟨(R u127 Z2847 127),Z6594,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3644,(R Z7287 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4006,Z7596,(R (R Z163 u12 12) u36 36)⟩,⟨Z1236,(R (R Z5353 u36 36) u86 86),Z1236,Z1236⟩,⟨Z2145,Z6104,Z2145,Z2145⟩,⟨Z3110,(R Z6816 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R Z481 u12 12),Z4494,(R Z7730 u116 116),(R Z481 u12 12)⟩,⟨Z1407,Z5507,Z1407,Z1407⟩,⟨(R u48 Z2364 48),Z6254,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3249 127),Z7080,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u70 Z712 70),Z4811,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5640,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2645 u116 116),Z6462,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3495,(R Z7199 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z941 u20 20),(R Z5082 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1871,(R Z5786 u36 36),Z1871,Z1871⟩,⟨(R u49 Z2921 49),Z6660,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3719,Z7341,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4158,Z7641,(R u65 Z238 65)⟩,⟨(R Z1286 u90 90),(R (R Z5380 u36 36) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2203,Z6148,Z2203,Z2203⟩,⟨(R u127 Z3152 127),(R Z6834 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4622 u106 106),(R Z7766 u116 116),(R u79 Z551 79)⟩,⟨Z1469,(R Z5539 u90 90),Z1469,Z1469⟩,⟨(R u49 Z2514 49),Z6292,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z7114,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4833,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u88 Z1643 88),(R Z5680 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2733 113),Z6512,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3553,Z7234,Z3553,Z3553⟩⟩,⟨⟨Z1027,Z5127,Z1027,Z1027⟩,⟨(R u102 Z1956 102),Z5837,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2977,(R Z6692 u116 116),Z2977,Z2977⟩,⟨Z3773,Z7422,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,Z7429,(R u1 Z5 1)⟩,⟨Z1048,(R Z5138 u36 36),Z1048,Z1048⟩,⟨(R u102 Z1967 102),(R Z5846 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2986,(R Z6706 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u70 Z284 70),(R Z4254 u86 86),(R Z7649 u116 116),(R u70 Z284 70)⟩,⟨Z1292,(R Z5395 u86 86),Z1292,Z1292⟩,⟨(R Z2214 u47 47),(R Z6158 u116 116),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3164 127),(R Z6840 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4665 u106 106),(R Z7794 u116 116),(R u76 Z595 76)⟩,⟨Z1480,(R (R Z5545 u36 36) u90 90),Z1480,Z1480⟩,⟨(R u113 Z2525 113),Z6310,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7119,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4842 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1655,(R Z5690 u106 106),Z1655,Z1655⟩,⟨(R u113 Z2745 113),(R Z6522 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,Z7239,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z7452,(R u65 Z31 65)⟩,⟨Z1129,(R Z5175 u106 106),Z1129,Z1129⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5964 u68 68),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u63 Z3025 63),(R Z6748 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4326,(R Z7685 u116 116),(R u79 Z344 79)⟩,⟨Z1308,(R (R Z5421 u36 36) u90 90),Z1308,Z1308⟩,⟨(R u76 Z2278 76),Z6192,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3209,Z7037,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),Z4760,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R Z5572 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2544 49),Z6402,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z7151,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z787 79),(R Z4865 u36 36),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1751 102),Z5730,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u102 Z2791 102),Z6562,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3617,Z7264,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,Z7576,(R u1 Z89 1)⟩,⟨Z1181,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1181,Z1181⟩,⟨(R Z2133 u106 106),(R Z6010 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,(R Z6783 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z441 65),(R Z4418 u90 90),Z7719,(R u65 Z441 65)⟩,⟨Z1381,(R Z5472 u36 36),Z1381,Z1381⟩,⟨Z2345,Z6226,Z2345,Z2345⟩,⟨Z3226,Z7057,Z3226,Z3226⟩⟩,⟨⟨(R Z695 u6 6),(R Z4796 u86 86),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1519,Z5607,Z1519,Z1519⟩,⟨(R u49 Z2595 49),(R Z6438 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,Z7178,Z3452,Z3452⟩⟩,⟨⟨(R Z886 u20 20),Z4896,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1812,(R Z5767 u36 36),Z1812,Z1812⟩,⟨Z2859,Z6610,Z2859,Z2859⟩,⟨Z3663,Z7292,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z194,(R Z4022 u106 106),Z7628,Z194⟩,⟨Z1254,(R (R Z5363 u36 36) u86 86),Z1254,Z1254⟩,⟨Z2150,Z6118,Z2150,Z2150⟩,⟨Z3120,(R Z6821 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z486 76),Z4522,Z7754,(R u76 Z486 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5515 u90 90),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2384,Z6270,Z2384,Z2384⟩,⟨(R u127 Z3254 127),Z7098,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z720,(R Z4818 u90 90),Z720,Z720⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5655,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6484 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3506,Z7217,Z3506,Z3506⟩⟩,⟨⟨(R u84 Z952 84),(R Z5092 u36 36),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1892 u38 38),(R Z5820 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2946 113),Z6670,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3746,Z7349,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3811,Z7433,(R u1 Z9 1)⟩,⟨(R Z1070 u86 86),Z5147,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5854,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2991,(R Z6731 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4270 u86 86),Z7658,(R (R u70 Z294 70) u86 86)⟩,⟨Z1296,(R (R Z5400 u86 86) u106 106),Z1296,Z1296⟩,⟨Z2236,Z6166,Z2236,Z2236⟩,⟨Z3177,(R (R Z6845 u68 68) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z607 76),Z4706,Z7833,(R u76 Z607 76)⟩,⟨Z1490,(R (R Z5550 u36 36) u90 90),Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z6318,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7124,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4848,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5706,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,Z6530,Z2768,Z2768⟩,⟨Z3585,Z7244,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R Z7480 u116 116),(R u1 Z38 1)⟩,⟨(R Z1151 u24 24),Z5184,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2084,(R Z5980 u68 68),Z2084,Z2084⟩,⟨(R u127 Z3050 127),(R Z6753 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u40 Z360 40),Z4350,Z7692,(R u40 Z360 40)⟩,⟨Z1341,(R Z5430 u90 90),Z1341,Z1341⟩,⟨Z2300,Z6200,Z2300,Z2300⟩,⟨Z3214,Z7042,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z648 79),Z4765,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1507,(R Z5578 u90 90),Z1507,Z1507⟩,⟨(R u49 Z2548 49),Z6410,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3328,Z7162,Z3328,Z3328⟩⟩,⟨⟨Z811,Z4878,Z811,Z811⟩,⟨(R Z1787 u36 36),(R Z5736 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2806,Z6570,Z2806,Z2806⟩,⟨Z3632,Z7279,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3927,Z7584,(R u1 Z104 1)⟩,⟨(R u88 Z1216 88),(R (R Z5339 u86 86) u90 90),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2138,(R (R Z6018 u68 68) u116 116),Z2138,Z2138⟩,⟨Z3094,(R Z6806 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z450 65),Z4462,Z7723,(R u65 Z450 65)⟩,⟨Z1390,(R Z5489 u106 106),Z1390,Z1390⟩,⟨(R u48 Z2351 48),Z6234,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3232 63),Z7067,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z703,Z4801,Z703,Z703⟩,⟨Z1530,(R Z5615 u36 36),Z1530,Z1530⟩,⟨(R u49 Z2609 49),Z6446,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3462,Z7189,Z3462,Z3462⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4903,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1817,(R (R Z5772 u36 36) u106 106),Z1817,Z1817⟩,⟨(R u40 Z2871 40),(R Z6620 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3697,Z7320,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4044,Z7633,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1260,(R Z5368 u86 86),Z1260,Z1260⟩,⟨Z2154,Z6128,Z2154,Z2154⟩,⟨Z3124,(R (R Z6826 u68 68) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z524 15),Z4546,Z7758,(R u15 Z524 15)⟩,⟨(R u84 Z1438 84),(R (R Z5525 u90 90) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6278,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z7106,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4823 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5662,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,Z6494,Z2700,Z2700⟩,⟨Z3528,(R Z7224 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u84 Z998 84),(R (R Z5105 u36 36) u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1900 102),Z5825,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2955 113),(R Z6678 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3760,Z7356,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,Z7439,(R u65 Z20 65)⟩,⟨Z1075,(R Z5154 u36 36),Z1075,Z1075⟩,⟨Z2016,Z5868,Z2016,Z2016⟩,⟨(R Z3013 u90 90),(R Z6737 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4294 u86 86),Z7674,(R u15 Z314 15)⟩,⟨Z1300,(R Z5405 u86 86),Z1300,Z1300⟩,⟨Z2241,Z6174,Z2241,Z2241⟩,⟨Z3196,(R Z6869 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z614 76),Z4726,(R Z7841 u116 116),(R u76 Z614 76)⟩,⟨Z1494,(R Z5563 u90 90),Z1494,Z1494⟩,⟨(R u113 Z2534 113),Z6330,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),Z7131,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4853,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5712 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2776 u38 38),Z6538,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3594,Z7251,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R Z7486 u116 116),(R u1 Z45 1)⟩,⟨(R u88 Z1158 88),Z5192,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2096,(R Z5990 u68 68),Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R Z6762 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4374 u90 90),Z7696,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1361,(R Z5447 u106 106),Z1361,Z1361⟩,⟨(R Z2319 u47 47),Z6212,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3218,Z7047,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4785 u86 86) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1511,(R Z5585 u90 90),Z1511,Z1511⟩,⟨(R u113 Z2572 113),Z6418,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3357,Z7168,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4884 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1797,Z5746,Z1797,Z1797⟩,⟨(R u127 Z2837 127),Z6588,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3639,(R Z7284 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3994 u90 90),Z7593,(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),(R Z5349 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2142,(R Z6026 u68 68),Z2142,Z2142⟩,⟨Z3101,(R Z6813 u68 68),Z3101,Z3101⟩⟩,⟨⟨Z478,Z4482,(R Z7727 u116 116),Z478⟩,⟨Z1395,Z5496,Z1395,Z1395⟩,⟨Z2358,Z6248,Z2358,Z2358⟩,⟨(R u63 Z3241 63),Z7072,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u70 Z708 70),Z4807,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5633 u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2634 113),Z6454,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,Z7194,Z3489,Z3489⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5078 u36 36) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5780 u36 36),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6628,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3713,Z7331,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4134 u90 90),Z7638,(R u65 Z232 65)⟩,⟨(R Z1282 u90 90),(R (R Z5374 u36 36) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2159,Z6138,Z2159,Z2159⟩,⟨(R u63 Z3139 63),(R Z6830 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4578 u36 36),(R Z7763 u116 116),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1452,(R (R Z5532 u36 36) u90 90),Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z6286,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3262 127),Z7110,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4828 u36 36),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1629,(R Z5669 u36 36),Z1629,Z1629⟩,⟨(R u113 Z2727 113),Z6502,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3538,Z7228,Z3538,Z3538⟩⟩,⟨⟨Z1023,(R Z5114 u90 90),Z1023,Z1023⟩,⟨Z1911,Z5831,Z1911,Z1911⟩,⟨Z2965,Z6686,Z2965,Z2965⟩,⟨Z3765,(R Z7395 u116 116),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,Z7443,(R u65 Z25 65)⟩,⟨Z1094,Z5167,Z1094,Z1094⟩,⟨(R Z2027 u104 104),(R Z5942 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6744 u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4310 u86 86),Z7680,(R u79 Z335 79)⟩,⟨Z1304,(R Z5411 u86 86),Z1304,Z1304⟩,⟨(R u48 Z2248 48),Z6185,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3200,(R Z6879 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z618,(R Z4754 u90 90),(R Z7849 u116 116),Z618⟩,⟨Z1499,(R (R Z5567 u90 90) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R Z6340 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,Z7136,Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4858,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5725 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2781,Z6552,Z2781,Z2781⟩,⟨Z3613,Z7255,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,Z7569,(R u65 Z69 65)⟩,⟨(R u88 Z1165 88),(R (R Z5327 u86 86) u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2125,(R Z5998 u68 68),Z2125,Z2125⟩,⟨Z3071,(R Z6768 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),(R Z4402 u90 90),Z7708,(R u1 Z426 1)⟩,⟨Z1366,(R (R Z5466 u36 36) u106 106),Z1366,Z1366⟩,⟨Z2341,Z6220,Z2341,Z2341⟩,⟨Z3222,Z7051,Z3222,Z3222⟩⟩,⟨⟨Z678,(R (R Z4789 u36 36) u86 86),Z678,Z678⟩,⟨Z1515,Z5595,Z1515,Z1515⟩,⟨(R u113 Z2576 113),Z6430,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3417,Z7172,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4889,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1801,(R Z5762 u36 36),Z1801,Z1801⟩,⟨(R u127 Z2849 127),Z6596,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3645,Z7288,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4010 u36 36),Z7604,(R (R Z164 u20 20) u36 36)⟩,⟨Z1238,(R (R Z5356 u86 86) u106 106),Z1238,Z1238⟩,⟨Z2146,Z6106,Z2146,Z2146⟩,⟨Z3113,(R Z6817 u68 68),Z3113,Z3113⟩⟩,⟨⟨(R Z482 u12 12),Z4502,(R Z7731 u116 116),(R Z482 u12 12)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5509 u90 90),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2367,Z6256,Z2367,Z2367⟩,⟨(R u127 Z3250 127),Z7081,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u70 Z714 70),Z4812,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5646,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2652,Z6464,Z2652,Z2652⟩,⟨Z3496,Z7200,Z3496,Z3496⟩⟩,⟨⟨(R u84 Z948 84),(R Z5083 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1885,(R Z5787 u36 36),Z1885,Z1885⟩,⟨(R u49 Z2927 49),(R Z6662 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3722,Z7342,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4162 u106 106),Z7642,(R u65 Z239 65)⟩,⟨Z1287,(R (R Z5381 u36 36) u86 86),Z1287,Z1287⟩,⟨Z2204,Z6150,Z2204,Z2204⟩,⟨(R u127 Z3153 127),(R Z6835 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4638,(R Z7767 u116 116),(R u79 Z555 79)⟩,⟨Z1470,(R Z5540 u90 90),Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6298,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z7115 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4836,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u88 Z1646 88),Z5684,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2738 113),Z6514,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3557,(R Z7235 u116 116),Z3557,Z3557⟩⟩,⟨⟨Z1032,(R Z5128 u36 36),Z1032,Z1032⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z5838 u106 106),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2978,Z6696,Z2978,Z2978⟩,⟨Z3774,Z7423,Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,Z7430,(R u1 Z6 1)⟩,⟨Z1049,Z5140,Z1049,Z1049⟩,⟨(R u102 (R u70 Z1968 70) 102),(R Z5850 u106 106),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2988,(R Z6708 u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R (R Z4258 u86 86) u90 90),Z7650,(R u102 (R u70 Z286 70) 102)⟩,⟨Z1293,(R Z5396 u86 86),Z1293,Z1293⟩,⟨Z2217,(R Z6160 u116 116),Z2217,Z2217⟩,⟨(R u127 Z3165 127),(R Z6842 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4670 u106 106),(R Z7812 u116 116),(R u76 Z601 76)⟩,⟨Z1481,(R (R Z5546 u36 36) u90 90),Z1481,Z1481⟩,⟨(R u113 Z2526 113),Z6312,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),Z7120,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4844,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5695,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,(R Z6524 u116 116),Z2750,Z2750⟩,⟨Z3575,Z7240,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7457,(R u65 Z34 65)⟩,⟨Z1141,(R Z5176 u106 106),Z1141,Z1141⟩,⟨(R u40 Z2040 40),(R Z5966 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3037 63),(R Z6749 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4330 u36 36),(R Z7686 u116 116),(R u79 Z346 79)⟩,⟨Z1309,(R (R Z5424 u90 90) u106 106),Z1309,Z1309⟩,⟨(R u76 Z2288 76),Z6194,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3210,Z7038,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z645 79),(R Z4761 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,(R Z5574 u90 90),Z1504,Z1504⟩,⟨(R u49 Z2545 49),Z6404,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,Z7158,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4866 u36 36),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1757 102),Z5731,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u102 Z2793 102),Z6564,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3618,(R Z7269 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3903,Z7577,(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5335 u86 86) u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2134 u106 106),(R Z6012 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3091,(R (R Z6790 u68 68) u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z446 65),(R Z4419 u90 90),(R Z7720 u116 116),(R u65 Z446 65)⟩,⟨Z1382,(R Z5481 u106 106),Z1382,Z1382⟩,⟨Z2347,Z6228,Z2347,Z2347⟩,⟨Z3227,Z7058,Z3227,Z3227⟩⟩,⟨⟨(R Z696 u6 6),(R Z4797 u86 86),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1520,(R Z5609 u36 36),Z1520,Z1520⟩,⟨(R u49 Z2596 49),(R Z6440 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,(R Z7185 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z887 u20 20),Z4897,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1813,(R (R Z5768 u36 36) u106 106),Z1813,Z1813⟩,⟨Z2860,Z6612,Z2860,Z2860⟩,⟨Z3665,Z7296,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4030,Z7629,(R u1 Z211 1)⟩,⟨Z1256,(R Z5365 u86 86),Z1256,Z1256⟩,⟨Z2151,Z6120,Z2151,Z2151⟩,⟨(R Z3121 u116 116),(R Z6823 u68 68),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4526 u106 106),Z7755,(R u76 Z496 76)⟩,⟨(R u84 Z1429 84),(R Z5520 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u102 Z2394 102),Z6272,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3255 127),Z7102,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4819 u90 90) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5656 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6486,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3517,Z7218,Z3517,Z3517⟩⟩,⟨⟨(R u84 Z953 84),Z5099,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z1894 u38 38),(R Z5821 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),Z6672,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3756,(R Z7350 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3813,Z7434,(R u1 Z10 1)⟩,⟨(R Z1071 u86 86),(R Z5149 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1977,Z5856,Z1977,Z1977⟩,⟨Z2992,(R Z6732 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z300,(R Z4282 u86 86),Z7659,Z300⟩,⟨Z1297,(R (R Z5401 u86 86) u106 106),Z1297,Z1297⟩,⟨Z2237,Z6168,Z2237,Z2237⟩,⟨Z3185,(R Z6846 u68 68),Z3185,Z3185⟩⟩,⟨⟨(R u76 Z610 76),Z4721,Z7836,(R u76 Z610 76)⟩,⟨Z1491,(R (R Z5559 u90 90) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z6320,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R Z7125 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4849 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5709 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2771,Z6532,Z2771,Z2771⟩,⟨Z3589,(R Z7245 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,Z7481,(R u1 Z39 1)⟩,⟨(R Z1153 u24 24),Z5186,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2086,(R Z5984 u68 68),Z2086,Z2086⟩,⟨(R u127 Z3051 127),(R Z6754 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u40 Z371 40),Z4358,Z7693,(R u40 Z371 40)⟩,⟨Z1343,(R Z5436 u106 106),Z1343,Z1343⟩,⟨(R Z2316 u47 47),Z6202,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3215,Z7043,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z656 79),Z4766,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1508,(R Z5579 u90 90),Z1508,Z1508⟩,⟨(R u49 Z2549 49),Z6412,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,Z7163,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4881,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5737 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2815 63),Z6572,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,(R Z7280 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3978,(R Z7585 u116 116),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5340 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2139,(R (R Z6020 u68 68) u116 116),Z2139,Z2139⟩,⟨Z3095,(R Z6807 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z452 65),Z4466,(R Z7724 u116 116),(R u65 Z452 65)⟩,⟨Z1392,(R Z5491 u106 106),Z1392,Z1392⟩,⟨(R u48 Z2352 48),Z6236,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3233 63),Z7069,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z704,Z4802,Z704,Z704⟩,⟨Z1536,(R Z5625 u106 106),Z1536,Z1536⟩,⟨(R u49 Z2610 49),Z6448,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,Z7190,Z3463,Z3463⟩⟩,⟨⟨Z917,(R (R Z5074 u86 86) u90 90),Z917,Z917⟩,⟨Z1846,(R (R Z5773 u36 36) u106 106),Z1846,Z1846⟩,⟨(R Z2881 u24 24),Z6622,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3701,Z7321,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4046,Z7634,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1273,(R Z5370 u86 86),Z1273,Z1273⟩,⟨Z2155,Z6130,Z2155,Z2155⟩,⟨(R u63 Z3127 63),(R Z6827 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4550,Z7759,(R u15 Z531 15)⟩,⟨(R u76 Z1439 76),(R Z5529 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6280,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z7107,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4824 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,(R Z5664 u36 36),Z1606,Z1606⟩,⟨(R u49 Z2706 49),Z6496,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3531,Z7225,Z3531,Z3531⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5108 u90 90) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u102 Z1901 102),Z5826,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2956 113),(R Z6680 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3762,Z7360,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7440,(R u65 Z21 65)⟩,⟨Z1081,(R Z5155 u36 36),Z1081,Z1081⟩,⟨Z2022,Z5872,Z2022,Z2022⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6738 u68 68),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4302 u86 86),Z7677,(R u15 Z317 15)⟩,⟨Z1301,(R Z5406 u86 86),Z1301,Z1301⟩,⟨Z2242,Z6176,Z2242,Z2242⟩,⟨Z3197,(R Z6870 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4730,Z7845,(R u76 (R Z615 u68 68) 76)⟩,⟨Z1495,(R Z5564 u90 90),Z1495,Z1495⟩,⟨(R u113 Z2536 113),Z6334,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3297 127),Z7133,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4854,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1712,(R Z5714 u36 36),Z1712,Z1712⟩,⟨(R Z2777 u38 38),Z6540,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3595,Z7252,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3876,(R Z7487 u116 116),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 Z1159 88),(R (R Z5317 u36 36) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2107,(R Z5992 u68 68),Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z6763 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R Z4378 u90 90),Z7701,Z406⟩,⟨Z1362,Z5451,Z1362,Z1362⟩,⟨Z2326,Z6214,Z2326,Z2326⟩,⟨Z3219,Z7048,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z660 79),(R Z4786 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1512,(R Z5586 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2573 113),Z6420,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3359,Z7169,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4886 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1798,Z5750,Z1798,Z1798⟩,⟨(R u127 Z2840 127),(R Z6590 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3641,Z7285,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R Z7594 u116 116),(R u65 Z130 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5350 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2143,(R Z6028 u68 68),Z2143,Z2143⟩,⟨Z3107,(R Z6814 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z479,(R Z4486 u106 106),Z7728,Z479⟩,⟨Z1398,Z5497,Z1398,Z1398⟩,⟨(R u48 Z2360 48),Z6250,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7078,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z710,Z4808,Z710,Z710⟩,⟨(R Z1549 u90 90),(R Z5635 u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2635 113),Z6456,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,Z7197,Z3491,Z3491⟩⟩,⟨⟨(R Z939 u20 20),(R Z5080 u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5781 u36 36),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2912,Z6654,Z2912,Z2912⟩,⟨Z3716,Z7334,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4142,Z7639,(R u65 Z233 65)⟩,⟨(R Z1283 u90 90),(R (R (R Z5375 u36 36) u86 86) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2191,Z6140,Z2191,Z2191⟩,⟨(R u63 Z3140 63),(R Z6831 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4580 u36 36),Z7764,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1465,(R Z5534 u90 90),Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z6288,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),Z7112,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4831 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R Z5670 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2731 113),Z6504,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3540,Z7229,Z3540,Z3540⟩⟩,⟨⟨Z1025,(R Z5120 u106 106),Z1025,Z1025⟩,⟨Z1923,Z5835,Z1923,Z1923⟩,⟨Z2966,Z6688,Z2966,Z2966⟩,⟨Z3767,Z7411,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3849,Z7449,(R u65 Z26 65)⟩,⟨(R (R Z1097 u6 6) u24 24),Z5169,(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R Z2028 u104 104),(R Z5958 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3018,(R (R Z6745 u68 68) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4314 u90 90),Z7681,(R u79 Z340 79)⟩,⟨Z1305,(R Z5415 u86 86),Z1305,Z1305⟩,⟨(R u48 Z2254 48),Z6186,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3201,(R Z6880 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),Z4756,(R Z7850 u116 116),(R u15 Z621 15)⟩,⟨Z1500,(R (R Z5569 u90 90) u106 106),Z1500,Z1500⟩,⟨Z2541,Z6342,Z2541,Z2541⟩,⟨Z3318,Z7143,Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4860 u36 36),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1736 u36 36),Z5726,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u102 Z2782 102),Z6556,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3614,Z7256,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7572,(R u65 Z70 65)⟩,⟨Z1167,(R (R Z5328 u86 86) u90 90),Z1167,Z1167⟩,⟨Z2128,(R Z6000 u68 68),Z2128,Z2128⟩,⟨Z3073,(R Z6777 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),(R Z4410 u90 90),(R Z7709 u116 116),(R u65 Z434 65)⟩,⟨Z1369,(R Z5467 u36 36),Z1369,Z1369⟩,⟨Z2342,(R Z6222 u116 116),Z2342,Z2342⟩,⟨Z3223,Z7052,Z3223,Z3223⟩⟩,⟨⟨Z690,(R Z4791 u86 86),Z690,Z690⟩,⟨Z1516,Z5597,Z1516,Z1516⟩,⟨(R u113 Z2577 113),Z6432,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3418,Z7173,Z3418,Z3418⟩⟩,⟨⟨Z864,Z4892,Z864,Z864⟩,⟨Z1808,(R Z5763 u36 36),Z1808,Z1808⟩,⟨(R u127 Z2850 127),Z6598,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3649,Z7289,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4011 u36 36),Z7611,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1239,(R Z5358 u86 86),Z1239,Z1239⟩,⟨Z2147,Z6108,Z2147,Z2147⟩,⟨Z3116,(R Z6818 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R Z483 u12 12),Z4506,Z7732,(R Z483 u12 12)⟩,⟨(R u84 Z1425 84),(R Z5510 u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2373 u38 38),Z6258,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3251 127),Z7095,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4814 u90 90),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5650,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,Z6472,Z2658,Z2658⟩,⟨Z3498,Z7201,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z949 84),(R Z5085 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1886,(R Z5788 u36 36),Z1886,Z1886⟩,⟨(R u49 Z2932 49),(R Z6664 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3733,Z7343,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4170,Z7646,(R u70 Z275 70)⟩,⟨Z1289,(R (R Z5390 u86 86) u106 106),Z1289,Z1289⟩,⟨(R Z2210 u47 47),Z6152,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3154 127),(R (R Z6836 u68 68) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4646,Z7768,(R u79 Z556 79)⟩,⟨Z1471,(R Z5541 u90 90),Z1471,Z1471⟩,⟨(R u49 Z2516 49),Z6304,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7116,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4837,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u88 Z1647 88),Z5685,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2739 113),Z6516,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3559,Z7236,Z3559,Z3559⟩⟩,⟨⟨Z1038,(R Z5131 u106 106),Z1038,Z1038⟩,⟨(R u102 Z1958 102),(R Z5840 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2980,Z6700,Z2980,Z2980⟩,⟨Z3793,Z7424,Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36952 ok36952)
