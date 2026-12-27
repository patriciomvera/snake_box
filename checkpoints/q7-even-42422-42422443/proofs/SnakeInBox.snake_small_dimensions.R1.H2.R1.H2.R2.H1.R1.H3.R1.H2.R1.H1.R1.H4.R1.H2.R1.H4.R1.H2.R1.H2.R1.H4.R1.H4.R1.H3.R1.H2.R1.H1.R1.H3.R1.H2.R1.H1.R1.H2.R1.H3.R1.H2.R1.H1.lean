import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s35301 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522833) (lf 936859778536783920) (lf 155653)) (node (lf 417827) (lf 963877534855512118) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 123159530176596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 7748569336651822268428) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3350935) (lf 990893080339775544) (lf 13624369291)) (node (lf 127555698237604) (lf 927833887449874448) (lf 127555698237604) (lf 127555698237604)) (node (lf 663631) (lf 1004413777510744084) (lf 663631) (lf 663631)) (node (lf 68727060930661) (lf 8560181044298291658772) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 86321931657349) (lf 3252619) (lf 9003056051943247773766) (lf 86321931657349)) (node (lf 1071952929991475342) (lf 7600833261072361553944) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16443416725) (lf 122609640030276) (lf 16443416725) (lf 16443416725)) (node (lf 13724918087124272316500) (lf 936838887815807012) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 51131384569877) (lf 878301993364799516) (lf 51131384569877) (lf 51131384569877)) (node (lf 94902964506261946789871642) (lf 7896026211044618059816) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389402717) (lf 7453223273088327909388) (lf 8389402717) (lf 8389402717)) (node (lf 16846250171) (lf 891806189405732906) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3440927) (lf 120953527566384) (lf 1597579)) (node (lf 8412490009117514285188) (lf 1080977173353726030) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 120410416439435) (lf 8043735292514105196622) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047274567) (lf 738671705970737172) (lf 7047274567) (lf 7047274567))) (node (node (lf 94568470126730) (lf 3457359) (lf 909830486070214716) (lf 94568470126730)) (node (lf 8633913990596238000266) (lf 11677319184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7584096337) (lf 122606553235492) (lf 7584096337) (lf 7584096337)) (node (lf 16175194287) (lf 1098959680724369428) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268893331) (lf 3539325) (lf 945870278205522000) (lf 10268893331)) (node (lf 63225878470707) (lf 138548666662936) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430150809) (lf 1044943972181205062) (lf 14430150809) (lf 14430150809)) (node (lf 8121147507) (lf 8560226089090658467876) (lf 8121147507) (lf 8121147507))) (node (node (lf 121506840682637) (lf 963877533915988008) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064438813) (lf 119858310889516) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218653) (lf 765688909715030028) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245789) (lf 891806189405896746) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11074117765) (lf 3506473) (lf 7748524321546269409330) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 1080987066810892384) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315529797) (lf 8855419057754612645974) (lf 7315529797) (lf 7315529797)) (node (lf 66528037642341) (lf 909808493555744788) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473613) (lf 3490139) (lf 990902974870536260) (lf 3288473613)) (node (lf 33538393350157) (lf 1080977167783411728) (lf 33538393350157) (lf 33538393350157)) (node (lf 102158438020455122562727954) (lf 122608834625584) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225898279995991999184976) (lf 8117333094534983532580) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10268893333) (lf 1597456) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957927) (lf 9297933718055750565916) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694859) (lf 1044949469739343952) (lf 67626072694859) (lf 67626072694859)) (node (lf 2039929) (lf 846767993437683750) (lf 2039929) (lf 2039929))) (node (node (lf 221207) (lf 1080971124496269356) (lf 221207) (lf 221207)) (node (lf 1135011022429847708) (lf 100067235512366) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827023) (lf 828739301813977100) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 936846584397054000) (lf 974959) (lf 974959)))) (node (node (node (lf 2751668241) (lf 3227955) (lf 909828284765208632) (lf 2751668241)) (node (lf 57727649128485) (lf 1080947480969019408) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912858300615) (lf 122604942295052) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117020816129425576) (lf 846758098370002964) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14161207443) (lf 3342691) (lf 1099005860212703300) (lf 14161207443)) (node (lf 1433647) (lf 1117024657037197328) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 103360468910140) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 801730898189238308) (lf 7718199347) (lf 7718199347))) (node (node (lf 85232590957988797898440714) (lf 10939990040) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1405154423445192728) (lf 6420241649148895789096) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9224371956933029675162) (lf 666609713886167052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712016057) (lf 990883183661187110) (lf 16712016057) (lf 16712016057))) (node (node (lf 1318945) (lf 12214362166) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 119858981978166) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 945832893065232396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 103361341259824) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 111057922768944) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 927848738104918074) (lf 1466531) (lf 1466531)) (node (lf 663623) (lf 138552827412566) (lf 663623) (lf 663623)) (node (lf 7047258149) (lf 9002947933666353479692) (lf 7047258149) (lf 7047258149))) (node (node (lf 1946263563) (lf 3293511) (lf 891816085010546748) (lf 1946263563)) (node (lf 90068884532267570048622626) (lf 1134999473395925008) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6510223439) (lf 1044916484390510612) (lf 6510223439) (lf 6510223439)) (node (lf 8389501029) (lf 8117477200926966628372) (lf 8389501029) (lf 8389501029))) (node (node (lf 702645114753925252) (lf 3449251) (lf 8560226109981379395658) (lf 702645114753925252)) (node (lf 26941189333009) (lf 95667712540696) (lf 26941189333009) (lf 26941189333009)) (node (lf 12618104422856248672278) (lf 127558314950724) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641320661) (lf 90167201792036) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 85837127663781805736280084) (lf 963877533110681628) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399648939) (lf 8855392010868080934952) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820701) (lf 738667311950757900) (lf 6241820701) (lf 6241820701)) (node (lf 68727732084845) (lf 93465736511530) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1089541) (lf 3178789) (lf 134148204101680) (lf 1089541)) (node (lf 30239724216359) (lf 1008922875703066708) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 9150566958536455831630) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040927463) (lf 8117306064141126238228) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140973575) (lf 3195219) (lf 8560280145480326545468) (lf 1140973575)) (node (lf 33538393350187) (lf 12482723856) (lf 33538393350187) (lf 33538393350187)) (node (lf 132506252353743) (lf 91265841004582) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911023) (lf 6936723459416915230756) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159251) (lf 3473791) (lf 1044949470007853136) (lf 12282159251)) (node (lf 133603213631667) (lf 8855401009271242670104) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711950549) (lf 1099000917913403462) (lf 16711950549) (lf 16711950549)) (node (lf 7986896951) (lf 945846088949710884) (lf 7986896951) (lf 7986896951))) (node (node (lf 121508719730837) (lf 878297596391964716) (lf 121508719730837) (lf 121508719730837)) (node (lf 1423205656064114732) (lf 7822239236948668891180) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9298167940976811344028) (lf 891789696731316236) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105000128732) (lf 1044928579018194986) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 319495) (lf 3260715) (lf 9002902918560800620594) (lf 319495)) (node (lf 8486322024707295297670) (lf 1135030264486920288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315529741) (lf 9150666042126304673878) (lf 7315529741) (lf 7315529741)) (node (lf 8121032745) (lf 1044916484390125588) (lf 8121032745) (lf 8121032745))) (node (node (lf 1204243) (lf 3318163) (lf 945870276460675140) (lf 1204243)) (node (lf 59927477723173) (lf 1117009263874179088) (lf 59927477723173) (lf 59927477723173)) (node (lf 118211795902611) (lf 127550328922160) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279994892218925104) (lf 801730896981262372) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12416393365) (lf 116559171977232) (lf 12416393365) (lf 12416393365)) (node (lf 135801968418983) (lf 113260167282716) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 1044950569250971730) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515448) (lf 990883183661023270) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86441664369572614215221262) (lf 13087653934) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12685090977) (lf 117659421818926) (lf 12685090977) (lf 12685090977)) (node (lf 12987084341976450695200) (lf 8117396131735627300876) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 846777889042399280) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9740061028098951397380) (lf 3359031) (lf 1044936275599589432) (lf 9740061028098951397380)) (node (lf 7046832169) (lf 774704900767711248) (lf 7046832169) (lf 7046832169)) (node (lf 114912858267791) (lf 936825694683004940) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255283307) (lf 8117414150532183326740) (lf 8255283307) (lf 8255283307))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 8117477228414757322822) (lf 7748434236364146507923)) (node (lf 61026184060967) (lf 8264843990133075312664) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135158293) (lf 936852082962071612) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 7305739405685070168100) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698127515) (lf 927848735823216664) (lf 14698127515) (lf 14698127515)) (node (lf 12416639129) (lf 95668786282536) (lf 12416639129) (lf 12416639129)) (node (lf 53332555817045) (lf 7674512144379207122956) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615707) (lf 891803992932794406) (lf 8389615707) (lf 8389615707))) (node (node (lf 2214797329) (lf 13826023502) (lf 2214797329) (lf 2214797329)) (node (lf 5704818693) (lf 113262180548666) (lf 5704818693) (lf 5704818693)) (node (lf 1876163) (lf 1098955282677530636) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 114354578554928) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3326235) (lf 1044949469739221040) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1080971125435793466) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 860241) (lf 131956428636256) (lf 860241) (lf 860241)) (node (lf 7852564549) (lf 8560280119092047478796) (lf 7852564549) (lf 7852564549))) (node (node (lf 1946296333) (lf 3457353) (lf 990895278289092668) (lf 1946296333)) (node (lf 96218878664843) (lf 837764092583575568) (lf 96218878664843) (lf 96218878664843)) (node (lf 53331750412305) (lf 122606552907812) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211047) (lf 8560226080294565445652) (lf 7584211047) (lf 7584211047))) (node (node (lf 954848892909928580) (lf 3187075) (lf 945866979670638666) (lf 954848892909928580)) (node (lf 62125695672361) (lf 102264782405656) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134423) (lf 134148203995204) (lf 14430134423) (lf 14430134423)) (node (lf 139104664461525) (lf 7748524313849688014884) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86322065875085) (lf 1135014318951071772) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001394393259) (lf 6715398563727063498796) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890978005) (lf 6789149493632830849036) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366077) (lf 828755794488393770) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 565253) (lf 3309861) (lf 891810587452407858) (lf 565253)) (node (lf 88859811084653856798556166) (lf 1008923977362178134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436432397) (lf 8265105231896812109908) (lf 5436432397) (lf 5436432397)) (node (lf 16040911047) (lf 747678905225494548) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723237347941498886) (lf 3342675) (lf 936857579513495620) (lf 81605370723237347941498886)) (node (lf 24741897609229) (lf 14630469648) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430990) (lf 122606687453222) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856946281) (lf 8560036937906308562980) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429905047) (lf 107212852920336) (lf 9003002015344788996178) (lf 14429905047)) (node (lf 1089971177395601554) (lf 8855446045267516456984) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136354475983060) (lf 1004423676739420234) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130775) (lf 1044925280752042020) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414157133615939732) (lf 13087637548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091067) (lf 8265096202707324796972) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 990868890009862156) (lf 1826911) (lf 1826911)) (node (lf 139104597278908) (lf 8560181056392919564330) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 13355835527) (lf 3408175) (lf 9002947954557074407474) (lf 13355835527)) (node (lf 2751782949) (lf 756688302966505488) (lf 2751782949) (lf 2751782949)) (node (lf 7315628045) (lf 9298239996915272777818) (lf 7315628045) (lf 7315628045)) (node (lf 136904835915945) (lf 9002812830075578630164) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5570207763) (lf 3473761) (lf 1098992666072973380) (lf 5570207763)) (node (lf 95119232770189) (lf 1117010363385823248) (lf 95119232770189) (lf 95119232770189)) (node (lf 133605092909203) (lf 936846585403932722) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175186128) (lf 891802890870849572) (lf 16175186128) (lf 16175186128))) (node (node (lf 1946378259) (lf 123158389325840) (lf 1946378259) (lf 1946378259)) (node (lf 1107986675685277846) (lf 123155772080156) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733373595) (lf 120953527566399) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 801731997700866086) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1826977) (lf 963877534318641198) (lf 1826977) (lf 1826977)) (node (lf 1540256) (lf 8265069182209072152622) (lf 1540256) (lf 1540256)) (node (lf 15101304993) (lf 846753700323491852) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 936849882931986480) (lf 2023663) (lf 2023663)))) (node (node (node (lf 5033517067) (lf 3211577) (lf 7674755362948341383224) (lf 5033517067)) (node (lf 128104447402149) (lf 981870486713761808) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532717199) (lf 76973062479884) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 936830091722784788) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 3457393) (lf 936857581392625734) (lf 46731190542357)) (node (lf 96218744414351) (lf 92369177608216) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 108858027065412) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 846766894463025188) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698111115) (lf 1008913529116033048) (lf 14698111115) (lf 14698111115)) (node (lf 136901614297241) (lf 113260972589096) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241869909) (lf 9002677717688710758412) (lf 6241869909) (lf 6241869909)) (node (lf 8255135803) (lf 8560280133385698639910) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319069) (lf 15033983072) (lf 1319069) (lf 1319069)) (node (lf 6912925767) (lf 123157785346106) (lf 6912925767) (lf 6912925767)) (node (lf 1892547) (lf 8560181039900245147660) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 7248314416) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1044950569250865200) (lf 1335431)) (node (lf 125905692598437) (lf 981897981551394894) (lf 125905692598437) (lf 125905692598437)) (node (lf 7181393995) (lf 8855401025763917086774) (lf 7181393995) (lf 7181393995)) (node (lf 15638241445) (lf 9003056020057410568204) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049477) (lf 3391821) (lf 7748524327043827548220) (lf 95118293049477)) (node (lf 129205167055019) (lf 1008900880973791248) (lf 129205167055019) (lf 129205167055019)) (node (lf 663569) (lf 936838888822538276) (lf 663569) (lf 663569)) (node (lf 7449731119) (lf 9002956945263654748180) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910023) (lf 3416479) (lf 9003002010946742485066) (lf 1677910023)) (node (lf 11216124826914795126824) (lf 119856968712216) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135804116164807) (lf 936857580520210502) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117027414004498644) (lf 9002902910864219226148) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 121508719730843) (lf 11275624488) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126003273486450842) (lf 102266124582956) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733455517) (lf 6789167508031340363788) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658419772) (lf 7453331375972059414570) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 990889780730953778) (lf 2483200005)) (node (lf 127005338443943) (lf 1008926176385433690) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315628107) (lf 9298140914424935563348) (lf 7315628107) (lf 7315628107)) (node (lf 15503777959) (lf 765693307761541140) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706439) (lf 3424599) (lf 108858899480644) (lf 13892706439)) (node (lf 59926403964941) (lf 16912449552) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 93465736896554) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084186161) (lf 6936741473815424745508) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 2214797333) (lf 107214061027344) (lf 1098999263142969436) (lf 2214797333)) (node (lf 31339772796967) (lf 92369446043676) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354475983000) (lf 122609103372362) (lf 136354475983000) (lf 136354475983000)) (node (lf 16577781975) (lf 6936741474914936373286) (lf 16577781975) (lf 16577781975))) (node (node (lf 270363) (lf 963877534184423468) (lf 270363) (lf 270363)) (node (lf 12684992669) (lf 9298167914032467279916) (lf 12684992669) (lf 12684992669)) (node (lf 778319) (lf 7674647252368028483596) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 990885383758381098) (lf 1056863) (lf 1056863)))) (node (node (node (lf 891803995751956615) (lf 3211569) (lf 9003001997752602951730) (lf 891803995751956615)) (node (lf 3825541159) (lf 954846689523597328) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 1004396184787566604) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 7674674278363839266836) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403094675) (lf 3162467) (lf 1044956066809086020) (lf 10403094675)) (node (lf 95119165653132) (lf 1117012562409111568) (lf 95119165653132) (lf 95119165653132)) (node (lf 8929206032956583854226) (lf 101161445654584) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255348851) (lf 990882084149395492) (lf 8255348851) (lf 8255348851))) (node (node (lf 3959644179) (lf 878294296514854936) (lf 3959644179) (lf 3959644179)) (node (lf 31339772715033) (lf 8265096193911231774748) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855771) (lf 127550597431391) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456441) (lf 8560118003799113007142) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237135) (lf 1116999921649516590) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 102266795671606) (lf 581699) (lf 581699)) (node (lf 843877) (lf 846753703007846412) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 103358656905264) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13624254603) (lf 3506491) (lf 8560226100085774745656) (lf 13624254603)) (node (lf 1044936279962468516) (lf 1134992876326060048) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781650092566125297806) (lf 122605479165972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 81371108769812) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981046450943836164) (lf 3178869) (lf 8560280150977884684358) (lf 10182981046450943836164)) (node (lf 96218677297294) (lf 8855193843688383250456) (lf 96218677297294) (lf 96218677297294)) (node (lf 14295916693) (lf 114354578554943) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867109) (lf 8560136017098110894116) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 33537051025429) (lf 10469269532) (lf 33537051025429) (lf 33537051025429)) (node (lf 1116994424628641944) (lf 123156577386536) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725718605853) (lf 6789140486433576091660) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 9003056034351061729318) (lf 16980598971) (lf 16980598971))) (node (node (lf 1843361) (lf 16912769148) (lf 1843361) (lf 1843361)) (node (lf 1035945575865442498) (lf 117661569302606) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990851) (lf 7748542315054057996300) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 990900775847247920) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 945866977925742640) (lf 90119)) (node (lf 1351843) (lf 981891933365026870) (lf 1351843) (lf 1351843)) (node (lf 5436399685) (lf 131955623329876) (lf 5436399685) (lf 5436399685)) (node (lf 7315726437) (lf 8117504218126684389388) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3547567) (lf 9003002001051137835064) (lf 13624500363)) (node (lf 1400875) (lf 954855485616750608) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 936830092729516052) (lf 6510223439) (lf 6510223439)) (node (lf 8389533805) (lf 891794097328144404) (lf 8389533805) (lf 8389533805))) (node (node (lf 117108525703317) (lf 3375481) (lf 1098987168515063878) (lf 117108525703317)) (node (lf 26941189365801) (lf 8264916047727113371672) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206549) (lf 120952655151172) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936101522781798484) (lf 945846087204765732) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 51131384569869) (lf 878304192388087836) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 7822347321140702724136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321693) (lf 7674584201973245181964) (lf 6510321693) (lf 6510321693)) (node (lf 16846119099) (lf 936842186350526506) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335443) (lf 3473695) (lf 1098999263142838320) (lf 1335443)) (node (lf 1026913085091496068) (lf 1135020368882270286) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1053962173398212802) (lf 8043744299713359953998) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7047274535) (lf 738671707312914452) (lf 7047274535) (lf 7047274535))) (node (node (lf 774704907278172292) (lf 3490127) (lf 8560226102284798001212) (lf 774704907278172292)) (node (lf 8633913991695749628042) (lf 1080959575597105168) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223377) (lf 765703202493775910) (lf 6510223377) (lf 6510223377)) (node (lf 16040943823) (lf 6272640672762163413028) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893319) (lf 3359103) (lf 9002956978249003581520) (lf 10268893319)) (node (lf 63225878437907) (lf 8855256894083166552088) (lf 63225878437907) (lf 63225878437907)) (node (lf 16711950551) (lf 108858899685446) (lf 16711950551) (lf 16711950551)) (node (lf 8121147495) (lf 936838889694953508) (lf 8121147495) (lf 8121147495))) (node (node (lf 121508719763613) (lf 981891932425502760) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860077) (lf 123156845821996) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053717661) (lf 828739301008605196) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067245757) (lf 909820588183814186) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 8117459203021131530290) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 1080987068958376032) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436383245) (lf 9150566962934502342742) (lf 5436383245) (lf 5436383245)) (node (lf 8121098345) (lf 936830091722620948) (lf 8121098345) (lf 8121098345))) (node (node (lf 3288604689) (lf 3178845) (lf 1044946171204288580) (lf 3288604689)) (node (lf 59927477755949) (lf 963886874261880848) (lf 59927477755949) (lf 59927477755949)) (node (lf 102158438020456222074355730) (lf 122609103093808) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225344864161882050265136) (lf 8560054952304818077732) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12416393367) (lf 107214597963792) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669491) (lf 95667980976156) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961290) (lf 114356457824336) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528306077753) (lf 91264028901414) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221199) (lf 11677319203) (lf 221199) (lf 221199)) (node (lf 516155) (lf 102266258800686) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 7305739392490930634764) (lf 1843297) (lf 1843297)) (node (lf 974943) (lf 945853783786012720) (lf 974943) (lf 974943)))) (node (node (node (lf 204817) (lf 3277107) (lf 936849882932084792) (lf 204817)) (node (lf 3825541157) (lf 1116976278524854288) (lf 3825541157) (lf 3825541157)) (node (lf 131405666967755) (lf 891789698409218060) (lf 131405666967755) (lf 131405666967755)) (node (lf 1117024664621465768) (lf 7305757411287486660628) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 12013756563) (lf 3178857) (lf 134148204101700) (lf 12013756563)) (node (lf 26941189349415) (lf 85772107743256) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995624981) (lf 122608163520572) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 9002812838871671652388) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537361555) (lf 10201096216) (lf 10537361555) (lf 10537361555)) (node (lf 11511308765289750265880) (lf 94569274638376) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029609626) (lf 666609715228344332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531563521933496) (lf 1044926379994939430) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214830105) (lf 13087719478) (lf 2214830105) (lf 2214830105)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 990868890010025996) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 1098981670956531760) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 1098989367538040880) (lf 1106053)) (node (lf 1351717) (lf 963877535123947578) (lf 1351717) (lf 1351717)) (node (lf 860231) (lf 123159932829786) (lf 860231) (lf 860231)) (node (lf 7852630117) (lf 8117513225325939146764) (lf 7852630117) (lf 7852630117))) (node (node (lf 3020005387) (lf 3342663) (lf 909830483788464188) (lf 3020005387)) (node (lf 90068884478223274941366282) (lf 783720896249823248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965263) (lf 81371108990996) (lf 7583965263) (lf 7583965263)) (node (lf 8389500973) (lf 909808495837659156) (lf 8389500973) (lf 8389500973))) (node (node (lf 7822122132367603810436) (lf 3473785) (lf 936859780415881290) (lf 7822122132367603810436)) (node (lf 62125695688745) (lf 6715398552731947221016) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248573974) (lf 7248314431) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664576213) (lf 1098968476817063972) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127663781805736280076) (lf 981891931620196380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399648923) (lf 8855446054063609479208) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 9002749775282748817420) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558125) (lf 801734196724121642) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 106501) (lf 3195173) (lf 828760192534904882) (lf 106501)) (node (lf 56628003282983) (lf 1008922877850550356) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058124478159274122) (lf 9298140911126400680014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577798375) (lf 8560027921910960783380) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154255887) (lf 3227987) (lf 990895279363031100) (lf 3154255887)) (node (lf 26941055131661) (lf 13825064976) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429430990) (lf 122606687125542) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040714415) (lf 747687702660694052) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642899) (lf 3506559) (lf 9003056057440805912656) (lf 14429642899)) (node (lf 133603213598867) (lf 8265123213309972791320) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101239449) (lf 936859779543466058) (lf 15101239449) (lf 15101239449)) (node (lf 7986667575) (lf 8560280132286187012132) (lf 7986667575) (lf 7986667575))) (node (node (lf 121508719730829) (lf 11543085091) (lf 121508719730829) (lf 121508719730829)) (node (lf 1423205656064000028) (lf 9297978762848117375020) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1135030266232520860) (lf 909804095509233676) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105000128700) (lf 93465736675370) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 581639) (lf 3309867) (lf 909824988512075826) (lf 581639)) (node (lf 1384489) (lf 1117024662070427760) (lf 1384489) (lf 1384489)) (node (lf 7315628101) (lf 8855446081551400173658) (lf 7315628101) (lf 7315628101)) (node (lf 108807751488355205487820840) (lf 81371108605972) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1543675923) (lf 3375457) (lf 990906273405468740) (lf 1543675923)) (node (lf 59926403915789) (lf 1135023662652096528) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605361361107) (lf 14966161456) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192074449) (lf 828752495148138532) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416458905) (lf 117660831105040) (lf 12416458905) (lf 12416458905)) (node (lf 135801968320663) (lf 116558702215196) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139091) (lf 115455969452114) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872496543863466164280) (lf 1044926379994775590) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319067) (lf 878301994572759086) (lf 1319067) (lf 1319067)) (node (lf 12617973920) (lf 123156980039726) (lf 12617973920) (lf 12617973920)) (node (lf 106390194929471084095471648) (lf 8560117989505461846028) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 101159633616944) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1138699) (lf 3424567) (lf 101162318069816) (lf 1138699)) (node (lf 7046897705) (lf 10469212176) (lf 7046897705) (lf 7046897705)) (node (lf 131405666967695) (lf 990868890211549196) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742795) (lf 846758101054357524) (lf 7315742795) (lf 7315742795))) (node (node (lf 1220629) (lf 3285391) (lf 909835983628353606) (lf 1220629)) (node (lf 91277957943850287122169870) (lf 9297861658262689251352) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045637) (lf 990895278490615868) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 7674674287159932289060) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550627475) (lf 963859940656201752) (lf 12550627475) (lf 12550627475)) (node (lf 16711622839) (lf 8855220874082240544808) (lf 16711622839) (lf 16711622839)) (node (lf 6510321755) (lf 7748299120674179547148) (lf 6510321755) (lf 6510321755)) (node (lf 8389615675) (lf 8560226090190170095654) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509830169) (lf 14228676692) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 116560715481146) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 7674737324360576057356) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 115454224400432) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 114356457701424) (lf 1597573)) (node (lf 10773348921001831055364) (lf 1135014320964337722) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1477237857751449668) (lf 138553498501216) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 7852564517) (lf 990868891083964428) (lf 7852564517) (lf 7852564517))) (node (node (lf 3020038157) (lf 3162443) (lf 1044938474622844988) (lf 3020038157)) (node (lf 129204361732267) (lf 927836086473162768) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843434513) (lf 891802892548751396) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211023) (lf 936830093601931284) (lf 7584211023) (lf 7584211023))) (node (node (lf 954848893111279748) (lf 3219847) (lf 9002956974950468698186) (lf 954848893111279748)) (node (lf 62125695672337) (lf 113259898847256) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577650887) (lf 134155384815684) (lf 16577650887) (lf 16577650887)) (node (lf 9298276040563618513108) (lf 8117459195324550135844) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121506572230805) (lf 878296496611885096) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001260109995) (lf 9150368781461153497132) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218715) (lf 7674593209172499939340) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329235005) (lf 828755797172748330) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 909824986230325298) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 1080981571400237142) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738821) (lf 8855401042256591503444) (lf 6241738821) (lf 6241738821)) (node (lf 16040911015) (lf 747678906567671828) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222795) (lf 3424597) (lf 945864778902454340) (lf 11745222795)) (node (lf 59926403964965) (lf 15033171984) (lf 59926403964965) (lf 59926403964965)) (node (lf 131956429430990) (lf 93464864260138) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856946225) (lf 747687705345048612) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7896026202252887867526) (lf 107213658325008) (lf 1098993765584830546) (lf 7896026202252887867526)) (node (lf 1089973376418857106) (lf 9298167903037351002136) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123159665344664) (lf 1044946171204460618) (lf 123159665344664) (lf 123159665344664)) (node (lf 16712130743) (lf 9003056033251550101540) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414157133615939724) (lf 878301994438541356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399599773) (lf 8265123224305089069100) (lf 103916399599773) (lf 103916399599773)) (node (lf 794719) (lf 1044912086343614476) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 891806191956049962) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208417415) (lf 3506479) (lf 945853785531105330) (lf 11208417415)) (node (lf 31339370061863) (lf 774702701744422928) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249052440094292082700) (lf 9298240000213807661152) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 136905372803301) (lf 828743699860488212) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3422773267) (lf 3490145) (lf 990907372917112900) (lf 3422773267)) (node (lf 103915460059277) (lf 1135024762163740688) (lf 103915460059277) (lf 103915460059277)) (node (lf 8929206034056162730178) (lf 1004418177570586674) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507124957392) (lf 909817289648767012) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1946378251) (lf 131952334995472) (lf 1946378251) (lf 1946378251)) (node (lf 1107986675685179542) (lf 131951865233436) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003542139035) (lf 120953527591004) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130805) (lf 8560090982201348735014) (lf 16712130805) (lf 16712130805))) (node (node (lf 1269911) (lf 981891932828155950) (lf 1269911) (lf 1269911)) (node (lf 1507488) (lf 8855419035764380090414) (lf 1507488) (lf 1507488)) (node (lf 123709890896033) (lf 7453331359479384997900) (lf 123709890896033) (lf 123709890896033)) (node (lf 2023647) (lf 990893079265738800) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9597722763) (lf 3277113) (lf 8117477220718175928376) (lf 9597722763)) (node (lf 128105521160359) (lf 1008892084880637968) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532684431) (lf 122604942622732) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943787) (lf 945837291111743508) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182728842672787832836) (lf 3482023) (lf 8117513257211776352326) (lf 10182728842672787832836)) (node (lf 131403384971431) (lf 7600815246673852039192) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879316) (lf 122608834625604) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16309182643) (lf 7305757420083579682852) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698373275) (lf 1080971123154092056) (lf 14698373275) (lf 14698373275)) (node (lf 12416524441) (lf 116559507521576) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605909) (lf 6125057699778824273932) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 990883184735125542) (lf 16980599027) (lf 16980599027))) (node (node (lf 15100813469) (lf 16107044899) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 131953878499386) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 891789699281633292) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 134148203774000) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 115455969345584) (lf 1597575)) (node (lf 125905424130181) (lf 1008919577168183374) (lf 125905424130181) (lf 125905424130181)) (node (lf 6107521035) (lf 9150666024534118629430) (lf 6107521035) (lf 6107521035)) (node (lf 16443547813) (lf 1098955282677858316) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907278172292) (lf 3359055) (lf 8560181066288524214332) (lf 774704907278172292)) (node (lf 6862972516324592599178) (lf 1080958476085461008) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7584096337) (lf 990882084351082532) (lf 7584096337) (lf 7584096337)) (node (lf 16175194347) (lf 990873289130475540) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691192343) (lf 3441021) (lf 1098989367538319434) (lf 3691192343)) (node (lf 91882494582086001678942224) (lf 123155503644696) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798001593970114710) (lf 945864779774967878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980628) (lf 8117477209723059650596) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88521223348365) (lf 11274838056) (lf 88521223348365) (lf 88521223348365)) (node (lf 1126003273486385306) (lf 113261241024556) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103053766813) (lf 6936741460621285212172) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 7674692304856976687146) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 1044932977064706098) (lf 4630683653)) (node (lf 100616656707719) (lf 1080983770423492698) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241738765) (lf 8855446078252865290324) (lf 6241738765) (lf 6241738765)) (node (lf 9076870068535266164902) (lf 801722100888240148) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892968591) (lf 3359067) (lf 1098987168514752580) (lf 13892968591)) (node (lf 33538393350181) (lf 963870381587218448) (lf 33538393350181) (lf 33538393350181)) (node (lf 102158438020456222141603906) (lf 122606955888682) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129722499121) (lf 765702101170208804) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3825410069) (lf 286736) (lf 3825410069) (lf 3825410069)) (node (lf 31339772796951) (lf 94568469331996) (lf 31339772796951) (lf 31339772796951)) (node (lf 136354475966616) (lf 1098989367538212938) (lf 136354475966616) (lf 136354475966616)) (node (lf 16577781943) (lf 8560054953404329705510) (lf 16577781943) (lf 16577781943))) (node (node (lf 270359) (lf 981891932693938220) (lf 270359) (lf 270359)) (node (lf 16980091053) (lf 9150666019036560490540) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 801717706734059532) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 9003001993354556440618) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1677860871) (lf 3244337) (lf 9003056040948131495986) (lf 1677860871)) (node (lf 7046766631) (lf 963853888912556048) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139655) (lf 122604942131212) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621465828) (lf 8117396136133673811988) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12013707411) (lf 3228003) (lf 120953527566404) (lf 12013707411)) (node (lf 103365704237196) (lf 1135026961187029008) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929206034056095482002) (lf 122607895085112) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 1044925280483147812) (lf 7852679251) (lf 7852679251))) (node (node (lf 3959644171) (lf 774708756306296856) (lf 3959644171) (lf 3959644171)) (node (lf 66524279136297) (lf 8265105201110486532124) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407790235) (lf 127558314983528) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712114409) (lf 828753598149492774) (lf 16712114409) (lf 16712114409))) (node (node (lf 1826967) (lf 1135014320159031342) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 113261912113206) (lf 614467) (lf 614467)) (node (lf 942181) (lf 891789696731480076) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 936852081955274800) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11476787339) (lf 3522875) (lf 936849884811231288) (lf 11476787339)) (node (lf 127554691580068) (lf 774711497837576208) (lf 127554691580068) (lf 127554691580068)) (node (lf 8781650092566125265038) (lf 891794096455729172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1126030764498567338) (lf 1098959680724041748) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10182981046451145187332) (lf 3277173) (lf 990900776921169990) (lf 10182981046451145187332)) (node (lf 130853629149350) (lf 9297915701458217795608) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510330785941) (lf 114355585286212) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867093) (lf 846766897147379748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 18143888187405) (lf 10940022812) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 131952670539816) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 6936714439023520940044) (lf 6510321749) (lf 6510321749)) (node (lf 16846315739) (lf 828755793683021866) (lf 16846315739) (lf 16846315739))) (node (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (node (lf 963883583311200390) (lf 123159127523406) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990819) (lf 8117477196528920117260) (lf 1990819) (lf 1990819)) (node (lf 3162383) (lf 1044943972181000240) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 990902974870536240) (lf 155655)) (node (lf 1368227) (lf 1008913531129298998) (lf 1368227) (lf 1368227)) (node (lf 7047012421) (lf 138552693194836) (lf 7047012421) (lf 7047012421)) (node (lf 7852597349) (lf 8560226075896518934540) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3162439) (lf 1044936275868319800) (lf 1155085)) (node (lf 32438747504683) (lf 1008898681950502928) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965263) (lf 990873288258060308) (lf 7583965263) (lf 7583965263)) (node (lf 68727060930605) (lf 9002902902068126203924) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108257235077) (lf 3408249) (lf 7748569370736682729546) (lf 117108257235077)) (node (lf 26941189365777) (lf 8855211858086892765208) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098999269653364884) (lf 122610311200836) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936103172250566740) (lf 990882084149559332) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 85835946946058649289785356) (lf 927848736091652124) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 94905178124558541550600218) (lf 8265069178910537269288) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 8117306059743079727116) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 990885382684278826) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597587) (lf 3490079) (lf 127550597431344) (lf 1597587)) (node (lf 1026915284114751620) (lf 981901280086278228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 8265105228598277226574) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449927719) (lf 7305649324896429572116) (lf 7449927719) (lf 7449927719))) (node (node (lf 94568470126724) (lf 3539279) (lf 936852083834486844) (lf 94568470126724)) (node (lf 1417261) (lf 1116988373152940048) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 801731999512805414) (lf 7583965201) (lf 7583965201)) (node (lf 16040943791) (lf 747687701318516772) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282175639) (lf 3383707) (lf 8560280156475442823248) (lf 12282175639)) (node (lf 11289920813158002606098) (lf 8043708241229526974488) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101255833) (lf 122608834936902) (lf 15101255833) (lf 15101255833)) (node (lf 8121147479) (lf 9002947946860493013028) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386137229) (lf 1008913530189774888) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860061) (lf 131952938975276) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520916) (lf 846753699786522636) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067049149) (lf 936842186350690346) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1105927) (lf 3195179) (lf 8560181060790966075442) (lf 1105927)) (node (lf 8486285992611741450374) (lf 1117015865977405536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315628113) (lf 8855446079352376918102) (lf 7315628113) (lf 7315628113)) (node (lf 66528037642281) (lf 945837291111579668) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5436219409) (lf 3293533) (lf 111057922768964) (lf 5436219409)) (node (lf 59926672416781) (lf 981901273039798288) (lf 59926672416781) (lf 59926672416781)) (node (lf 120410953392339) (lf 114355585286192) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991998988336) (lf 765702103854563364) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 101715631349909) (lf 107214866432016) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107859607) (lf 100066027552796) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1098992666073096272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515496) (lf 936839987327270950) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 778267) (lf 11678277678) (lf 778267) (lf 778267)) (node (lf 516151) (lf 113261375242286) (lf 516151) (lf 516151)) (node (lf 12987084341976450695248) (lf 7453313345080875483148) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 909407) (lf 1044932977064558640) (lf 909407) (lf 909407)))) (node (node (node (lf 335889) (lf 3309875) (lf 945857082321043512) (lf 335889)) (node (lf 7046766629) (lf 1134990677302771728) (lf 7046766629) (lf 7046766629)) (node (lf 114912858300559) (lf 1004411577950584844) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117024664621449384) (lf 7453331363877431509012) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 14161240211) (lf 3178861) (lf 7674755370644922777670) (lf 14161240211)) (node (lf 61026184060971) (lf 7822122132363240767512) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327135158341) (lf 891816086688284732) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 6936804524210208047140) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537361547) (lf 13087473688) (lf 10537361547) (lf 10537361547)) (node (lf 1405189058262794264) (lf 8855211866882985787432) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9224371956382669815962) (lf 7305577262904345001996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 91266713419814) (lf 2056315) (lf 2056315))) (node (node (lf 2214830097) (lf 12483584058) (lf 2214830097) (lf 2214830097)) (node (lf 696389) (lf 131953610063926) (lf 696389) (lf 696389)) (node (lf 1925349) (lf 1044912086343778316) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 108856349327408) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 945870276460675120) (lf 1138821)) (node (lf 10773096719422698307588) (lf 981891933633462330) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 663621) (lf 131956025983066) (lf 663621) (lf 663621)) (node (lf 7315693637) (lf 945832894810177548) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944059559941) (lf 3375433) (lf 936852081955340348) (lf 15944059559941)) (node (lf 90068884532266470469812234) (lf 11543085072) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465169) (lf 122605479493652) (lf 5436465169) (lf 5436465169)) (node (lf 110016824881924623630630956) (lf 9002920916466635718676) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954848893111279762) (lf 3506553) (lf 9002947967751213940810) (lf 954848893111279762)) (node (lf 62125695688721) (lf 8264925054926368129048) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430134471) (lf 7248535620) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028069) (lf 7453376408669798318116) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663780156267462668) (lf 1008913529384468508) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138001394393267) (lf 9298239969427482083368) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 6272640659568023879692) (lf 8389369885) (lf 8389369885)) (node (lf 70926889492541) (lf 801734199408476202) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 172037) (lf 3227941) (lf 846774593728774194) (lf 172037)) (node (lf 56628540203047) (lf 1080980471888609364) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436432453) (lf 8855446074954330406990) (lf 5436432453) (lf 5436432453)) (node (lf 15638257863) (lf 738671709997269012) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301739535) (lf 3277139) (lf 1044938474891575356) (lf 5301739535)) (node (lf 59926672416811) (lf 14227767312) (lf 59926672416811) (lf 59926672416811)) (node (lf 15034097870) (lf 1044926379995160614) (lf 15034097870) (lf 15034097870)) (node (lf 8855513644349823500462) (lf 7674593222366639472676) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282159239) (lf 3539327) (lf 1098992666073202768) (lf 12282159239)) (node (lf 837769598262853778) (lf 8855419023669752184856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711852185) (lf 945866978798223434) (lf 16711852185) (lf 16711852185)) (node (lf 16712130803) (lf 990882085223497764) (lf 16712130803) (lf 16712130803))) (node (node (lf 6936696433977169445004) (lf 11544059948) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107373) (lf 8855274919476792344620) (lf 12685107373) (lf 12685107373)) (node (lf 1135028616763703452) (lf 936825693676109836) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1139548161054572732) (lf 1098971775351947306) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4765048839) (lf 3326251) (lf 9002920932959310135346) (lf 4765048839)) (node (lf 26940786663461) (lf 1135043458626453624) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241689613) (lf 9298167939321234718810) (lf 6241689613) (lf 6241689613)) (node (lf 136905372803303) (lf 1098959680723877908) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812111379) (lf 3408225) (lf 1044949469739221060) (lf 1812111379)) (node (lf 59927477723149) (lf 981902372551442448) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361377491) (lf 97862910771250) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124957392) (lf 846766893926055972) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 828750302635278484) (lf 119859854393360) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 828762948696850582) (lf 117658213859356) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733439131) (lf 122609640243282) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259417144) (lf 91266713255974) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1319063) (lf 878304193596047406) (lf 1319063) (lf 1319063)) (node (lf 1540280) (lf 131953073193006) (lf 1540280) (lf 1540280)) (node (lf 12987084341976450596896) (lf 828739304498331660) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 891813885987192880) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2885787659) (lf 3506487) (lf 1098979471933341752) (lf 2885787659)) (node (lf 89464347826477860678582308) (lf 954848888546885648) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 131405532717255) (lf 1004423672578670604) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315742763) (lf 891794094777991188) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944596496403) (lf 3375473) (lf 9002920943954426413126) (lf 15944596496403)) (node (lf 91277957943850287122137102) (lf 6346436649659320827928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995510293) (lf 103361341546556) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 8560118002699601379364) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698111123) (lf 963877532842246168) (lf 14698111123) (lf 14698111123)) (node (lf 101717107875993) (lf 100066832859176) (lf 101717107875993) (lf 101717107875993)) (node (lf 68725987057755) (lf 8559955859918876213260) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255332411) (lf 9002947947960004640806) (lf 8255332411) (lf 8255332411))) (node (node (lf 6509830161) (lf 14362894422) (lf 6509830161) (lf 6509830161)) (node (lf 5839118407) (lf 117660227125306) (lf 5839118407) (lf 5839118407)) (node (lf 1925351) (lf 7748524300655548481548) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 120952453627952) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 1098992666072973360) (lf 1138823)) (node (lf 10773348923200854310916) (lf 954876383787122766) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 138554572243056) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 9003001976861882023948) (lf 6778560549) (lf 6778560549))) (node (node (lf 3020136461) (lf 3244363) (lf 103361341325372) (lf 3020136461)) (node (lf 129205167038635) (lf 954857684640038928) (lf 129205167038635) (lf 129205167038635)) (node (lf 794705) (lf 1004411579561197604) (lf 794705) (lf 794705)) (node (lf 7584210991) (lf 9002947938064399990804) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 3375485) (lf 8560280153176907939914) (lf 1237015)) (node (lf 62125695639569) (lf 116558433779736) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430036119) (lf 909835982755938374) (lf 14430036119) (lf 14430036119)) (node (lf 1135043461982863588) (lf 8560181053094384680996) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 103914386186381) (lf 878297596123529256) (lf 103914386186381) (lf 103914386186381)) (node (lf 846779546229620890) (lf 9297942734051098345516) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890977949) (lf 8560036924712169029644) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 9002839863767970807850) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 936846584397201458) (lf 2483134469)) (node (lf 100617059377319) (lf 1135024766928781398) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315480645) (lf 8265123246295321624660) (lf 7315480645) (lf 7315480645)) (node (lf 16577781959) (lf 8560036929110215540756) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892706443) (lf 3359063) (lf 990900775847247940) (lf 13892706443)) (node (lf 33538124898317) (lf 16107044880) (lf 33538124898317) (lf 33538124898317)) (node (lf 16107962577) (lf 122606955561002) (lf 16107962577) (lf 16107962577)) (node (lf 70926084186217) (lf 9002758795676143108132) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1253401) (lf 94560953065488) (lf 1044956067077619804) (lf 1253401)) (node (lf 8929061901273685835922) (lf 9150666008041444212760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1117015867253227672) (lf 1044957722653294666) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16577880279) (lf 1098968476817391652) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117414155484147122316) (lf 878304193461829676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021037) (lf 9298140892434703007788) (lf 139100906021037) (lf 139100906021037)) (node (lf 778331) (lf 76973062094860) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 909820590465564714) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355901063) (lf 3522863) (lf 9002956961756329164850) (lf 13355901063)) (node (lf 3288670247) (lf 10200743952) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688330010636) (lf 1004384090159480844) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 132506789388457) (lf 7305739396888977145876) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5570453523) (lf 3514795) (lf 115455969345604) (lf 5570453523)) (node (lf 103915460010125) (lf 1008926169741606928) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043744303020015894674) (lf 1044932977064927282) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175136976) (lf 936838887815643172) (lf 16175136976) (lf 16175136976))) (node (node (lf 3959660571) (lf 131954482479120) (lf 3959660571) (lf 3959660571)) (node (lf 1107986125593821334) (lf 138548935098396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003407855819) (lf 122610311331932) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554745) (lf 9002812839971183280166) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269903) (lf 1008913530592428078) (lf 1269903) (lf 1269903)) (node (lf 1597507) (lf 9298140893534214635566) (lf 1597507) (lf 1597507)) (node (lf 15101206689) (lf 7674692288364302270476) (lf 15101206689) (lf 15101206689)) (node (lf 1958111) (lf 1044936275599491120) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10403029131) (lf 3359035) (lf 909828287046959160) (lf 10403029131)) (node (lf 128105521160357) (lf 1080949679992307728) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297862) (lf 1099000914021089292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250187) (lf 990873288056537108) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182981046451145187346) (lf 3506545) (lf 945864780647383110) (lf 10182981046451145187346)) (node (lf 131403384971407) (lf 7822176175558769311768) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832804051) (lf 111057050353732) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056519836713138) (lf 7453331372673524531236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8043618171440365453450) (lf 1135014318682636312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622825) (lf 117659019165736) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 6272631652368769122316) (lf 8389369947) (lf 8389369947)) (node (lf 16980599019) (lf 9003001991155533185062) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319065) (lf 16107044931) (lf 1319065) (lf 1319065)) (node (lf 127008023109831) (lf 138550948364346) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990891) (lf 9002902897670079692812) (lf 1990891) (lf 1990891)) (node (lf 3383707) (lf 936857579513495600) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 1098993765584617520) (lf 1204363)) (node (lf 774711505958748292) (lf 1008919579315667022) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99740291233317385788735498) (lf 8265123232001670463546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 134155989721252) (lf 6125057704176870785044) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 85771370446980) (lf 3408207) (lf 891816087560699964) (lf 85771370446980)) (node (lf 8633913991695816810658) (lf 1116987273641295888) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 6510223377) (lf 1044925280483532836) (lf 6510223377) (lf 6510223377)) (node (lf 16175194343) (lf 9003001981259928535060) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838675991) (lf 3473789) (lf 8117513262709334491216) (lf 5838675991)) (node (lf 11216124826914660876304) (lf 131951596797976) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101255893) (lf 1004418178912763974) (lf 15101255893) (lf 15101255893)) (node (lf 1135043461982748884) (lf 909817291930681380) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 121506840682645) (lf 13087604776) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126002723126591642) (lf 116559775957036) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103322218709) (lf 765688907030675468) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672121417788) (lf 8560136020396645777450) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 97863783186482) (lf 4630814725)) (node (lf 100617059360903) (lf 1135026965952036954) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315480589) (lf 9298167936022699835476) (lf 7315480589) (lf 7315480589)) (node (lf 1908841) (lf 846758097833033748) (lf 1908841) (lf 1908841))) (node (node (lf 927837190347636870) (lf 3391835) (lf 936859778536783940) (lf 927837190347636870)) (node (lf 26941055082509) (lf 963883575726948368) (lf 26941055082509) (lf 26941055082509)) (node (lf 102157552558725185994768402) (lf 6375899184) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129454063665) (lf 7305676355290286866468) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330428900450345598996) (lf 1335312) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123407855638) (lf 8264916049926136627228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 945870277333106768) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 801731996492890150) (lf 16577650871) (lf 16577650871))) (node (node (lf 270351) (lf 1008900885470511148) (lf 270351) (lf 270351)) (node (lf 16980091037) (lf 9298239971626505338924) (lf 16980091037) (lf 16980091037)) (node (lf 1827035) (lf 9002812825677532119052) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 1044928579286925354) (lf 1007727) (lf 1007727)))) (node (node (node (lf 335879) (lf 3326257) (lf 1098976173398786098) (lf 335879)) (node (lf 31339370061861) (lf 981868287690473488) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929465358) (lf 1004406080392364044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063144) (lf 828743702544842772) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161191059) (lf 3260771) (lf 1098999263142838340) (lf 14161191059)) (node (lf 846771849111306380) (lf 1080987063388209168) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 1004411580903374904) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 90167201628196) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107127819) (lf 878296495538143256) (lf 6107127819) (lf 6107127819)) (node (lf 66524279136281) (lf 9298140883638609985564) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 134148204101727) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 8560136018197622521894) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1826959) (lf 12214255651) (lf 1826959) (lf 1826959)) (node (lf 680003) (lf 116560447045686) (lf 680003) (lf 680003)) (node (lf 942183) (lf 909804095509397516) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 990895278289027120) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13624270987) (lf 3277117) (lf 8117513249515194957880) (lf 13624270987)) (node (lf 1044936279962468516) (lf 783718697226534928) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781650092016033906830) (lf 1004411578487455764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194667) (lf 7453376399873705295892) (lf 7584194667) (lf 7584194667))) (node (node (lf 86321931657363) (lf 3309941) (lf 9003002008747719229510) (lf 86321931657363)) (node (lf 130853629149326) (lf 6420241640352802766872) (lf 130853629149326) (lf 130853629149326)) (node (lf 16443482325) (lf 122609505796164) (lf 16443482325) (lf 16443482325)) (node (lf 13724936103172250681444) (lf 891802890871013412) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 33537050976269) (lf 10469531676) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064487979) (lf 136350717116456) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 738667309266403340) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 846770192460939306) (lf 16846315707) (lf 16846315707))) (node (node (lf 319523) (lf 878304194132918326) (lf 319523) (lf 319523)) (node (lf 1035941177349128326) (lf 131955220676686) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1597603) (lf 909804097791148044) (lf 1597603) (lf 1597603)) (node (lf 3375377) (lf 108858899480624) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155659) (lf 3293461) (lf 1044946171204288560) (lf 155659)) (node (lf 1400995) (lf 1135014320695902262) (lf 1400995) (lf 1400995)) (node (lf 581701) (lf 123159664394326) (lf 581701) (lf 581701)) (node (lf 7047258181) (lf 936825695555420172) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944059559947) (lf 3211591) (lf 1098979471933669432) (lf 15944059559947)) (node (lf 58827831861259) (lf 1080956277062172688) (lf 58827831861259) (lf 58827831861259)) (node (lf 5436465169) (lf 1004423673115541524) (lf 5436465169) (lf 5436465169)) (node (lf 7584194605) (lf 7748542319452104507412) (lf 7584194605) (lf 7584194605))) (node (node (lf 117108525670533) (lf 3424633) (lf 8117504252211544850506) (lf 117108525670533)) (node (lf 62125695688749) (lf 9297933715856727310360) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 127550328922180) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 1044925280483311652) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85837127537679366701088780) (lf 954870333855924252) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 94905178124557991190806554) (lf 8855364989270316662824) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369941) (lf 8560027917512914272268) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 1044928579018031146) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 1099005860212703280) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1008922871206674467) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 8265123242996786741326) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 6912794663) (lf 7748371182666264117268) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3162451) (lf 945859283089244220) (lf 1171471)) (node (lf 26941055131685) (lf 12214255632) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192721) (lf 846767995786592294) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 6789149506826970382372) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429659287) (lf 3408255) (lf 990906274479308880) (lf 14429659287)) (node (lf 11289920815357025861650) (lf 9298113859841822457880) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711868569) (lf 1098987168514957382) (lf 16711868569) (lf 16711868569)) (node (lf 8121147447) (lf 8117513238520078680100) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572181645) (lf 1135014319756378152) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570745373) (lf 138550008840236) (lf 68723570745373) (lf 68723570745373)) (node (lf 1008927827197329564) (lf 76970377740300) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104664395965) (lf 990885382684442666) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 122887) (lf 3244331) (lf 891810590002561074) (lf 122887)) (node (lf 8486322021408760414342) (lf 1135030262339436640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241787917) (lf 9298167937122211463254) (lf 6241787917) (lf 6241787917)) (node (lf 7584161833) (lf 990873288056373268) (lf 7584161833) (lf 7584161833))) (node (node (lf 82209907429036952849072140) (lf 3342685) (lf 1098989367538040900) (lf 82209907429036952849072140)) (node (lf 33538124849165) (lf 1008922871206674448) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605092925651) (lf 122610311200816) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991730552880) (lf 9002776810074652622884) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10805780629) (lf 113260637044752) (lf 10805780629) (lf 10805780629)) (node (lf 135802102669479) (lf 102265050841116) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 990907373118521426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943288) (lf 945847186716229670) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 778263) (lf 11677491246) (lf 778263) (lf 778263)) (node (lf 516143) (lf 116559910174766) (lf 516143) (lf 516143)) (node (lf 12986944728738600452128) (lf 7674674273965792755724) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 909375) (lf 1098976173398310960) (lf 909375) (lf 909375)))) (node (node (node (lf 335897) (lf 3326259) (lf 990893079265837112) (lf 335897)) (node (lf 3825606697) (lf 756690501989793808) (lf 3825606697) (lf 3825606697)) (node (lf 131405666967751) (lf 909804096918732812) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925227) (lf 7674692292762348781588) (lf 1925227) (lf 1925227))) (node (node (lf 14161436819) (lf 3244397) (lf 7748542346939895201862) (lf 14161436819)) (node (lf 26941189316623) (lf 8043483061248158040088) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734814781461) (lf 909830485197799484) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 828752495953510436) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550643867) (lf 878304192119652376) (lf 12550643867) (lf 12550643867)) (node (lf 12416639145) (lf 9297933724652820332584) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 7453151215494289850380) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 1098969576328691750) (lf 8389615723) (lf 8389615723))) (node (node (lf 6509830173) (lf 13087752250) (lf 6509830173) (lf 6509830173)) (node (lf 6778691653) (lf 138550679928886) (lf 6778691653) (lf 6778691653)) (node (lf 1990885) (lf 76973062258700) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 111055641018416) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 990906273405468720) (lf 1204357)) (node (lf 10773348923201055662114) (lf 1008913531397734458) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 860229) (lf 138553095848026) (lf 860229) (lf 860229)) (node (lf 7315693605) (lf 9002956940865608237068) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957921293) (lf 3424585) (lf 945859281344299068) (lf 24740957921293)) (node (lf 102816082665643) (lf 819749693805658128) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192783) (lf 90166329376804) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 8117504222524730900500) (lf 1957999) (lf 1957999))) (node (node (lf 954846693886673028) (lf 3539321) (lf 8117513259410799607882) (lf 954846693886673028)) (node (lf 26941055115281) (lf 100065759117336) (lf 26941055115281) (lf 26941055115281)) (node (lf 16577650899) (lf 14966161476) (lf 16577650899) (lf 16577650899)) (node (lf 136905641205973) (lf 7674737337554715590692) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85837127663781805736230924) (lf 1080971123422527516) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399583387) (lf 95669054717996) (lf 103916399583387) (lf 103916399583387)) (node (lf 105181121531399715726983196) (lf 747674507178983436) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727329366109) (lf 9002812842170206535722) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 303109) (lf 3260709) (lf 9002857882564526833714) (lf 303109)) (node (lf 88858040197222780681601030) (lf 1135023667417153620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315529803) (lf 9298167932724164952142) (lf 7315529803) (lf 7315529803)) (node (lf 15638257831) (lf 9002749779680795328532) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301985295) (lf 3293523) (lf 909835981346619460) (lf 5301985295)) (node (lf 33538124898341) (lf 14362001424) (lf 33538124898341) (lf 33538124898341)) (node (lf 16107839694) (lf 1044957720237375526) (lf 16107839694) (lf 16107839694)) (node (lf 1974385) (lf 8117315080136474017828) (lf 1974385) (lf 1974385))) (node (node (lf 14429642887) (lf 107212584452112) (lf 990907373990936658) (lf 14429642887)) (node (lf 1089973376620322978) (lf 9298140881439586730008) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16711950489) (lf 990902975072010314) (lf 16711950489) (lf 16711950489)) (node (lf 16712130791) (lf 9003001990056021557284) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117288054694580748428) (lf 11543273516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 8043708252224643252268) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232471708) (lf 945832893065068556) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104999932092) (lf 8117459198623085019178) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 936846586276347954) (lf 11208351879)) (node (lf 31338833174565) (lf 702645106632753168) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315431437) (lf 9150666044325327929434) (lf 7315431437) (lf 7315431437)) (node (lf 132506789404841) (lf 801722102096216084) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3422724115) (lf 3440993) (lf 114356457701444) (lf 3422724115)) (node (lf 103915460059301) (lf 1008923970718318608) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410953375891) (lf 122607492431922) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175186152) (lf 90164517273636) (lf 16175186152) (lf 16175186152))) (node (node (lf 1269787) (lf 123156241842192) (lf 1269787) (lf 1269787)) (node (lf 1107986675685277862) (lf 119857237147676) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003542139083) (lf 1044956066809110620) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710125199416) (lf 1098969576328527910) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1319055) (lf 927848737299611694) (lf 1319055) (lf 1319055)) (node (lf 12617973920) (lf 138550143057966) (lf 12617973920) (lf 12617973920)) (node (lf 15101305041) (lf 9002839847275296391180) (lf 15101305041) (lf 15101305041)) (node (lf 2056415) (lf 909828284765110320) (lf 2056415) (lf 2056415)))) (node (node (node (lf 5033385995) (lf 3522871) (lf 891813888537444408) (lf 5033385995)) (node (lf 101716168335525) (lf 963856087935844368) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813078204559) (lf 1044957718492545036) (lf 113813078204559) (lf 113813078204559)) (node (lf 7181262891) (lf 909808493555908628) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944596496389) (lf 3441009) (lf 8560226107782356140102) (lf 15944596496389)) (node (lf 91277957943849737030778894) (lf 6420223625954293252120) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045589) (lf 122608163848252) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 828752498637864996) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550627467) (lf 981891931351760920) (lf 12550627467) (lf 12550627467)) (node (lf 136901614297257) (lf 102265856147496) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555816989) (lf 666609717912698892) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255266875) (lf 8117513239619590307878) (lf 8255266875) (lf 8255266875))) (node (node (lf 10805813401) (lf 14631329882) (lf 10805813401) (lf 10805813401)) (node (lf 6912860231) (lf 119859250413626) (lf 6912860231) (lf 6912860231)) (node (lf 1990887) (lf 8117459182130410602508) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 127550328700976) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 990907372917112880) (lf 1204359)) (node (lf 95119098552453) (lf 963883583041880142) (lf 95119098552453) (lf 95119098552453)) (node (lf 6107553867) (lf 7600896327959819272246) (lf 6107553867) (lf 6107553867)) (node (lf 16443580645) (lf 1044912086612508684) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 3375437) (lf 1098981670956597308) (lf 95118293049483)) (node (lf 129204227498123) (lf 981879282806915088) (lf 129204227498123) (lf 129204227498123)) (node (lf 925777) (lf 909817291058266148) (lf 925777) (lf 925777)) (node (lf 7449927759) (lf 8117513229723985657876) (lf 7449927759) (lf 7449927759))) (node (node (lf 1677910035) (lf 3391869) (lf 990902975944425546) (lf 1677910035)) (node (lf 11215841098488869093392) (lf 117657945423896) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577650839) (lf 1004413780866187334) (lf 16577650839) (lf 16577650839)) (node (lf 1135043461982863572) (lf 891802893421166628) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 121506572230797) (lf 11274616867) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126003273486450858) (lf 100067101294636) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103053766869) (lf 765688905688498188) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658419804) (lf 846770192997908522) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 945853783786160178) (lf 4630618117)) (node (lf 96218610196615) (lf 1008926169741606947) (lf 96218610196615) (lf 96218610196615)) (node (lf 5033730061) (lf 8855419056655101018196) (lf 5033730061) (lf 5033730061)) (node (lf 16577781927) (lf 765693305077186580) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 3408215) (lf 1044943972181000260) (lf 11745222791)) (node (lf 59927477723179) (lf 16643981328) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 1044928579018416170) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 765702099828031524) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1677910037) (lf 107213926793232) (lf 9003056064037875679324) (lf 1677910037)) (node (lf 1499191) (lf 6346436651858344083484) (lf 1499191) (lf 1499191)) (node (lf 136353804877976) (lf 111057922941002) (lf 136353804877976) (lf 136353804877976)) (node (lf 16577880247) (lf 765703199339659302) (lf 16577880247) (lf 16577880247))) (node (node (lf 8117414157133615890572) (lf 954870334929666092) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 8855446056262632734764) (lf 139100906021021) (lf 139100906021021)) (node (lf 778327) (lf 1098955282677366796) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 936842188229836842) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13356032135) (lf 3178801) (lf 990889781804892210) (lf 13356032135)) (node (lf 57727649128487) (lf 819738698689216528) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802430476) (lf 1004393985764278284) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 136904835899561) (lf 7453313349478921994260) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3539297) (lf 1098993765584617540) (lf 10134659219)) (node (lf 103365704237220) (lf 1080983764853276688) (lf 103365704237220) (lf 103365704237220)) (node (lf 8929188018558074372242) (lf 122607492759602) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 945846087204601892) (lf 1990771) (lf 1990771))) (node (node (lf 6107144219) (lf 878287699444989976) (lf 6107144219) (lf 6107144219)) (node (lf 1515577) (lf 8043708243428550230044) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 1098999263142862940) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130793) (lf 828753595465138214) (lf 16712130793) (lf 16712130793))) (node (node (lf 1826971) (lf 1080971124630487086) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 8855446057362144362542) (lf 565315) (lf 565315)) (node (lf 1013431976714698912) (lf 8560136003903971360780) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 137455464202462) (lf 101162317971504) (lf 137455464202462) (lf 137455464202462)))) (node (node (node (lf 11476770955) (lf 3391803) (lf 8117504242315940200504) (lf 11476770955)) (node (lf 101166412513444) (lf 1116978477548142608) (lf 101166412513444) (lf 101166412513444)) (node (lf 8191291231262545068174) (lf 81370236354580) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250155) (lf 1044916484390289428) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981044251920580612) (lf 3539313) (lf 9002956972751445442630) (lf 10182981044251920580612)) (node (lf 131403384938639) (lf 8264898033328603856920) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416787) (lf 122609103093828) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 7674692301558441803812) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 878297595318222876) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 119858042454056) (lf 16711622809) (lf 16711622809)) (node (lf 6241869853) (lf 738667307924226060) (lf 6241869853) (lf 6241869853)) (node (lf 16980599003) (lf 1044926380263669798) (lf 16980599003) (lf 16980599003))) (node (node (lf 15100813465) (lf 16107724912) (lf 15100813465) (lf 15100813465)) (node (lf 118211393151111) (lf 116562057658446) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925315) (lf 7674755338759085572108) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 945864778902454320) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335435) (lf 3408159) (lf 1044956066809086000) (lf 1335435)) (node (lf 1026915284316102818) (lf 1080977171206242382) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 129207314800843) (lf 7896161339924160348238) (lf 129207314800843) (lf 129207314800843)) (node (lf 1892455) (lf 6272631656766815633428) (lf 1892455) (lf 1892455))) (node (node (lf 94567463469188) (lf 3440975) (lf 8117477222917199183932) (lf 94567463469188)) (node (lf 8633859947400709554314) (lf 1135001672419213328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965201) (lf 90167202013220) (lf 7583965201) (lf 7583965201)) (node (lf 16175194319) (lf 1044916484659019796) (lf 16175194319) (lf 16175194319))) (node (node (lf 5838921751) (lf 3506557) (lf 8560235120479169036368) (lf 5838921751)) (node (lf 1466419) (lf 136349643374616) (lf 1466419) (lf 1466419)) (node (lf 16711868629) (lf 990900776048754758) (lf 16711868629) (lf 16711868629)) (node (lf 2023543) (lf 8117504231320823922724) (lf 2023543) (lf 2023543))) (node (node (lf 103914654638221) (lf 878304193193394216) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 117659287601196) (lf 1548349) (lf 1548349)) (node (lf 123709890928797) (lf 7674611223571009454092) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792886373586534460) (lf 846770195682263082) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 1098976173398458418) (lf 10000375941)) (node (lf 127005875364007) (lf 1080987063388209187) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241787973) (lf 8265123247394833252438) (lf 6241787973) (lf 6241787973)) (node (lf 66528037642343) (lf 81368424251412) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473615) (lf 3473755) (lf 945866977925742660) (lf 3288473615)) (node (lf 59926672416805) (lf 1008919572671741968) (lf 59926672416805) (lf 59926672416805)) (node (lf 102158438002440724053245970) (lf 14965833776) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926083956785) (lf 7674611236765148987428) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 101715094462613) (lf 548880) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104730989123407757334) (lf 8855211860285916020764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 990906273606893648) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 828753594659766310) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 778273) (lf 1008913530458210348) (lf 778273) (lf 778273)) (node (lf 139100905906333) (lf 9298276000423524368428) (lf 139100905906333) (lf 139100905906333)) (node (lf 1827031) (lf 6936804511016068513804) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 97861098684464) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1677860869) (lf 3162419) (lf 891813885987291192) (lf 1677860869)) (node (lf 3288670245) (lf 1008889885857349648) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929432590) (lf 76972189843468) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080992019110461608) (lf 9002839851673342902292) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12013723795) (lf 3309923) (lf 127550597431364) (lf 12013723795)) (node (lf 103365704188044) (lf 1135030259721961488) (lf 103365704188044) (lf 103365704188044)) (node (lf 51132995625029) (lf 1044936275599810616) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332403) (lf 1098968476816900132) (lf 8255332403) (lf 8255332403))) (node (node (lf 6107389979) (lf 878297595049787416) (lf 6107389979) (lf 6107389979)) (node (lf 66524279021593) (lf 9298239962830412316700) (lf 66524279021593) (lf 66524279021593)) (node (lf 8191345281055680184474) (lf 6051198665889813790732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712114361) (lf 936839987327434790) (lf 16712114361) (lf 16712114361))) (node (node (lf 999887088542466190) (lf 12215148598) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1630403) (lf 117659958689846) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 936825693676273676) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 1044938474622779440) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11476885643) (lf 3326269) (lf 8560280143281303289912) (lf 11476885643)) (node (lf 127555698237606) (lf 11274616848) (lf 127555698237606) (lf 127555698237606)) (node (lf 1712209) (lf 909808494965243924) (lf 1712209) (lf 1712209)) (node (lf 8389501035) (lf 8117459186528457113620) (lf 8389501035) (lf 8389501035))) (node (node (lf 117108525670547) (lf 3342709) (lf 1044943972449714246) (lf 117108525670547)) (node (lf 130853629116558) (lf 94568200896536) (lf 130853629116558) (lf 130853629116558)) (node (lf 14832803989) (lf 115455096930372) (lf 14832803989) (lf 14832803989)) (node (lf 13724936103172250681428) (lf 909817289648930852) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 51129237020685) (lf 13087506460) (lf 51129237020685) (lf 51129237020685)) (node (lf 67623924949019) (lf 138549740404776) (lf 67623924949019) (lf 67623924949019)) (node (lf 53332555767837) (lf 7305649320498383061004) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 93463052156970) (lf 16846250203) (lf 16846250203))) (node (node (lf 352291) (lf 927848737836482614) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 138552290541646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 9002920912068589207564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 1098987168514752560) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p35301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf2952c6a105f9207e40f81c8a54717bc38a486b921221aa950c6a10d9d4a7e27f810ca53b07d41e8529b900e23f217bc7d705ee077a94cc0570c72100294bc0b70166009a052c0130bd2029294ac5f100360912949ce471fba05f46d844d787c6135a948c15503114a3e27490d2916f1f842db9289097222ec45e89251232232c45b85c903761422946c7e10afe49e4945c1e711ae062440dc88310354a260af877109721512943c779072d389e7138f031c46138c78245cd8b661732942c5bf0b7614c2941c62f0cc14a0634e869b0bfd49fe092834ca4fb16cc3f085c90e8a49ee46789079212241a93cc5b303ce15fc2e45277886a113c6ff52759d3a4374273913089af1bcc26b52739fe63934273901c89af039c26b5271a39218dc2ff526f87c219e42ff526d8be2006c123526b8396074c0a652698cda01b42f0828b11c22136440884ca4cf07440ed814ca4cb037426c52638b7e16ec29a52618b7a16fc26946378c6e18cc3eb432584020c9292fc1ef0299497616182cd1aed3c9e1f180dd09ad38a63bc83989c4f3c9c71384df1c513c9e27684e71e4d496e1f184d68ff323243fc525987be18b41fe445ba176431c22d90d0a4af08143178242a4ab02ac17652538ef20e6a928c67901060a82927c1f107950896101861b0449365e6cb924d1b360ab46ec524da27a0aa46d04d979b2e369415b8db4a4970bec924c6a90d4a17fa922c1ff00da0a32921d243248a378c21a8e12a48b490c92284331bcd491e101826f06a20922922c439248737f46fd844b1bb9490622384430862430291fc043021148f613482551b2948ee3ed879aa4733d0c12d8feea46f1b94374839ca46b10ec21b90daa46707fc038828ca463080c16a9226a45f034401c84e9234648b68cd80f6900f2324403522b80820872456c61303f622b445388eb122220bc47c821324530d7c380522780820892912c7a7244713f438b480991022022910c5ed0bde1e1290fc5e50bce1e128aec63922b948760fc83cea43707e41e852198d2a0f1c18680ab05d5485e1de83d0a42b1a5434286c4a42716cc3f184a70b95450e04b9143009e009a908c60b005e46f2907c8431051483630c8f08a4173b3c35d8f00a413217c4015207a3ce1f5a3acc7590fad4816038828a90bf244442f52038d0e1a0c5dc52018406010c11151ffa3fe184c30790e2a3ff3c243058f0aa3fb097c12a8eaaa3f73b3c1288f42a3f347e48678611225947e6305860d21a147de07384da867b0f1419e51f587be014405d8400a3e70d048ae51f1808202928f7c0790849213e492884ea3db38841288e30a3d716cc2e5818723d3233440ac9191029479e3ba87730bfd479676a82511e89088633886ac814b080c11040a1814200340524245840a09128f1c079084d4576102915ca003404c21a9000a3c30dac1e951dfa3be433c8ec90bca3bf477c21b84351c0d477e885844f1bed477633a84270846007c3bd85fea3b7055c2a351d9887a10d46ef51d78d2a0c2c36344798b8202ec23c51d580f210a28e9d1d3219e113470351d3889611446ef51d19c06449c22790ca91a7235446951cf87761eaa8e6c03f01ae009a8e5c78123931a6c3eb51c783f20f4a8e2c6f301ce0cc20dbc6e30bfe1cbc38c41b5836a072c0db51c389e2033c07c51c18c12084a3fbc82b12261fda8dfc6a10da146f60fd91bb859208528dcc1ab014546de1328210a36b1e3c2778702a36707ec01a82cb042946c604d81910336077a8d7c38f03bd46b641a88e491cf240447351ab8f221c0a3f6c7ed11f61c0a8d4c73d02620d428d3c6f10f060cca8d2c4e901a203e28d1c613042946860f381c90b92207449288caa33f0f7436d80d10981467607c919b905e20164758804a3331d443eb5197901e235448651958d3e1b428c9c1cf039a0bfc3e88352a3231a8417f518f878a046c393833f231b1d3443489251205462e3bb85608227186410f410d8226003c086518980ee026a8c3c65b230b1d5c3eb518187c246028c1c62f04e60d140298246a30319e4041842681af036406b81dea2ff080c137821c88f31aac23c517d8d560bfa8bdc5c10d5611f28a1c1910336025c0ef80d7040a027401381910336450a8a6c209229920fe2e084788fe31fc441f5179907a2226464888891271f243638923124a23b2442c91111251f9e3f3888490872444421517788723fb28bac12703bd3e8e336866b1f45221e3f688ac90c71fb443147e98fd2221a41bc913106d45ce30b8f0aa2e320dc4898844a2df1f7c3a44835922220d28b6c6192185211e4808846a2d7080c112516981ba13e4088516791a21ffe47987fea2cb04ac0978026a2c704b40948026a2c3048c0908026a2bf1ddc0b48560a2bb015c123515b875e45660f883d08feb21d449289148fe71a5424d87e30b6a02ac0f685cb119623443fa87f311761ffc4788547018e10f4362515781b60cc238ec29105f91c5e38e85e70e2d45568a98d9705963e228a9c2bf057a0a9c6d051519aee3b7415c8eb6a29f1af435d9084a29b036c3748330a29705940b48428a293452483a844f20c1452621e843720d5451e102801b0be20922108c1fb04212afe24a849909022afa8a2c04f2287014c0ef5141807e044289fc02d005600bc6af513d859a0b0c15b8d96a2770adc16182c91d6d) (ReplayFast.packedGroup 6 0x6ce0b481b2903b1ffc40e489d917a2272994c16724a54c9e3e587aea64b36c46d384331b554c8e13892aea64310dc7f8531f8e6a1f5a98ec41726371a6422e46ed8dda1f5a98cc04322d54c5e98b844d08763f9a98bcfed086e401298ac67705454ad63bb85930f5d2df60f29313163f0e949774ab7956e4ad45be4ab7963e2ada989c5850fba172a988c8d111e2232c42783150d2a475c12d8910a5cf4b9c3e6839aa61f0554986c76b07094c2e2b291c5073145d62df9174a5ab1dac0f592d4a613040407e8026a60f02ec25646c99172142a0e1c0a703861b22982c8d30b891ff604787fca607089c13d530185f20bfc35282a0963f4bcc0318b1ea5ff05540c58815119a171a969c5bf25a51ff618980ab050a031c90c884f0ff94bf60ec814ca5f71dc420b8546a5f3458c1a952f7815e117a97ac7830ac94bce0fa837307a54bc62b28563098a16ba977c1550b0a079c46688150122062a976c00f06614bae01f809ca5d31df40b5832b07394b9e14782fca5cb205440f52e38f3a4b8640d8920a5bf057c3b88384902f062c40b80c6a5bb057c2a352db85060b6296cc12506a54b5e14f839ca5ab1f742c0868b25134a242e552d38e7a1f5a968c62f04894b3e0f985a10bad4b360b48562a5771a4c22e492d8c720ffa476c69304ca1b1a175c76b125a1a5414288ed109e21d495d82ea8f6f03c40c446c9870a0a0c17e46c38d921edc36152cba3d2062a964c8d310a54b1e30b8660a58b05540c552c380f2028a960c4411b4d4afe3bb85629017205440552bda572173295dc1c307094ae646988f4a56f1aac17e52b580ca2ada959c62d0cc14ac616a922a902f1ffc40b52a7875a0cca944c79d24e323ac466526984b63b6a92ec84d1045495630c8222a49b1fbc465524783e20f4a91ac009104148be0fa83d291ef072446d4801818e1b1440088f6a42b23842f046d38d3e1b4a902c7dd23fb161494c51fb89ca38fa8f5c0b305f1477635082faa3b721ec46b51d981ce1bcc19951d38f36182c3ce51d1840a49c28a1c03f228546c601f91b0a39307fc93451c3a48e09128d0c5b323411fce2b587f2a383081495348b78e4a22da8dac1e723d5468e160924ca31f47f48fd45c98fc21722496c7db242924ae30591b49253184c8d5492786ba463a492d1d323a1248e2da9288923310f491a49178eea4722489c2c924b924461e39254921307ec91749018cde481247dc5b523b523ce01c91a291ab07ec8e048c9885e4762460c3e123b9220e01d91c2841b07ec10642eb878e0baa144c1ff05110a360ff828c851707fc145441d87b610722e5c5b30b950cfe1e2833e846707f4119423183fa08c2117c1fd045d0bb61e382ec85df0f1c177421383f6084a107c1fb041d08560fd8214864f080419344bf87ba12fa1f9c3d907e512ee1ee84ba89870f7426144bd87ba12f22a3c5b50a8d11762dc845c8a8716d42a148119106204243dc88310f521be441886e90ab220c42a4801910620020e4c8d50391206646a881891472354451488191aa2302407c8d5101d0586440816090ff220443f485d91022172419c8811065219e44088668013232400448c591922312457c8c9115d23c647988f0914323cc450489191e62242459c909116522e648488b8911f242444748eb9232245a45ec9191179226648c889890ef246443b48d9924a23623f7c9250fdd22ee49288ba916b249445a489b924a226a43ac92510e921a6492886891c323ac47d487d91d621f2439c8eb10e52256480889490b7240442d4871922621c242cc91310b1209648888248163244405847e592221f92453c911114d1f2649487c891bf24b43e448dd924e1f2246dc92b0f91236649187c88bc323742f0482791b61782412c8d90bc1208e47085e09043237c2f041c9904a072240ec8230391204641381c88ff720840e447ef903a07220b0c81102c102c63fd80b080131fbc00447eb8fd600223f2c7e5001146ee0fd860b23750e1e1e1838687030f0c1c0438387860e0a1c2c3c3070915162da85448a1316dc284450b8b6e142a22fc5b908bd13061ee84c0a53316cc2e445c58b6617122e3c5b30b8d462e2de918aa4df081c937526587c649928f9c63923e5489e1019226a457080c915521383da484a919c66f246547be1f091eea3ef1bcc8fb51d587c247528d9c60f2365469e10491a68227080c08951e387c2478a8afc59b22bd45ce30c9172a2ff010c8bf42238406088a10ec2030439087e101821e88fb170423e429b840e0a6a14fc207053d0a76103829c8abb16f42ae442b87c210aa212c3e10849108e1f08422a2af08248ab44778b8211da23ac5c108e911ee2e0847a89a70f8c2694247840a091a121c2050485092610282488543081c150432d84120cb2198c2090661136e1f184da89ab0f8c26a4241840a09021ffc3df07fd146e2df851a866b082419a432f84120cba199c20906650a8e10382a288030f7c20043fd87be0ff21fcc3df07f10fee1ef83fa884f0f84213442987c210a226cc3e309b115962de85648ac316f42b0455f8b7a157a2b1c5bd0ac5452e1f0914a8baf16ec2eb526d87be4a62930c3e324c1494610392508bfb17f493652af8c36480290bc1f1242d471610491c4a30708148c152ad8c2e1c52955c13d2553233c406c90910194a9e12082470c66)) (q (ReplayFast.packedGroup 6 0x52e61f191f6a64b1e0c0b9839aa62f4c5c9924aeb83ea0ddc1e94279840a080c13c492d80ae24b2574c5b30afa1bec2e4927b0e912b9e5738aeb15d1482606786dd01ee482419354b78cbe198434f8758a96b18bca4854b3859623caa58d19d236552be4578864a95b1ddc2ae54ab8bda0912a54c6790851529e2e784aaa94b1abc25a54a3a9321f5aa50c14b0286077aa4fc5a502d216baa4ec1690ac9526e3c386fca93314ec3988532a92f04d429d48d584ca2352a4ac3890665524e33682b9248952461a08246a91f1de43d553798c464de2a46c3410661522e0fd88b1114e20cc47c88f30d161c0aa43c0f70e0212fc09a9486a91322c440480f6a90f141c3a08536a90b173c2d25483a45a46caa40c08101060e6a9ccc73d273151fe2f285e308c20ff4a3ec015084d51ee01e8214a8f308c418d885b107151de1268210a4cb15249325475864e220c1d28702a8e72364a38c9030e9951be00e809ea8db184c36e8213064a51ae42f8828a8d31d7c91254678c2e1b9c3ad8718a8cb035437084c0a8c7507c46d546186720d8aa2fc007064d51763af8718a8b71d7c38b5459864e219c411545789fe4d42a2ac0cf007603dc9048324a8a71f944015451906a08c2a27c015013d5136007801d0139512e1288212a35713a436d91aaa8930b8c18c544788c212baa22c2cb0421510e373925aa883034407b543f8da2196aa1ec75b0cb550ee3fc9439826a01a292ec66f24ba48ca044c0890fc9465e8cb813ca86f141c0a48536a86b152426954338bea1c52a18c077054550be0d582d6a85b173c25a542b8bda0922a14c67901060a8a46ac02f11a9509e9f5892aa84b09bc900542381a21b6c25f54218cce478a3f9c15f0ee21fcaa0fc5b9015e0722a0ec8af1061506e0048830a83318e402b8248a82f005404e54158f0e16baa09c461230150462a491d4a81f173c299540d905e238437e540b8dce1c4aa04c8e70d1948a62a485ac90ab215446f43598dba033c1ac832510ca217c40388f9245203da1acc35906b6501e07b929b0e015016374832ea8070df419353eda7da084aa00c6170e314ffe0d39140a7fb01dc14d53fb807203dc8cd82129e4f143479353f98a1a4fde31683fea7eb1b849f9c0d5097d4fc606e810ea7df08549f6c70127d7238441753e98dba1c029f3c61b04454dce34a9372a7cb0f0c3b588d8a7c700f401c8e3689a317bc1fe84d0a7c3081c10282fa89a3134428d53df8cb21b3a376c6f10dd94f763b5879ca7b7173c256471d804e4a5c38e53d9807208323f9c30d0fe54f5e04881e503154f56385871124914f4e17e82ff052608e42ff531b815e4c6a9e8c7d10d9d142e392811d0a154dc60f680ad26e217329e7c1f507954f363fb8212a79705cc3c18560a6d31f749b453c982aa1dac1c153c783f2175a9e2c73b06a94f0e2b584170906441a9e0c3b907a14efe0f684a30b994ef6395811f067d4eee1ba83d2a773456c980530f874e0a149874bad874e0e945d653b78b0a062a9dac11d0e4a14229d9cefb04be3f829d8c58d25c53fee7fd84071fdd4ebe812825f1e614eb61318edaa5c70e9497153aba7563bb412f8fd4a75709a41328ecaa753233c468890711e21d343e086c0a73b17349d2886f90de235a8e6c077040e4732901d39d24062eda9d3c1e702ae15bc965d2cb25314e961ae811b0e4e0cfa9d1d3a305960b1476d53a39b660afc6c34d79a746368c15f8d78a7470b2c1628ecaa743373415e8eeea73f3cc481282bd1c2d4e76901868b18a54e6e92882070aca01fc0b682a10bee009a9ccc1310a352bae2b68aeaa72f1da494453958e4a1d229c9d24312324304227911681c3039407081dea723131429c4b5d8b02160c2b58b5ca71f0b14796538d8b02160c575538b86ce471a9c4c16703bd4e1e2ca85d6a70b059c1cd533f853e1a8c99f53838d5602ec23d53819d9a36941588f7ca6b7047c9ad5329876e4ca296ec77125b94dfe0b38e289aef1ba438c4665861e023c6bb46638cc6178c3325167a2ce031a9bec0b7047a0bfa40ec81d018d49362d9811d249a17329bdc155078607949bd80c103094dee40980bf0fdd4de60248232a6bb1aac9ae53778cee0a829bac4af0bad4dce18686c4a6a74d4c0c451a78f96469c1a852718afa49c2094c12906994dc622e936f914223429b6c57d03d64da29b5c57d0ed649c691d927124254da694c92710f354d9e43788dea6cb136c28252898fba4a229b1c2ff046e08f41bc5361a52e0bfa9afc3e307c2157a0e1c68f03854d7605d82fea6b71cac19e535988f2494495b489f802e0422405c80b030920063ed81e50d0a023c40046c98d92227a452c81111494d5e0ea883ea6ab0d9c1e95353903221e2428c87710a14b8e0aa876b25c6062a9a8c14902194d3e970879aa69700fc04d4385870a4d2c2a3534d878621d43f78383022a0c7c1a8534b910221e29a4c1d50ac505660ac8382a5cf0eb497352b781764ada9a3c00910954d16113863d04fd4d0e0f985d6a68349c494c533f8cf220fa99ec81503154cee0b98398a67340047f453378bca17d438c533581e2061a999c8bd11994cc630d8718a65f1a0c80952e7851e0f440e581cf25cd4cb645a88cb0b99046630c8660822f046408b83252657218c3f5530d82aa4c320b1c16302ca009a986c3a52619) (q (ReplayFast.packedGroup 6 0x1f3430d87ab2a3609a43458b8caa371adc5d2551988c6478aa8bc7cd0c361eaca8395152a1b54341889510aa1b54448ac950caa2b103c84a550784d22d8a59fd507167d544e36e80cf064d541e2f385e50f9a5424a83839b0682038c1985511982a0e9c8ac8b52aa1f543c16182c11b11543e6bd82c51df554262f285e32a1154361898a89074e299a66bc0cf19ad542ea8582c30582381aa85cdd5058a4292a84c2f3048a005414f55078f9a0e5c1cc82f32a0b01fc14f4bad85e60a7259fd159167e0c54548ca6915220e9454f4b3f967e2eb45de4f9b9f360b0c1548fb69f3742941568f9aa28708148a154eb89d253aaa58c0352961520e01a94828e3b4f8438e53d3a4924f4a9dbc7cd0da149360f5924ca6c702dc9b151c985724722574c7d915d14e5e2b69396a6e312449b8539fa7464e7a9b6c1e7276d0e8e3ee936c85d70e8c175516783da459a679c56f19e5511601a9444aa0700e410954b383f652caa0fc3c7283d4c76057931ca5f7057c97d45c98b661722a7fc7e1124d4f2615c94fea75b04b49d651b7805e46da9bcc25b26f14e1e1d293c89e4f13e4793531383e64e1a8afc1e7262524060ff890091e707ec479453f81d614fa657c5bd22bd316662c8caeaa0300440099280a9ff01b4336828aa9fb1524214411183520442a30c6290c561f5a127c24f28c14f060f893c0867b1c9c19e54f984ee186413f54f580ee01cc17e54f38b964dbc22f54f1803a003c0d0809ca9bf05a42b054c18fa21f3437a9280a97f17c42f4865aa97b01541fd44d1802e04ac268545d8c620ff2a12c05103bd2b7624a8499092e2b729d6c23b06a543be133826b275942dea1290ef081642daa12d0ef216e43bc20890b0a16f42dc86650ef881a43ba9dac62304614cb685c90bb0f1e42d2877c40f080e43ba85bc411081242da4b6c6ed066525ae4b5896d0bfd427e996844b086a427a996d0910872422a96bc6790106166c214529b8d4617fa92ec5d70396073c2b187cd107d459e18680ab094e459c90946c58d0a1f6c362520f815a124c349845ea40702042a88428a3ef01dc150519d8f9a1ea28bfc56b242535368b0814c99e7055c0f3818a99df1f849ca4cd78dba0c92665c7e103d64cb49da4cc7834a01dc661c2d3269532ee483874899631ba438a4cab8072467410948b5916a240a646c61b04de088a643c7e1274d316662c840519553206006916a98eb07ec479920f1201317630d945c98b3103c62c4c5b826a14e262cc5bf0b8233ca62bc0db022131568cd8bd498a306949a54bd7a7d6084a5eac03901ed2f4e03b829e8b5314fc646853f18f214fc2e085a90b7a47bc21a8c80976b069c2dd85bd09fe169a29fc53f0b52069c2dd85bd0b4e13fc29f45a98a7e349462a84ff0b5253345da81a926a12ed63e785bb0b7a1eac2d245a983a216a229fc7cf190e14fc94d87ae8a7f321c692853f299a2ed4a5f87d50f9e07740eb82d5034a48c4958917f05fe0f042f285e725e60d9c91f9157003a4b5a5dacc6f0faa07742dd85bd18da31cc3c7879518ea317430d94cb059e509417e8c590d9e316c62b82e30d6e2f4c2b68bd68a7f321c6928c6f0faa07443678bb51986314429f8bd518d931460e885bd18a21adc6398bd585aa0f4229fccc3054a16fc2de8bd50d6e31cc65882d505a253b46778cbb1a7214fc0ff83db07c647dca608cd71a1e1b5c1be860724b92f562dd8bd4998716f42e08c5b1996331c21c91ef19852ed63ea86cf18de2ed4a664bd58ad6314a5dad17f263217942f394c1176a103c6824bb583ba1f5417f85bb0b7a170421194bd176a14fc2b592028a7f34e429f8d4c976b2ed4628830717a952f6661843919952d7ea7e8b5e990f321c6468d2518aa16f42e091ef08723202692cd25297a113c63c54bd98de3494a7a94bd29f1206e40d88dea97b52f430194df0b7616f42e0844f196a53cc68081ff057219b427f83dd29fe11244728cfd0b4a1e1ca78868c9a4b31bc69294f4a99f1b6c3804cb18b7e1704311862119613496a67840b1a4953fe3368843104a524c37086db06f6333ca778d12a9fb31442b78c52a9f3113c2288d04a9eb53e4a7a8d38a9f310f4a7c54fb806a182415e8261042116a62d483d0a9f3113c67b54f78c46012412d8230a9eb10dc68751b78c1246da658cd2524da32c22d4c1a90b7616f428185a8a97b13eca5e4d0982923422452c8a508b953ce2df85c10c461884679ccab24da33caa60c5bf0b7a5302a78c6af09614ae695c86c4a9df1ba406d8332a8f71854a3d54ed8b7a17048f754eb8db62cbc8d254e983d6539e3f0929929af49ec3a652638e06356e0bb94d69a6b1b743814d0989fe498a637cc6f1a6a356c21a8d08a9cb0b54a6854e38bca0a82a6cc5f509b531be2de85c129b247bc63751c3802a470a5a0c183168153863c88ba6a9bf16f42e094dd810619e421545a98f4e16a2a6dc6e9066553666ad844f1a11535e3c385aaa9ab13f43d554d3920e1d32a68c61b244d52e62df85bd2971533e2df85bd0b820fe41fd85ed002a10aa94dc7cf0f520eeca654b3381ee2cbe94d870295cf2b9c5998b2b0b0a2cba599c56f0af22ccaa66c1d107a5532e0218224a99353142e554c78fc6129c90994c5a5721b1aa61c2e30461530606e84daa97f07441e854bd8b7e16f4a5dc0dd09a9) (ReplayFast.packedGroup 6 0x2a640f58a6895fb0c340318afcaa3723bca838f1b8d763c6c5c6950b8faa1aac92c8015016e3cc602a8ba9a60246bc17c48ef8fbe18f42f285e30d1e483420684070d823c8c78b88ef08ce12cc92c83f9120e1ab42e7800b002a005c05b850d0a3a1d349dc81091c4e1c9c5d44a7b86fe3cc453d5171a2e208c2798ceeb0bc609ec9c28f310d6e3c5678a84071e0d3cc61ba8b411e61541e35584ae94f70dfc53d4b618ebe187253dd4d30d6e178ca7086df06d2541c35582431d62095453d830d16c1541e2578eeaa9c3018c0338a7aa9a7545c7984eeba9a61aec77554d39e621af479154818b9e1ea29c2c46700ae0ff2907c51d07f126ae4d58f309dd71adc7904b9197220c345474ee99dce3bac2598467080e3ba2905c26700c629ea78dd20b177f101c7874b679dde1adc7764aed871e01fc98049af871e0a824d5c40b1e2d0dfe1bf8ba4901f1f84534437f977e2d9c30c861b0fa20dfc3b191c707a607340fa8f1b0d761f445c686ab101e1e3477c480f896641e236fca53062a2bb21bfcb67177e3c6c1b98aff06ae3c6c1ba8367156e180435c868f135e26ac5468b97171a02fc06186ab06fe2e6a334c683174d0dfe2dc811b0e4e0f143a68927121a240c40788a3039221a446c813d241e033419e86690dbe189c1bf9458a60b06a408652ed83ce29a2911c4b7199545ce0e7819f23120be27cdd2ab0b993cce1d883329e372d8c6e9c31515192efea8d8b6796ce2e945df86190c361f443b18dd3210a0f4c97981cd1df20d4c11a8b8c9df32adc57f835d172d38ae1e981f10141374e842826716c52efe5df8ba49b0f06940864bbf977e0d5c347837506ce2adc3ef8a8d1b0e03147cd890a9b0f3ad45cb4bbf8c3248aca404b6796ce2e925dec40b081e42e25dbc59d0f512d9e10d8b670c3618645db91c70fa21d8c35e8ab7177a12c423195270e8645246e64bbda0f61d0c8964bb787a6067c0504bab953a2e4e1868b92971b2e3c1868a8c96cf541c1ba8b418c862ada59fc1a50212007404d4b378356028210dcb8d167e086c1e64a69a9ae17323c6c23506a5086e10d86170c363be41618ba50436186c30b8ef905861e34534837506e645640508d87166e488c388810d1c5605f459d4b379df21f343d78b411e552a6e231918094d3086c3c686170c363be41618b670e220f448ac81f5014204346c38e2b02fa2cdc18a8a688f1b185c30d8ef90f0e1e54795878d06ea488a548c4fd0a751e3630d86171df21e1c16183d122b2072c0508d871df21f340608a7b152209541cd95091d61086e1ab87cd0f56086c6e982c315362eac5de878d0f2a1e447978f3322e6195c5dd840d1e4a1d3c2e7890d260a2eda5d5c7cd0f56086c6e98a9b05860d5c35d86b906ea486c1e8836703c23c6c5df8bb917562c1658285cc9e371e447998f2522e612cc2338f19880e3c6275ac7270e992d965b28f0508723bfa5b2c43508963c6a582c8cf0e4e534a54dc2c31d6a2d941e881f5160a018454d4eb585861f345b3879107a245640e580a11b16030453d8a9104aa0e6ca848eb49ba7086c6e9950f1def45640504dd3974a1aec77b8b95a43612d210dc7cd0f56179c2f286191ba6086c16282c3055a375c9768f9c84371f343d5821b29c22e5270cd27b0b992e5630c91590142547c70c421b9ba6086c137861907a2073c5d28683153e0c340608b951bae0be42f2952523ed374e30c8dd3058a0b0c9158dd69ef309547bc4dd3974a1a0c5b3cb67062a2a7a59fcb8d1ba62cfc1e64dd38c2e186c7984b3f971a374c2f385e5167e4e14a8582a92a1e3b14976c07723ee1f341e8915906ce072c04d92ed073154862038f16aa3b1f7ca8654738e4e51caa85cb8d1ba61f343d58b3f270a179ca85550d8e4e1b043a6890711dd167e2cf84b2aa171f341e8915906ce072ca95839b07320cc400791892a3e36229c2c7cd0f56186410d938505820aa470b8fbd22b246229c2c61904360f448ac938523125206a8f8e16a70b072c3e6839b2a392cfe3e687ab171a374ca868b8d1ba62cfc7cc8f30a3d723447cdc8f10d813e663b08662967f1f343d5861916c62cfc754c2551eed2cfe59f8b629ba742b430c8efa971b0f3431e85e5171a3aa4a8d82c3055a374ca8795211d71374e7548b8d2a360b0c16285e50f9a09bc10d8f991f365204a928dd3086a37427cdc2c3058a4e14a8584411ba13e6615682c3058a1794a9484411f3647ac21a8dd323ee3e62a94cf9723ee37426c0cd811dfe10f46be4d81889e10d46c04ea9971a18f42f295291d52186c77d950f05523b14a90c077053e5446179827a9d5354a45c6863d0f9a1eac30e85e5043654c4a8894812a4a3aa4160952e9d533aa484a5511aa2a544435e9520aa631794a8a82c1055254b48fb952f881e379aa96c40f1f553e6e7cd91f72a15514ea2980f8aa57547477d5529974a1af4a908a8d061a2e3c355921b0961549e871911b086e386aa92c7cd270b4e14a91c077013d548620790ceaa3f030454651eb8bca178c23192510d5a47ac213538587364e140b780a2aa3b2e9c5cc83a522b22cea754cdd9086e42825c6cb8d2a3a1adca8f8257174a0b0c1568ea92a123ae2a8fc5e516ca543c16182ad1de23ae421a844123ee3bd4a408ef6aa3b2e34a8bc40f1e1152063e684632902109a5c6d5170d6e)))) (q (q (ReplayFast.packedGroup 6 0x89ca2886ab15f91afe105827b044e0a041ba836725e62eac35e86bf27c6385c35580c117212eae105827b044e0a041ba836725e62eac70b80c114a62a3c54e87df124d2eae105828106ea3e343218baaaa1b00f41095451895e3812878d45110513e36355820b04f608dca2e84af2252102c8784b6b9c2e102c6f94aa59f26086c2f285e31f1a543415d82bf054e2a943568bd316d610347d54aa58d5612bc355820b15822a92a86cba51f1b3e3415f80a1242e19a29e1c28104f60d9c1ba822715fb2bf45c8cb911756249c5294f8d8496179c2f2860127860a9c18980a102ee45648ad921703e206ac0d291f707a638e47dc8367065e3e340678ab90b0e32aa9e1c68f014207c41e993bb06ae0d9c55b87df278611fc25786ab1722190ca8653c3814245640f881ab032a17943e685d711de478c2b18ba117464f0c5cd50ffa1be101c87f5409a81220b27ded52d1f792a962f190a51f6e0bcc13d8aa52a17433c20390f0aa130cc41cc518da31a4ef29f1c4a509162a4a936c869067d2dae7db846716d52d863b08b609f673ecc2058fbc96d73eac2038fb28373097c5b1418f96d6158a0c6c18d0372063a905c039042147d62d9881b26d92eb65d68ba8a3870aec15f82bd1bb1453e0a980089f272ea45d68ba90622374a5d4cba916f53cc6435833c9ddf16148af91e9031d366625793c6975b2e941878ab497532d8c1898a7e95c3084c10782a727c52a8e025862704612a2693691f505f12a1e1fe80b705f1238e59f80570d565172325ca7d0626542a1bfc53b0a7213d428d421b95120dfc10d85e50bc61f44a9783d3039a07d432594f911c618645fe82f3175a0a7c1c4801506a20922471d4f90fa20a0430d876311c63664543950b046a54d2543c313060e29f411a8aa094fb2adc52a835d154d238e2f285e30fa20bcc7c98bac8c97471c53e86ab0c961864777826711c62a1c259920a91c7099c1898a851502123c2598b868c9729f417083d303ea3cc45fe939f1dde099ca848ba929ee188c41a88e30c962a8c570806315f12a8e35b95168c9718043a08aa30c953cc653e86ab238e178c30d84b10fa20f4c0fa87632386471c8a78f30a3872a8c570830f16f52b865438ae106be29827c9c38923860a7a6cccd991b9a0aac7c94eef9af23bba6ccc2c5055a3662a97ca891c55542e55b8be506ba2c72a83cab715662ac46438a6aa8ab13c419c93a38dba51528a7d14f20f61adc83c538580a6091a842c26904aa3d62787d085081e41aa5fecf0f17f94cfe03c809ea2e73b0c7844f1d82ca05bc1e04f1b9e12362421b8f1c9d870b146be4eb3858a3c5a5d4ceb3058a35ca551c313062229fa53ecaa306260c1c1888a7c970f3c8c1628d8296cb2d9478e8f0908663cb259fc05704892a265d4837f1512086a552c6ab22e61002544ca89156a2a245529532935726ac1568ec308163af2544cb870bca178c5448aa50d5a119c3438f1a954b541c5c34a89860e0c4c2f285e30faa0f24544837506ce09ec9c295070d5a0924552846b1356002c00a80530c864e8c59f81de97fb3b141558d889513178c18883070626179453e8bfd080226ac35b82ad0d0a4e8c7618a89076247da5fec5e32a124e144d586b7055a3b0a5c3c3c92a5e17945c387610cc609cc99f953715832b042468bfca67f3c8c75f82c51b062f4ca858bbe970f0f242f285e30faa2e1c1b3827b2a721ab4124800b002a014c0278057267e077c4d58b3f1e1f0b141568d74970f0f24a978aa30d563c3c560830f091a2e1a787c5e31e423afc205950908023c3a75fcf23055a3afa560c48115812efe5df8f00aa731aac13d823705e651744d582ad1d86104475f552f9dd61d84183831306ae198c1b3952f2a631aac550552f8626242a8b9d259001645ca5dbc7cd176d54963938ae89753549410d837f2a5e2ea4a9b84ae95db075457682f896d705cc0b483c095472dac543830315452dae182830f16d52ea61e486190bc654c4a9c826f2a6e2ea2a9dc0550a2a0ffa5d4c5e50bc62ea435655398c32179c2f187d50fa20874005800f216e0ff41ff851508e61aac0ef82452a7214941aa8378aa730e2c199553186ea148c10e800b07fe42daa97d525043618641bf952f04de54c425995378d5654d655a9533860a2f32a98c5e307922ad41828bcd175342dc200cba9080154be30c85e31e630874005952f150e0c0c7988aa2aa5f0c141878b6b1e631aac25983fd216d100635587d5080247d400a8f30aa531adc867552586fe54941ab952906ce0c1c1898aa10d56242e3478aa7156e2aac39387df0c86122c3a6890b11e21a1c3604ba98d561f5428a945d002a02dc5d4552b954e29545598ab70e4e07ac3f1864314d154a61bf83752a4b0c441838313043a002c30c85e314fa1aac1fe9521895e42da977d2ef277d23de393811b11ed546e8c181de86ff0dfc5d2520b818a03046c14ee98fc22d9e0f585cc91df1aac5c6437f86fe23bc5b391c707a607d4905865704ee3ba45c682351df13ba677786bb1dd1482e1e981f529c21b7a5b3c28116ce0f4c0fa920b0dbd48360d280a0967f065404d4a7b807e2cfa477ca7b04360f241ab837f1f320dcc1b3837504e623ba78dd521241923be31e85e50bc62adc3ef88ef0d763c6ca8d86ad1722118c3938afd2a4a173c5b2552594a6) (ReplayFast.packedGroup 6 0x1f640f188690fde23649d2833d02a23e324dcc11b0e4e465a1a7c3e307be4e644dc41d38f9a1f543e8928123a2081c10481d2825b0d441a7812d04891fee19483972a0a0e621aacf310ff5074e0e98354937f07acab1927b137d563625b958c937f1f844df55b383960f42ad8c24904ed56be9798afeab5b03c41f293e30b9e39c20e9c1d3073956ae0f58ae8ab5303c48cb55a783d61c9c3ef85852532233c48395a58c861d32ad1c4972a39568601f8108ab3f0814104834eab3b19cc5e948dda7ca1dac1d289150f3522f645e88dcab3718a432e55998c52196a94dc6a7253514262e68509119d565e3ec86fb0e91565600980210145564e3ea80d7021556460fc93baa7ab132ca6f4bb7a7aa2eda364c6c925e6562eac58afe8a13241c28486f72729563e11b8058ab1b1bdc37a52ab84120f8c37985fe84f34bcc1e98279039a4aac28d83e30a76131c2ff558b80c62a329aac36726aa552611a9192a5570ff4005823722d609da4dfd39d268a3ad24adc95b12ba17fa4dec9bd137e17fa284c72b023e1f343e888b910d614226e9c1eb01e24aac93c474f8ee2057c2a246c98d421d3a246c48d015a1b223dad54915fd1426284935b096e0c7c37a474f9ba62e923a5c74f0f6a1d2aac4c7a70e2d561e392874c9f6f099c9d54ebf9f6e3afaac1c7dd2b0556160b481aeab0355b436a420b817a077a0c7d58104161a840c792f32aa5560e2c085c4ab03082c350818f2aff4bccaa852ed8fc24bb2abec07b053d227697d889d263955ee2b281d30a353ede15f8fb6aaf303c45a1557583d6046caad556b823e55aaab7cb13162e2c3c24080af0d93047c36452e18df62c520c4d2e1031155ae24086c89f6f3edc1538f2297ef12045fb556989022f12aabc6fb16e54d069a093dcaa0f2bc41818b088d930fb439586c8a9c313d42b251538a72454c29d531b8caa1b527c6c767045a51627b6c1e716093c968688f251eda00f41268f8ca5ab538457f5153898a4e625fec26904aa097c758479f8fb21bec3cf48a5a2a62ff21d1c1eb15d21bec3dd83a2831f082c34f9569031e1204555418faaae082cab58ab72aea55bc1e395692aae082c34f87cd0d1e4b549c5921b073e2aac55385b90e4e22948ad921715522ae43b587d90d1623643e4891511424f7498d931d0ace10540c78ab0914b55a4aab820b25aa29549c58aa7023655bc34f8aab015e16e490d9575078e195434780a114d6078c04a950715720ec436a8aa902aa22942e784152485541e04a868b0b1a1b542e78e12a5ab55d4ab4950722b2456c90b839f15522ae452a92d51565541eaba956f2ad2555c10580a114aa29ac559956b0d3e1f34a8381eb2ac602542c18ab9119a20549628aa90762470c3d5861b2a1d541e34587d915562acc53581eb0b02457c04a83a725c6232ca838eef1552226c0b980f126362ab420a8565096e13146658aaea32f465c3a4557787120a72abad56915194d360aa876b269955ae32a869f2ad555ce0f59563119e241c3f0835706ce2a9c2058eb4aae31c9c9f2556faad2082c3508aa0aadb1a7c256556b86ea471cab25569aac20c1410586a12acf018c5844cbb9976246aab2c4ad0da9558e3f085ccaac3018c57f555f803a005c05e555d86ae0f32aadd2ab0b8d555eaab820b0d42554aaacc13106a9555e10586a12aa155562b284f50b5d554eaa9830f06062a82aa9ca7f060a2da2aa8ca8d16c60c245c746df8dbe0c441898a50aa9f047c284554d894254726e9cdd31751552e5a980f11805552659d80f117394a2e94585caaa8f2e34aa2c30706262a82aa1c36b0ec555068f49298aa7f2d140788bdc8803238c200551d8c8654729dece05081e377a87fc4a121fd4d9e1e2872b26ce4ef2a9ec72517bd1b26364845eaa730f942c48de2aa6f07048da553384be3c1aa96c2692a5954c608d833caa5f0c7c19e52c583ce0e84962552d84be3c82a8bc7e1273b07ac9ce55118fc61732a28c11b02794fce3f185c49017078c405813ca7c70f942c480f11ce9485690a8702a79b103c2058efca7873c042078f20a1ff190c87f539195da077a8f5d3cd00d14526393835d0e9943fe3f191eb0b991e7e2c3879e9b8b45246e68dc1086a37127c6c211105a216c18e4d4d8f1223625ded3910a752a962f585e91a9923be31383f28d5b0b8c480421b977a43fa105c21b1f262a9410588ef0d5654d435648ef84362a9447782bf057a379c20684af1c0d2e460988352921708c410848ef84363e4c55286ad84162e92118c82d10b60c62105c23106260c1ca988231057a0afc10591c7157e12cc703420b8416195c118831306ae0d9c485420b84620af48a982bf11de082c2338b6a8417082c2f285e32a221ab2477ce170d7a381a35fd2170e2d08c647784af0c02092c35f802f042220b442d88291722082c4778230975713fc98242318d76092c2f285e30d5a0b8418b80c105c2377c1188277046e101ca2e8dea8463377c30b8e09114e20d412585e70bc60d9c1398d93009208c42ee86271bd649641fc80170a0e14341988e011b7213949f94b91849618040178211105a216c5d588ef049617942f18b910d592eae6f3840d1c0e12bc2338afd880e37ca35fd2f30496082c300828104f60d9c1ba86bf0d761ae435b820f105a216c57e93c317230b84060831695fb)) (q (ReplayFast.packedGroup 6 0x1284a95481985c631d20c6c8190319295e3f08a5703da173446789071d6a2c8c1868b0a94af1f845278f6d14ad2aee3a68eb50e4a2aea52fcb0d16620c3452f55c185ae0f4403b81cb2afd4856a269417013a04cc90a55bf8022007c04e55bd87a607341a954ff8d7a53faa0bc00b282d56eea268332a77312549dc557b8f9a1f44abd5479809a51e29a0c5852681518e5a88bcb18262fec5f1946317e156e603f956ea8c7078c1e381550ed61c9c2dc94629ba7374c3418bceab6f037408555b58d0644e2ad6c4371cf1568e3e687ab2a3a1c62acdcc0f17fe2fd42bb92faa5131a0c944558d82aa5502abfc7cd05a60e64ab74c198e4a1c9c60c556f8ce60a8a8b1c15702aa2fba11dc6172b31016631883f88033006400a800b0476458c02c556b9c5e09eaab4c5050a6d305e3e6870b0f55243629b869f0d1e1fd418f890d156e12045ff87d917f216dc392874d120621a49f29531182d2436347890c9e4b0c7442c882b23f23c945df88f3042200c47384ccb8fc2332aaa6c20704060b62a8ec7cd2983165c3d7548185b60e64151541f8df64372777c1e71ddd4f56a928b44a773120450e53a1979e4bdc5ff4e2f8f9a1f5471753918ce2109a87cd0f9080e4362987c7cd0f5613f43d752158faa3bae03a807303bd2cd624e8483150110069dc80a083a7074c59a8eeb031e1a84acd81f507a6087c1e88143235e1b241e886a9080226aa8d7c7d505e60bd49c851a1a42e028287fc7d5176e55f48d74eeb966a3baa7d9c05107f93e36339829e8a131f840f385089e6301fc0ef49ab93560a9c15f8fb29c5f18dc1244b35a5e6074a486d56f1611214633891e28ff7007408547f589fa13d4a60476f8df62d2a13cc35d0915074e0e986c904f20c1452a427984f2074c58443818f9a0ec43d583d10dd2072c71442ef8fea4f720e9c1d305de2ada0e9c1d3156d0ca68d491d90a350c0e2bf955a83a7485c71782790d92074c90d83b1176e54d434f80a10606043419483052ad22d0cad68bc6865329ac556948115550c0e364818f0b3a4f1c7c688a50e1654048b542ef83a6471c1ab8e2f04f21b24347951d060a4e84a9a869f15722aac55387d90b7202bc393822d155a122cacb8a6b1206456c9f28aa8845b1a7c555868f0a3a55ac55741d38d9254741828ab30ede1a7c19492170f0e1b24a8e830504f21a3c2d981eb0fc2074c17783b114d629f459a822c85df485c364830514d60f341ab81d30fc207ac2d9869f0f0e1b24182868f166a0bbc116c93b127e2aac5548aa7050a055408d822c85df0f440e5869f0d360f1c3e6839b1c522aac553829f01064714057811b0aca3cc455841d38d3e485c36483050606063c34787d103a64e841e983cd039a0e7c1a88353155629ac554831f044e02bc142815505de21441c041d38d361f341d883cd0ff60d9c49981d28edf38bc13c90fe845b1c9c1e380af283e214c48688db05de3ad43a4876d0ede08b430292148653547419486c9060a2aca194c3292a3a38bc13c90ff0d361a7c34e86c9060a063c3e6868f23424c3c1ab955306ce2ae43f081eb0b660c141e38a6b15522a9c555893d12821dac393811b2a4a02bc2ff88db155a07249ea815f15614c3e1e983cd03e20f028d0c30522b629aa194c3292a393cc62b7815723410ca60bb86c9060a38bc13c818f0fa254d4798835714fa0f34acf955312820f0419492809e631a7c3f081eb0b661b24182818f0d1e2ae4aa9893d12822aac49d893f0b0a4a0405792990dae233c465890710ea4c3c5548329154e1c9c7988eb486531f441b3832907a607341a8554786ba2f0270fce1f055a38b2a8ec2792a3955062c2954126d954760318aa0a7430d9caa950ffaa6a1b22775d5530d912cd63f08b349c5f09e4aa34dd3ab462f025dbc67305392cd60f5857f251a03c493c8dd30582061e46681c1102a061a531c015016e4c0213cc2790d422c7413c86c90626295213ccab70d4209e49d0448b8fb2122a4dcc2bf057a35ba405ce2f057e3a82245c1e301e21bec4dc42798d920c4c355868f04f207c490b83d306ae43fc9aa8eea84f309e459a8a63238e0d5c90d839f0d920c4c355868f2a9a0ec44a08aa7155624f45358aa90236122ca8e8155058a2edc40580f11559553613c8b3514c6471c1ab86c906261aac3478eeb954e2aac55c848b0d0a547259ac6c90d424d545d44a6581e22dca531c6c906262aca36fc09f114909e677586a10d9209e459a831314c509e63508eeb163a1f8435586a10b862afc775818f2b321a9435486c90d1e1f4418986df26aa190c52b87270a7209e41ab954d14d21a140f38a649dd73bac55b552f823654baa82c04123113bae3508eeb2743018c55a50ff8d422ea43644eeb8d561a842e184b3157e07ac0c795990d920c4c77593550b8629f4a954eeb8d92063c34790ff057e087c775519385e6464a6bccd79274138e615f82a71c714a366e981c125194f562cc93d4999707acab188cf120e1f343e88ccb2b1a4e52946c0f12519535e1ae89be94cb299490b8a4e975b558c39294d697532ea41888baca9031204ad653ad8fa24eb48d4813128ba4aac28d51d184be3ab2244c48907da47442e6536f8c52197a8e8d36f25ed3e363e694808d931b24abf958a9e631d243028f30917b16e497d877111793cc6393811b078e) (q (ReplayFast.packedGroup 6 0x233c483886b11961f842d983c50e4e046c9ce953127ca1d243f7805b00be07f436e80d3064e054c9954187919e21ac34f87cd163e2fa41d683cd07a20d9c0e58bdb2a5e0e6209bc329093a2d5455b832903a621a40f595631196226c3f0869f0d1e1f449d08bff179e0fac05683c7026e0d5c1ae83cd07a62f9c1d681cd17ea0d440aa91d9249a4e6460441378d1e1f8434f8bff26e2105405681eb2ac6232c2d987cd0122160c20b8187181e04dc3f7814f25e215949118c0886532adc55c8a6b10d2074c0f585b30d3e1f4452b88cb06520d5c53e83cd15422aac1cf83ad015e4d3455443298d3e2a845558483015e07ac2c2868f14be0fac3f081eb0d1e1f44ab98489079a0f4c4df8aaf075a07341948aa697a347649cc4233809a08ca434c1d3278221a255dc4ff0a7521a60e987d110d20d9c1e683d3238e0eb41dd81e1039a0d4418f8bd115762d0c1868b5295772adc55d8c1518222fcc58f8a5695770c345e7957f15762f0a5e8ca6b156e2aa455c8ab315774e1c8ed8a568f6f162c3db4a578fb247f2434c1d314ae0e7c1d683bb17a22adc9d6886917ca0c345e048699ba62d4c5e68bf3182a055443488131575374e1ae830d0d1e374a5e8ca55154e2f4455a514f8d064f725e8cab714fa29ac3ef8ab915422aa44348903260521a64348875274a0b8c98642ef85de4c3252bd21b2aba2f44abf8bd1275a2f4455b849d03a607b4ab188cf120e21ac46583d103961f842d987cd229e2f945a98bcd078a1c9c08d953101561d247cd80c1063e1fbc37b839902f22c3452b4bd1956656340e98a7d156e295455a83d103c2558c46789070fc22a9c53587272ab61d2246ec59525990e5e0e993c1072d170e05680ab17a10e5e46e81d3282e170c1cb869f11ba559261cc58d0aee162461c48bd8ae222f262dd0d10b9e43721cbc1d327820e5a486d12d0b9e44e2284d21b15650e5e0e988dd072e1424a0b957f0b87471c90d836705aa55aa284c1d3072e2acc90d82d5238e0d9c9704397a42a12740e988dd18b6074cad382d10f9a0b541e881cb0736170c1cb82032782237436a890d0d36546410c821706ce0d5c90a92f30d3e1a7455b80bf0a11332e58f8be88a130214a26809d065a00842ff81ed0fc2173446588bb0b661a3c2848b0b078e55c46658b1f1621332e3f085cd11961f34665959aaae32d14ab88b46ab37170c2d98585030e04dc3f7916302aa4bc45f645098b861f345aa8be72b3614249788c08ab4f0d9c0e993c125c32374ad35215872e237490a847f0da948560e988dd18b6074c9e08397156e170c46e87cd25c2080c16a82d10daa0f4448681e103960e6c04293c114d62aa455c83a524294b861b392f3156e237452a92e1154d56c60f6956296172d0c5be8bc289e715ec279490d842e2c2c4864397a5e60e5aa95c7cd05aa1eaa1cbc8dd03a6316ca95835706ce0e5c9d655a7a82e55aa1cbc1d327822adc46e87cd093a07b4ab188cf10d6232c2d9914f179a2f945a983c70156046c97095310fde0b54168831f02aa0e5c5f9514f83da558c467890710d6232c3f085b3061a271c4e18b4317820f1408d939d2a623ad47cd80bf00b6017ca7b80cf0fde453c41e552b956e2954a95958d89362ad2a95c36706ae54aaaadd5a70dee2c3455c552b83d6558c46789070fc22a9c55a93038c863ad2977c8eb0f2d4b863f093032739243634d95190f9a0b5410b82190f561ebc04e928100ea243262dc3cd16630b54140490d982e1b9c2b285a6830f07ac2e381872ab5237697988dd238e2cc44868b1a96632adc3f092e103a623741e683bb075a0e7c97993c1121a2b8c58892ef164124360e988dd079a0b549e08629166254ac46e91c7121a316aa95d2e111ba471ca95957f97960c34608552ba5c223741e981e103a60f341dd83ad073e4f040428ab714af1f8452b8c1517e656345a94a57861a129c5a18bc314ae2f3a9d6cb09061a2c72970c8dd238e2acc04281d3278223741e683bb07a6078455b83ad073e48563f08a6b1552563455c4bad8fc22eb28e7d44d2b413db607384d89e4b164c3d44b31a82e56c255dc58d27ad295e2c292fe91df0134477490d8c52195434d869f275923760e9824b06ae09cc13a8a570caa1b2c1b383732782243455d93c7243607e41d683bb1e4a147455b8b310ace1c9c34f868f00c62c845718b1316221f6497085b911b93c9629b944d2b7e485419680130fe92aee31e8ab715762cc60318b0e95771c9c59180631635297e3ee94f2921b074c9e086cb06ae297c9e3921b077651a455b8abb03a6297c90d83bb075a1a7c36593c727824a7c0fc86af054a18a431e83f92b7e485479280131219297e0e98a5f0a712b861dd87ae94bf1abc152831d10b220ac34f86cb278218a4a269417157e56841fe950b14be2efc169860f15c12c8e0f687e1094629a2585c0210139297e3e882d707a201dc0e581cd2afe471428d4a5783a64f0411d83570c7a074c3478a5714be0d9c1b98b0d156e2c2c0318b1c96170c346e94a5fa5e60d5c0e9868f06ce486c58683ad156e297c55dc51d14aa122e5538a6b155a122c55c4a5f956e2ad43ef8abb12062a9c5578ab915521c9c2db93e494af0d5c31e8b0b06ce0dcc55b8a5700c6297a52bc0630946295a585c35706ce0dcc5858ab2961b1f348e74b0b956a) (ReplayFast.packedGroup 6 0x13c472355c389da3faaadcc40f1fd956de7f6901709ce391aad3c6750845568e3e686ceab371f34ab986ce90d31f7c2508868ab2750c416b558d8ca619348f355738c9e19548f347f78c2a139c07dc0d127f503d606082bd0fee01a2000c0fb000203d2a0dc62d0cbd0836a0d820caae309cc7cc556b84be5112ab2c3d3039e4642a64c7e303ce5322a98c0d1019e40da71ec6292879060e0bf81831c7946ae30591aa85d70c1c17548b78ad222da8a8c8a522a113ee0d384faaa330d74a9852f78d324bda268c73509a15116307944497231cf45c84b3f8c722cfaa5bc6712a314dfe1db937e91db0c544765459840251627e6c5c1296d045e08d811691c73f2c2028fcc8c6718cc471556388ce5172aadcfd71f9654be2278da2a3bf477c218c431088211242178ddca9e753cca97844108923702a97cdc7089e418aa79d07b20d6110c6e653a18d560f84a799390a2ab10bc83049bf9bfa26fa8a8d151274245541588db4a6b74d6c16582b91d754d6e6ce82b31af94bc65198a3b097228b26fed35b25e110c66fe8431088643126fecde7085a37f2a79c01f24914d6e16682b7059235d2978d2f11af60acc6cd52f185964d6a5c5c497171549ce24b8495090230b2751c4e91bc135ce6b982b51d4515f6978857d24e53936a798e4d09d638faa79c4ef09da3fcaa3cc4ff2b2549a6319824288bf1f8c22f4bfd97fa49a27eacfd504b63cfaa31c6290c32197a9d6c26b04b23dda9d0d15105664552181c1e701e20c0a9adc2b9059a3ae29a6c2651db94cee2078dc0a6573f542078fcaa203103c20391009b1b0b1c1578d8c9ddb013491a47f78fee0832758ceed04d609641318eb09ddb3d64753825b1dd93d6613282511eb14c2e3198244a607184c30a8ff2a5ff01340fe8071246931d67f88fe71fe63dfc63a8e3e89f700fc27d95b6a4d34bfc9348ea4a5ff09941288f4aa5e349cc27484f11fd54b8636d87029feb3fd49708fe89feb3fd4970c409081a3f927c1d01305663e0a966d3990a71490e92192b9a02249362078fe8a48710442068fee9ff73fec205840f1fc9488e29d8531024e146a90ac49523fb125c52051fba0c6103c83c51db8ebe14ea8b1c40d1ced3ab68b1825b04ca3ab28b1cf2104a23daa110c46d044144f66be84071afd3db63798f6ca27718348ff4ff5880e3fd27c4cff1080e3ff25c3cb87057e381c15e8b8699973b541658dac97b7332c5ed4c75856631d27c0c8a50d913df621784411fcd37c67bf82b31d9d374e76882b31f01332e89d8f89055e3b7260bcf7d05723f825f4c2b5227a3e225edcf7d1fc20acc7664b0b850a367252fc1e725fd26fe6ec8f9f05623bea4bec7d512f3038426a49198022007c0514869aa22190ca6248238c861b1a3cece9709ca39d2245c48b0a69170e067946c8afb47ec722448baaf6169a244c4071be1117e95c85c687b7078c99a4397851e0ed416b418983121e721c1d15f23b64c321c0c62728f10ca63f08e1919dd08b63388463084501be979806e830f1f5433982a32b7201ec0ef41618b2e1ea209bc6fb0afa4da2037c1d3278201ba069d24327262464228844d218901be434806f03a60e5c1dd82db02c2486c3e68ae12a9a1a7c34e869b2302034cab781370042169c60b85fe81a70eec1e881cb079a0d9c90d838101a638a4012833081a7553434e869b0f9a0ed40b087ab01a617fa09bc1d3072e1f340b087ab05b6568cadc86e70ac9034e3e687af182e1ba499d85a680df04dc434806f01a64e2c90d839f03a60eb45848ae30d3e0f1c5908ab70d1e1f645898b0f162216e42c687270ed6055440d93d682c3086416f413794aa034e03188690d3e01bc9c58ab7238e0d5c5558aa71542122c057822c80df01bc58d806f10d21a7c0698137090e2fea09bc06f16a221a403780d30d3e170c6098ab703d2074c34787d1026e0d5c1ae83cd07a62fec5e58be3073e0eb40e685b9078e058209bc86900de034c609869f0b862adc0f481d317f616e43ec868f0fa22f2c1e3813706ce0f341e9839f075a07340b0cbf106a205543b5831f23b20e0c43c88a30392117c08e83eb2732301a09bcbcb078e16e43e6868f17c6046ca3183ad07a2072c1cc831f238a54c443688a3039211740ab84150aca302a069cab300df21a40e9806f14aa2c8424e869f15c6457c467886b0b0a1f740f687cd0d1e1f445898b1f015a53cc58883eb075a0f341e8835706ce072c0e68b0f07320c7c8e2935b0a362c5a037c329156e04dc24e81d310d21a7c0c381eb2ac6232c44d87e10b661a3c5a18b49078e02ac9b8845f07d6034c5a2835d00dd034e34787d106ce0f341e983ad039a2d1c1a893e523b21c949cc8b4c80df25f44bc81eb2ac6233c483886b11961f842d98b452ae21c9c08d939d2a623ad41bd88d90e921fbc31186dd01a61da43b386f900de0584411418783d6558c465889b10ea1f840e988690d3e1f3434787d1030e0d5c1ae83cd07a60eb40e581cd16160f1c0558ccb26e2117c20a83eb07b6297c1a843db963e2f620c3c1eb2ac6232c44d88750fc2074c43487cd0d1e1f440c380ad26e2117c20a83db07d612244df8367079a0f4c1d681cb039a2c2c1a883c714bf0c7c8ec9387273215945f69163249926fe34787e126e210543e68b1f082e2f645f083ad02e64c2a244c1eb2ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x28fc8b2851b08da1f5ab16c03f287d30b62dc85b3092e30b2b0bc68909ba15442a7854924e6584c67f84e918ee585c2d8869f2946051c8ba846f2c311a2693986892c2f478ca1fd61718bd28fe31587350bfd1a26b098549287e58b467f84bb115e1b6c1ee84111a0e165c28f94410b66126424b962f0cb628fc629861f1a1a1a2433f8820ac5f153ca1f84111a0e49cc1f094410d3e16c42d994610fae1cd44a785feac5b16cc24c8ac6a87f153c9398411288216c42918d072bae11fc686844918be46548f152738ce258b420f962f08821044a20847f287e11fc3689272a87f17b4291943f1a0d58b6b16962f881a3432b16c5b50b6653f4b1686710bda510423f8523287d58b620884411a0d53f624c8ad4883b143427a854929fa17d426940718b7216d4038866f083958ae00b810aac53036c087562788de3ecaa20d4412c2558969088ce0a92b036ca4a5623888a3432b10c4411aa5587e0bb80a0ac3b069c9a5561b89e2000225dc5b50b6e1b6c25d5441881a51042088d06ac2f112468654418bca10346868449088a10bc62f8d0319ea01e4a088cff2c36229c47c9441034e06ac63b91ab19c1510603c85e5282233fcb0d88b1106620246868619191e5104b0b88f3253e31daa20c135013a00a401f8c7709d25102b0dc6db0b6a16dc26180d118ee00fc0d3809cac3310246785617857e32f2b09d6131a2158560398079107d12f62da85b701a212f2b09c4411ab958463708324a8ef1854a3b560f8fc6172ab06c7910c161a321aac0cd0196033c1aa560b8e0e1c3494d56098e661f5aa54c083295118e602b8638ac0f194c32685feac0b1cc43b1546f801e51ba8a2c011003e027a7d4d145049106e60dc92a09f433e842058fa8abdf579c546809514d5579e048809316754f36708840b1bdd3c569e68f14aa3729fc9f7c06315e118e631c83fc89930f8c2649296a6a70e449bb4d8b8d4246446c582fa9f7317b42f286609e3b184c9f74ec782aa4d4c986426193f657e44f541b9abce471caf7921b0d4207e42dd93c7095206e42f286190caa3b1c1de93c122b6098415080b31e3a31d6a8d919084c3486c1de85e504c2178c8e382e105f60bf405b824706d2034c0d28c751f6b2dfc55c8061164131d65b2958b0d163ed47dc84331f560a9c63a4fb99f720a9c8104fb59f6a0a9c80456039d3639e42198e8aabe70054059824723213b1e35093c7095206e42f282610caa486c76395f2abf31bec55b55f38d42178c8e382fb05fa02dc12383692be357c453f806714a957c6031806515e109868c08261084d330e16980a083734f1c25495fd238e1d84af786a127c2486c2dd95eb2be646448c081d9016606e42f785f90cc24bcc30685370dd61414af18cc301a53b1eaf880a101a52c1e0318b068ddf018c59046eb8dde1bac3eb460d8e6a1f5c377851a837316ec90d95ef278e1a848e395f30ec257ac8c880b31d8e12a48c095fd03720b84afc87d728c2198412583670e7e1474287860d21d743acb00cff11fda57fe21c8fe6a1d743ac7fcc4071ff143ae22590ea8c1b18349a881a501a51836357860d01a62d9416986130142027c0bb915b00520cbc48582bf21d639e4afdd531195543ae7138433080e43aa713c40721f51836713860d057e57ec27584f11d3557ee73c90db09c64352afcd21b278e1a848e395f30ec257ac8c880b3095246041c88677054257c616980d28c1b184c30655efa436471c35085bb2bda4a843ae86172be1098605982fc837306e49504231857a53ec13082309b1702cc15041b9837257bc90d91c70d4246fc25490e32bf20bf4af980b30bca18642138f351b16446aafcd18122363b1c6c58f349d8f0b3cafb4d8b85c21abc30a860d054a0af470d8b37086644e20dcd5ef05c21abc0dc8d8b1d8e183c15f860c9d8f471cafb8f0a9b1706e490d91c70d42362c78582a52bde0b84357860f0c1b00bcafc41b9a37e12a4af7921b238e1a8417086af1d8e06e4af38d8b0c1a57ec01e95f89b170b3c30c95f2837357bc8df84a91d8e486c8e382e10d5e57dc0dc8d8aabfb49643168fb300ae46426c5c60d006257e42278d8aabf3097c48541b9abee183435086af29ea2cdc04f80292bf206e4afdc44b1e5d57e6170824b04e60c6417d8859230220ac1088b649d8f486c8e382a5058a0ab415f95f71d8e362c8c08b3716c957de13a8112abeb18bc12355f385f60bf402782730c5e57ac1b58246abdf579c95095ef0c2e40a47f9844b204557be950921b238e1a842dd95ef0eba57b4af8c7150e321e8c3eb94610a3a19841b3873eabdf3fcc814844b2bce408a959c761256557b637286e30fad57ae1399282abd31d74ac455e78b9e46faaf2c61b0e35578e07f8107252d1cb6397872d0bfd4b661cf921a86e30dc496c55e189521b4a95ed2bd23ad577e8e385388b9b1f8c2e655dd8fbe129c2e688cf11a2241c47887450f821b1a2e6c1ed094e1732597c61111061b7459755db87f20164aecc6350fad575ea30865aabab572433155d3880e3fcaae8c149238d573e49682ff0d560162ae6c10101fa4a5c0ef8165261121563218b7a8603081418048238fbe208a176c5b9078e1a6442a82eca33704940a640f38072084c8cd80f2ab971b8ca0055c984ee18bc32d55c78bde196aae2c5ef1f6539367268fed2046) (ReplayFast.packedGroup 6 0x1a9a561c5b308da100c0118a5d09fa11fc30b86d30d112af61f183e107be2b12366ca5d08da100c01185b50b6613f461a4519a7b200e4067922c88e34c4c236c023184e13f42db84031586309c01184fd184e008c2e885232b120f42201c47108fe100c28c874109ba11b42eb81f70a6d11b63668519080616d42db847f0b2646542364a719236241cacb47b781e21edc8cb8783873e0d5c90e46cd88e21d045fb417382e61e0c1cc45b186ee4f3a28cc403262511c62018471262513ee2d895ec88e3100c26e80230b6216dc23f847109f6146429b8ad3092e312434f86d32bda185c2c987128a33100c01185b708fe14bc3ad84970da62ca227dc4030046137409a853708e71d6ca1f4471880616d42db8c430b6a100c2db847f00461d6c369846d892e3102201c5b5080611b42388523159911b6201846d08e316d42d994fc88db11b4206961888db11b40e7847f0bae1d0420184dd004616d42d884730a2657b43eb87a10e26185c36684fa880711b40e784dd004611fc20185230bae164c38b440388e211fc236846f0a3211d420f83e10e7216c401195ed004616cc55e85ff0c2e100a28cc7cb0a322b5a237c1d90b6211fc3eb8a7108de2b62538c51b0aaa11d2238c46d08e22b6252ed617186511b652e802315b229c43a9875b183e11b42014a7195b229c452e8ad908fe11ec2898c1fac2e307a3dbc58b269e1eda60fc5b10fae153c6194bf789ba2cb638b802295a3185c38946a78d4e0fd423d4a7180461a7c236823b0805297626e8a5d14e2008c208940124e529c62da85b314e129762da85b315a22974538c5231815297601185b114ba57b42da869f092e313a52ec7b9038e06fc2da87c300461b9c37b85b114ba29c4af6869f08da4e645fb9197092e2cb25fbcb1906ba2f82538c6e70b6229c252ec0230dce16c452e8a71824e30b4af64a5d8b6a008c37485f509ba14ec52e80eb09ba16d40788a7106ae0d748d48be094e3008c2da847f00c610442068a7103e6175c8ea914b1a0e3364af481ac95a311fc41f869f0046179c71e841115a12b6656c8d37085a343256cc42f088233d20b6c16d004d2b5e0ea846f0ac9297624c8a5c959b126456c4a5bab1a1f5a27dc499092e2b5a011c4fb0b6a16cc01194fc948f11d423b87d11293076428d44cd83aa1592011cbf7004613ec26689490d3e0f8ca208c1f242a296a4a4c5b70b6611fc23a850d2bb513362668bf709f6008ca2085b308fe2b3456283df129220fcb1081d5148e30ee3bb856492932fdc01184fb099a2b3423f8ac524ba252420894412c261f3434f8473293a15940e58ad12b32149c61d4acd88fe16dc2d98c470eee15940ea8497107e1a7c62244cd89f616dc2d98c070046133423f944109f62fdc2d98ac507be2b3427d894917ee11fc01192f5099a1f34a4e84dd2829133623f9441004613ec5fb85b307c64c4c28684cd08ea1a7c8fe929aa62716dc2d98c06a5eb16dc2d9925d25ea143460352f588ea11dc3e69348a4bb15742af87cd26ad2fee0b992f497ef13ec537c5b30b722fea4a4c4fb0b6a16cc60584fb0b7216cc5fd847f2882008c27d89490b6629bc23a83df159b588455ec499129d29bea208023129210442d887cd0d3e29bc28f95d71a66341c21a8d5894df1a7c27d85b30d11296e266929a929316dc2d995db09f716dc4a48abd0a522b0c0fc8abd0a5e25242db84fb0932296a27dc47f0bae2524566931309f616dc24c8a6e89f72af4566961308fe4c4c297802301e24a7c27d8c76959b25245664ad19a6610b46834abd929216dc55e8acd0b26164456196130b6e2b42566c5b70b6a2b3255ec9490b6a16dc566802308fe497455e894992921494011961317ee13ee21f84e5088610b42788d2f18ce31fc27d8d2c97ef008c5fb562188ea20fc28683f503aa588c2b24bf799ea10bc6864ac5aaf611d24a4c51d0046148c5fb944108fe1264b10851d0b6a16c423a83df0a260fd456289490fae588e3bd877f0bfd588620894410b621f3434f95d724e5008e0119617887e588aa3cc61309c21e4c9704023804630ceb108d02984f11fc9e34ad388fe07dc2eb4abd8b6e16e424c8abc8047008c2da85b7183e2b4c566c4991599307e2db85b32bb52b4e61380230b7216dc2c88ad3183e0f94b0c4ad38046309c2a485912882100cb09854f0b2616542e885b715a61a7c23895990a5e30ec24b8c32987730ec220844919fe317c2748c77007e51e261dcd0d09ca352a569c5b10b6e1f5c3ab8ac315a3126456986fb15a12b0e24c8ac28807104469084031a0d309e01185b70b66309c61d95db89322b3aa1fc41124e710346834c3b8aa2153c01185b10ba230ec237846d24e654ec0ef52738b62576261dc5b12bb5309e01185b90b6a16dc23f8c2308da125c3688c40804749cc0118c2723aa50fa613c02324e630ec6138081085130ee2d980230ba216d46054c2d8fa211b428d4c27804649cc6164c218b7216d42d98c270a3a3082616d1d5085201f422185b103be14542018c62804710340114689892e30ea011c54f0a9249cc1f084112882584c2d8868909ba341c67f84e918ee30b429285230b2a575c3fd84270d3e1f5c51f80110046042a3fdc00d0ff530b6b0b8c2d2c2e584ca2084110a921a2467f84e918ee341c2a792730b62108490a962d07c2)) (q (ReplayFast.packedGroup 6 0x18648788ee109d20222444c6530e591deea5492b708490066227822d1ea2015c029843d2066114481c8449206a40ec129862f07c200642e984250852179433a8fb91f9a2b122e9c44f087a40cc2289039089240d481d802b045a3d44129862f1c9e00cc667853d0a92153ca9890370696118c3eb83472c1240ac330861921e23b8427486db0f6e22b4a41434b8aa2153c3179181272212b417e85d31f521f5c1a581de84a711949ed422d889e00ac7278033089240d42289039087a40cc0fe822d00fa11943a88427230215242f68f8b2a6240dc7d9806d07ba40c402680091096222a116c44f044e094c1168f8b087a40cc22890390cf2020ca54854f240645f4a14829f075a0e62116c06d089e112481a843d2066094c2318459045a40c4026862707b207f40158e4f0066333c22890391f7e38f4425888900120fcc06495310a0e152437584da84a7113c2249035045a40c4257844f087a40cc8c08f8b00da01341ec81fd0056393c019903b089240d4667845120721b2c7df8e3d05c6212c4228009106e54c455185490496094c21195a720561d647dc422d889e40ec2249035199e114481c843d2066118492c801500aa10942a881df0ba61dea015c44f207600ac116475180fa1194212422d8ea208b2445ce3d1f7d1d462278449206a11442e79038845b113c2249035199e114481c843d206608b42a78751230a113c2289039087a40cc7a8822d0a9e465c3008449206a333c3bd845908c2119420f84212062189c0268a5b07e6222c426883316c2198caeb824b0c3251147704b61889e3d442289039087a40cc8c88fbf1c7a3e2ca14829f07320ecc1da85ae94b7141c298477b889e112425690348ea31b2c23184aa856317bc2f3865a845b1d44227843d2066114481c91970b4e06a42d28449206a08b466782b10ef61f5cad3846124451dee8cb87cb2b961eaa3a8c451089e40e48cb85a7035216943bd87cb0ea21eaa3bdc44f087a40cc2289039199e465c2249035045a16941f087d70cea10a400f8a5b09690ac637592648057113c8cb8449206a333c2289039087a40cc01590370a92499411686ea8057113c81d82b1005518062a881930b4d00ae227843d2066114481c8ccf089240d43179197229e00ac3bd8741089e112481a8ccf08a240e421e90330c02186487886531dc2173c5b08757294e40ac23182630fae51142a7882f0b4a2384a4d402b8056113c224903508a240e421e90330cc21864a3f8ee120623efc02580c104be55ac2e78831287614ea8a7c44f087a40cc2289039089240d40159197049609c47708fbf288a030441887f9229e51fc32b90310096173ca4b8068a29f021421e844f2066112481a82711f7e3b841658a9b0c5e08148cb83e108a240e48a7918723ce588ca425187999e461a54dc6c915360b628a7c24b089e09c47709445105a216c7df80c105961abc18e42b1889e40ec3178205232e10f481983e1199e02142ef85db0dae1b6c8a7903f0bfe49bc99186710cea0ac477091990cc2196c389824b0d5e1e1ca0494448ef7197c365877b0cea19e4b0491fd848e495c02782fc8ef71b2c317820507c21cb42ff8a5b0fae1dec46084a90b49465e227845109fe40e28bbc46107f9022606883dd006607eca5994b1011220a28b8c54909b1453e81d90f18c2e40fa1b8c73306e13cfe1b993ce9e63126ca644eed82aa0e940c54bd197a246a252dc6cb14b51c6e2f285f50e3538f617193c89b430b8ca7b4d5585aa4b0a698c5bf263d34162f785e70cc131b6287873e917f09cc61448a187760f4222ec6ed066906f620b877102be4bec2a388bf037a228422e4c4f8db60344a03438b87160cd2622c3c50236204237cc6f90d021e5a2a3c5cb2666151a621c43522ed30ce18280ab018d30b6248915e98571de43d74c2987760f32613c7db229d308615c8f94983f0a6c03d8f3097ef098c79f4bd7861a1a542e6c7e30b9a129ca6247fd83ca1ff25abc5ed0bea0ccc0964b2daaae2dfa223c447088a379a594c0d52c212c9606a946b2c212b6632886570bfd2b5e3e5851a95a736241578da094df1104537465d8be217a432e4acd8bda179432d4301840e0c02562c73306a12b0e94086ce85634d6c7d58f090562379a55ed1df0b9e034a084c01d001a0422537c925088610fc7094a698eb64b1a0ddc7e10c920d6c1148eb514d2240c0dd926c8307060c6b081811b4929760ff806d0fc928a66aa8a291a6210d46824a299a0a53b4636844f1aa9248e0fe8eec8f8716fc2e086888f7f184c5eb92e08f73034427487b78db61302387c4ad037212ba384d17105151b3687882108d4f2cfc05d86388ae716140f3936889f705a40f98595036111ce2b9892288df0ec47144403839a0f4a0e3c70f0e1217fa0e2c6a90fad06fe0f392ca804711fc2db87b9038e06fc0e285b50b721efc3e180230dee100c2378473184630842928523164a30a427d8b572b520d5c9e387b7243a1e9c61544fb8b7211cc20185b508de16dc61185230a3a008c23f84fa8d1318b41fc44fba59e1c5a239ca5d004611cc23785930b222cb20b6c17102d911c6979866088df100c537446d8c2e196a201c02314ba13f4011846f08da100c2d984fb0d3e1a22237ca5d08e211b420180230b6611fc3668abd09fa28a4561929b2c42107c2ff873908de) (q (ReplayFast.packedGroup 6 0x199405689e88ccb023c4a085670cca259498f89e2824b0da409291a68ccb505434b92e70cca05544f346978b6616dc2dc8a1d12d2149450b4665866e4b9c0f29415003617c433288d712ca2bac34b8879133e091c4d24879934627a461689f08d2f0f143f781c9102621e44f389fb12420f14a0a82e107aa1dac1d28eed261a4e1c19089e9156e1f64393943323a6237c34b91c88ccb0f1419b92e703ca17e400d85e90bee17c41ef83e310f6204408a811f0cca091c4d288ed12ce25ac986851b05061f4417d48ed80360cdc2f8824715d617a400982230be2198447649a58bd217c400989a712ea2bac111866117f9268e08f852513d9267e97989748ccb4bcc4b2408f93622504a0a8665037226944f881770042004c04d856713d2023c0f283e10922267c1878dab1b4e10d46da499f87c20f8c4d383a722be233440a8eed19e6267c5fd89a2934b19940dc8941282a4bcc50889a500c625a2508c06312e126960f289a5074e4bcc047856707c20f8c248915f119a20547768cf300c625bc5fd8966934b4bcc9aa81b9140e29244ba84910d424a849ef863d149a1f841ae8b048ccb25040bb80210026026c04789f7062636d434289fa8cbb05dc2d545cb82ee292c4a08021002656148cb809b28fe26c4ac4865d0b9625c403089a48cbb0da4a4145cb928205dcac280210026026ca3f89b1282a05dc99a94852b12029404781e50ace006c2f8948306d6197452285cb119a234440a88f1258a1994714949111db2ff44ce4665933e284450488ed0cc9520e05285f9004a00842fb8331290556262fc80250bd200842fb801326aa0cc48b594839c520a848a8547f82ee0084009809b0bd200842fb8013079a0ec4150916b22a226c299ac0210bee4cd41e983cd039e0ec415092a4a66b17e401285f7266a4d541988e2929894cd601085f707c20f8c99a83d107621e94150947f099a4a9299ac6a1039e0744a4191910fae0d1c2fe519782ee17a40108013077630a41e881cf266a464495082730446465a99ac1770042004c04e9588a5cb079450e8a0f12e228ac2dc80ad07860554acb92e52669565e1ef83e302360474502ca05273228c2ac4d585282a0f8425891deab0b05dc01080132ad70274aab55598776486aaabc3e1157953f64a19399129552ae575892e949753f4a554a45aaae29143f18a4aaaaf1f7c3f08a42aa5307c41de83cea9fb4f04a5954c5a54209cc6c554b38042004c04f9356a20f10d488354ab8042004ca53c09d26ad526e1dd87b0a92f278c4f48965015a3112a42c491094e28824c0c98127322622a41c0210bee1f343bc82a105f951fe012801b004217dc2f88d8b054205d412392a5039e07740ec83d3068e0bdaa35c3e107c652b2243c49d090e2872a31c97f13e227bc55b95e7190d517e350870f0da1510620b89ee9c530ec4ad98e28a87f0244776543b8b2a4d7aa19c3a527b9505635583df07c202ec23e540787be0f8434f847ca16b0f8c25c83e521a510ee34f847487db1f2c91141f793d64ed449881f713121494a0341f78042004c1ef83e1282a07dc2eb84a9013a26141f283ed1bb642d421d90aea82b24c4a03c06312ad4d7e0b4935ea76b07cc1e853858b0e15c451e5369a1b24d6e20590b4a6af0f84069534f817645ea8c5d4db23b2038c8c5534986d60f32999c36b0e660d440e691e0a647178c2f7864d1585295e24d868308bd21be0f58a5710de546278dd15d26b936066c08f1aa63f07d41b483d2a62707bcac245558fae155497a42ef874a0bba97ac6eb09b14b2e1dc82dea4ff0da493f41bb8e4e06ea963c1550b060e8404a81bea57b079c2b7928aa4e71554282420b9dd6082a936cb73062a2ab2932d54b163948569ae9391242949762f29432a45b4d4c3eb5071886a41c290ad18105f5468e14982d6a32f027416f51878e0e1c342ff517d8772493a35ed17d0d7a54a28bed0cd0d76437a8a7d35d230143c639890378e7a0de2819c2ad05c619b49da800305151ab63568fa4a0630694ad0502b87764a727e6c441085e430a129c5f504a52e162438b849f171b741934f518d4201ba727c2df00ee0b5a6e7c37d28be0a32610c1e70ade172a5f4c6470fc6128495e4b61893e4dca562c12527092a6e1cf8d9723462fa2489c39f12260aeca87491392263b741638db494b71b2436748ad8e7a5562445c5491ed922260fa919a90b3421c6108dce84a70a4c925402b81c2152427a897922e214442fa802a845b211442c831a8033113c1168f510032112481a843d20663efc024840b04a640c4a098f8a84a7095c71e82e3108a20dc9da422d803210f42279033089240d41a58089881640c2019c4290ef652aa015d20303bd0066227843d2066112481a822d1ea20d2c8188451207240ec01582530c5e393c0428fbf058a00cc00c80150106091417e86cb28c62a6a00cc0190111174e33a854f08510226227903b0056393c1168f51087a40cc2249035069640c47df80330c5e091412385d30ef500ce019824b04e209cc770902b009602221a5c4610c7100662278fbf045a3d440158e4f006640ec0228019049609c41398ee12056022609d80f480330064227822d1ea2011421e903308a240e42249035207600ac129862f040a393c1f08ccf04861dec2a4854f069640dc231841f0b9e12d43eb88890cc2) (ReplayFast.packedGroup 6 0x17dc151845f0026027c24e849f014a0a141a7449f820617e42f483df07c6456497985a707a21c640e687ad15ae14d224ec39f077a518c4a0434f935224dc1a78993093a06ec4d94285a52a00841bd85f705460a144e58939132a121e393896e850b0a14242893325de08a479c8d8d1ae5121624e81ed2b62024c46887ff1865120e010837b0bee0a8c22f89b7258e485c4c3445f8042004c45083bb03e2027416d41bd837a040c5158571011e275422f843b143a2274243895088bf023c4ea802106f617dc15185710bf217a42f8801308fe227450e940712a2073c45083e5137a027c0498b0a837b2adc08183df07c20f8c0de894b08be28b45218a3b116e28cc25a8a4688bf06f44a59415148a0f0c55b845f0b6a1dc42418a0513aa33cc4a887c9061a127c478882289071dc42da9415148a0f0c55b83df07c215ac24d85c511a6120c46d868f096a11d2241c7250e4e272c3f992ee88bf040c1ef83e1144a28e44e9894d0af6126c1868bd70d2a07b48b3845f087a113c20590ae837b291408184590962023c2418693090a06f45128a3913a625342bd830d03da4dc48b3845f010a2322241ca431476275c2418878837b22f42b58483037922f61e18ab70206281445e8a2a929729141e18ab70206285450e8a21143216cc45b849b0ad21dc498685c50e4e234c46d8695011e273a1f6c3ed0d89250e38c87aa8d8b0f841f18565293e1572251c4f11bf2069c743447189ca38221e7d12f21b6139489c435587c215c420b83e52181040e55b8103263e0d52081c103079e27c41aa852108e2128c4a5447182060d542908a01079e27c41ef8471216e1b14a0a89d103764bcc4d046c5879e12b21aac3cf13e2268c4b58a4d12d20d544b24605914e4fd21aac47f1dd2233c483886b11ae07ac1ef83e327321f842d9878709ba250c08d835d273a33bc0fe8049005a12b4a8c914906ba0f7c1f193990b7e0f54a0a94070d3e1b1443d80a70fae1c7c622874906aa1b74302870311f2217c3f2815b2589250e031894292df19241ad8b2292d3268c52683df12d60f841f18a4727320f3c4f887e102062c149dc8f9b0c7a25a477488cf1196241c44d9149140627fc98e91bf139525a63f0896f12d215ac2e288cb11364c748d34f9b8daa2936a5f8a4d07be42da362c3df07c20f8c3e587cd0d8933be0f58f9a949b0f3c25a496b8a720f3e2fb85f1020614ac2f485f90a3a25ac28e93d682075314295810313e10efe0378474820712543f08941277e23443ff810303da024c6198a4c8207520c49b89a3160a25343f094c50042004c1f0856b0b8a233c483958928824e4c0f0809d02060efc1e786f706ae33baac4c9a3298a14ac01080132b11520e4d194c50a56008400994832b13168c04e958908e2565c1f084ad23bd565e34f86ceab130f7ca5f94fd896a42daa41c1ed13465314a20c3e101a60084009809d013e07bca2083bf06ae0f3aa20c3290dee526a954cf510d9d040e1f181030b46141294cd2a90b912c162cb946a946b16749e349a3934627ea451c3df07c61c9445149a3956e5314526852b13e228d43ec89a3253225fc58284952b06233c483874d0c920dcc4ce5299946a1f642c281e72532233c483874d0c924bcc4ce49a38a5627c451a87d907c20f8c1ab8b0512fe16140f3929912822c7c4f3809117f6268c64389ee960b14844f685b729062c141ef83e103de040ca2089ef092a560c465889b11b24c7434789e925fa11f2a62d48512c9520e1f083e30ed6520aa42c0631281520e3b489e717f627ba51ac3df07c61c943938a34a8ff0d7c55b44718bd217c423854418b324d7a243c47f0876121a502c3df07c61c943938a04a7af018c4a55335ab2a2af2948c3a525214c361ef83e313fe4e6450b52ef87be0f8ca7e52c58e4e54647c5874891471c9c45149cb87be0f8c4e5939913a126061ef83e30e4a1c9c4c052bba5de23328d3c08f12bd3f3e7e58fcf086a3f5a8cbc76b0ed22832714c2df05b20eb41514cf38d261a5450e941513a92766186808f12be2bac4ec4c3b81222542616c09122cd2c161e38a4d811e2722525c1d70fad28d64f18a11a73227b2503c6152a19269e2db85b5098526961e2836093470e7c9e7424f8e82093a088c025002604424cfc02f0c4e1b324aec271048d248630a82108467189c11948ed8ec61f2c3d548df880e37aa451ca07273228d243dc3c5078e272a43cc56b11391b164a4847c8d2f0f841f18c3a8d0b0a8c16d443b87be0f8421d45fd87be0f8434f84a908e9164e2c9946a8b9717e4012859f86624dfa047d4151496250404785cb0bfa25fc4f489f70926167c4ce83150d0a23d49e089f713d21a4c010801313621b144fd85a10d2d1a1624980ad0ace234c4519213257627c42ca94408b3f25044fb941513d2124c0f885f90bd2485c9dd89fb0e2a4f044d883130d0a404c814859f04c11a5e258809f0d2d17f619b897f0bee07c49e0915b07a6362ca6285fc8b97023c2e58a4a8d2f0f848ef45cb8b9625fc34b89e306d2259234bd17d0bd2004c8b580210bee493c0d583af054245444d9931f12b919960f893ba8b971a5c4a0408f949625042e58665011e1a5e4f1935500c22672047c665011e4b9c4a0941513f6279c08d83c503ca159c0aa83a513d216e405687ef10264f5a332c941282a)))) (q (q (ReplayFast.packedGroup 6 0xf7ca0a8471014a2adc08185f9003617a401085f70be2004c1f187e10b8a232c46887ff069e1c4c2d292230a621c7c3e59399049221eca598307010a02741d98a13232e251415189cd0df623640f680c705ca3eea1d9c5f9004a0ecca8443078b6a50541f083070a82236498b845b0df613944ed82e91ec1116e86e84371c290d3e092940703aa0f7ca0a81030bf2009401085f707c61c941a78779090a0a7c1ce845b066112163bc83b50f550d3ea0a80a5156e25144e68485069e26d20dec66f13d2167c20b8535037a029450681030bf2009425c85a6837b2adc4a681bd13760294506802100260f843628783813a4e4a362c1ef07660f42337ca39082e28722cfc1030a7512e62cf85a4824b04944fb43e7886e43421eac3e308bd0d5643c858706aa2642183c3e107c6443c86984371c15049623880a5020617e42f4812507aa0c1c1f3946b141a15c438c866e860f0f540928471014a2adc08185f90bd21c4c1838a1287cf159c1ea812508e20f8c25c857d07ce03ac55b87df014a0f8c2c98caf0d2e283c4c1814f093646d4048894489731e9c1f395b30d2d116e9cc853087cf040c90b86c487ab049408185e907c20f8c5fd845b07aa12e41f386c51aee4dfa1f3c4b907aa0cdc1f183e117f611c408185f90afa0f9c2d3915726fd12e61ea83e307c22fec23881030bf217a438985a50b5a15f40d3955687ab0f8c1f08bfb08e2040c2fc85e907aa1c4c9c2866e87ab11c408185f90bd21c643bc83e307c22fec33783cf07aa1eb222dc1250972116a337c3e32046405c2728fec89730f8c1f08bfb08e219bc25c89ee8e4b040c2fc85e90e311b161f085a70d8a3f9c80484410b9e4002362c6c51fe210b42e790128d8b0f847be84350b9e3fa2337c3e107c63fac24ed003086a406a239d0211886401222dc9e307c60f7c50843078df61a0c814412588e2029455b81030bf217a41f083e3024a1c94393830717f6116c9c2871311461bec341849d2236438c3c185a488b704941f1871f02060f7c22d9222860f0f7c1f18a0b273227f2092cab70fbe11c405283e107c611cc092866f09360c1c362857b0b8a2fec46789b5120e1e5c55b87df2b491e5e1ab8c2884c3029413046c5824a11cc08183e1242e0a142d380d2860f0c1c189808f127119be04789d5061a25421e7c57b0ae228e2130c9e7076a26c2092c473156e1f7c23881030bf217a41f083e30e2604945fd93850b4a1274524849b0b8a233c48383cf0d6e09843a243cf87c60f3a24ec6fb2b6904962fc85e902061c4c55b87df08e202941f08a0f1426160437d86832236438c89c81250b4a1d94362447388b6555c23880a5156e0084009921b238e0e7c1ab84731426456c1d680a288e71a0c538879e88b702941f3808f139a486c18383bb13690f9e90d83d587c20ed41db9334814b0294238418d87c2446a092c581085a10d495d9582814b208c2fc85e902060294389837b156e009400d80210bee0f542f883df07c20f8c37d8587024a0cd404782a304920f9c081818d014a16bc4118ab70df617e42f4871307c2116c1f4d52724ee431c21e8de8831b2adc052818d104604944bf837b004a17e419a85870df617a40818713003600842fb83d50be20f7c1f083e3011e0a8c124847307cf446489890dd21fa41647dd8f750dc203541f383e90c4e19bc97f447387c2173c8ef845b83564562092c8230b0e2adc37d85f90bd2040c0528713024a0f9486e4125824a11cc1ef83e32732208c2c38ab70df61f643b5818d0bf217a408180a50e260f0c29a943b131216dc24e88d90d1e0f7c1f085cf08ea26141f2845a8a6b0f7c1f19399020614c2092c47307be0f8c9cc8ab7031a040c01283e1130250eca4e81250a691e0e21a842d121911ce1ef83e32732208c55b86fb0fb217e42f48103014a1c4c4f6847313dd127637d87d90ed6240c48a93950f061e6a239c5870ed60f841f184b908e6435c88988bb086a24543cb448b86ba56aa1aac56726be4e120c6c355074a1dac052817702061f242d688790bf217a43898ab70042004c0c6956b06aa0e9455b87d902aa040c51581e72a820214245418d8fb20f841f186fb223244c486e879b086e139c0c6891e86ab02940bb81030f9216b443c849d020628bc0bb802500260d5408593e312e90d560818a2f147a14941aa48798b1a16245174823814a27ea3e4c7c90042004c0bb94a68f9300840098177013a1f241f085cf23bd1f26052810307be0f8c1f6449fa13e428484a843321551276010801302ee0274245c103014a05dc2d79356814b02941f18caf12fe127408183e3014a32bc238946b0ace1a5c0ea814f0b260dec55b83df07c2122c29a847d2732127c2d987e103ce49e446b94971281127e4a8809125c912760528593156e12743f089f0893b02942c989f1258e40ac4d84471820627aa052c0a52b0a27bc08184710ae227aa238c47108fe27bc3b885b5014a0f0c55b808f242e26044bb889d130a17f4498898f0fbe0c34321869511250d5655b810307c60f941aa90d30972285c2fe92f1297e190c86c44838a2e1cfa238c0a5259e0f8414291de88bf377c2388e00850b0084009809c814b0dec55b80a514720a144dd834f804217dc04782a308bd0a164a681bd890a023c4e940a5837a2adc08187e1011e120c45b802106f6) (ReplayFast.packedGroup 6 0x8c66245d7804633ea2e5c0231a8116860118d3e8b3f008c6684593804632622b8c02318d115060118d428a6b008c695450b804634f225cc0231a8912960118d188947004c1708301252d124e0f3928a84031f749a041178402045a248c67321fd123e3f0928c89170a945d444818b6e4d9a238c2631eb1116e95b8a8888af06f475282591d950f867c18ed487430ee400fc01f242e0f841d089ac880715bc47d43a18412081c00f92870742246420143a78fba47d219fc02319d10ba6393811b078e16d40af81c911ee21b4174833e803f27e48ac83e112f626b41d3801e88770dd41e641b383e206ca04dc209040a49fa00fc2a5003e00448ac809b08050e864d689e5074225ea20bc1cf07a50c0621d89c50602105c22b84b0887710ec4cc89c527c2081c10282f9039e1f343ea91dd040617ac9dd95d704f5115e102820723b910ee4e28205040e47744e2830108ae116c21d89530922287a22dc5eb0be6092c10182050cbe3ab222bc41704060814520894f062a479421dc417138a0c0422b843b129d115e20b89c50602129c2498a1a8877123c4a3430181761aac18044178bd62714102935d040e47749f082f9039e17ec9d084172b7e477c4e2820526ba081c8ee82f9039e173c9ba4417895e080c10385d723be50bc8a244038406081c2018417086335ec1558eb8882f0a9c15e8d9a8807080c103938087db56fcaa643e78a260ffa1f1c40306990f86101820705ad0f7e355939087ab14344964359807618441ac43cf87320e5433b8bd2876f561c45a850a87671d4c3eb4355834e0d3e03c92ea84c318543038eda844b004c3be87812c0d07de31389228307060c94941318aca157c3bb85ae820704c439e837e811f36ac7f3844f20110086203840b2125004e00980651281004e009802113e256444ce40138206023c00989411392191c5eb4103811e07dc009810300420f7c4a0899d13922f5c1ba88e283ef004c4a0830d1391006e1ba8c28802727dc0fb802106ea023c01081f70cb2004c00d85f1049209fa0fbc26103ed004e010836b002507de11281f712b108960338063126507de032892e804b0b4c9a9401380421ccc009834f06aa00944e08659044a07da012c3cd075a00921aac021011e0d521a7c021011e0d3c1aad295080604921a7c34f04c2008432c897300c625521a7c021054a1ccc0098763044b089414043078a5e12d2142cff7080e3faa081c02115d600841a78307011e0a14a4283570bf217a42fb85f107be257c4b9892f0d2a1294081895b277630a48be81f91ff625d44ab89710c7a1614a644103860e52144b9892f094a023c4af83570206259c3fe82eb12ae54a44ba4103860e52144b9892f094a023c4af80ab0d2a0a141ab8103022225d44008956869f0c1c14285e90be20f7c32f8ffa860f0084a4294ab00422bac183948500ca2562183c021050a0f7c32c8ffa850b52141ab80210e8217e42f485f70be2023c57583cd125e257c4ec8309060a25cc4ac895b0cb20eb413f8025228d0986575802083ef19643b141bd84a22fda0c6c8711055053e2078fb0804b00842fc802506664cca092c73306a504461d7924e82070ec41e640a58e4e122a010c0a507c20f8c092811108fe10ec0108bfb09022822010c471024a04442fc85e9020606343898355029e008423f843b156e0f841f185ad037a07dc221826122260d3c6ff426187c20f8c27284a283ef0f8486386fb0902288a0dec18d020611c409281110bf217a4389847f08762adc216842f060e1bec871402188fe008400983e1248209849a1842d013a378a0c6c125022211fc21d93b9022211fc96783e1050a10c20a7c111024a11fc21d93b8822311c408181f7037a07dc0a78471014a2adc08185f90bd20f841f181110e2609842d285af17f6284c37d818d2226431c93b834f89ce069c7464111829e11c405281030bf200942f483e107c61c6413083b3217e431c2748e6f13ce4ffc08884851bba422c1a789b087670f94238434f87c20b047f3426187c20f8c860910f09ca44620fbc14f08e2040c2fc85e903ee0d3c38c8260869f0f841f1834f0b9e4304272910e869f0f841f190bd09ca4412130c3e1221a173c88c414f88e2029455b81030bf217a4010801307c20f8c0a781f704c22fec2c9943b0e26284c37d809d069d09860a781f7024a17f42388ab7020617e42f482610e260c1c37d890d086a316a1a7c45b0b9e0f9c1ea4307947a105c5114261814a04940a785fd060e0984aab85a1020617e42f480210026028c38c8484860f283420b8a0884c307dc010801307c21e0c1db93b483ef049423880a50206159c2b8858906aa07dca358a0d076e262a0a7c4710206053c0dec567079e51ac1aa414f88e202941f083e3037a2fec507830707ca0f8c1f08bfb014a32bc4c181e70d2e053c3bb8ab70fc217144668899102a0d3c2f485f902060a941308942869f0f8c1f08bfb1306006c00989b52736565404a8d9d08ae0adc0c5430787c606f408183df07d906f62388ab7020617e42f481bd060e28e41a783e50e261694a0f8a3c860f11c405281030bf217a41838a0f07ca0ecc3bc84b90b4e0edc4a144b987be008400983e3216a28c49cc85cb131a027461d9538876711c455b81030bf217a438985a5283e2922183c5b5024a06f4a0381d5014e)) (q (ReplayFast.packedGroup 6 0x264e16894d0931f1b6c4a7498b8ebe0de23cec79d13023a642758e729303137c2708e7a8f3b1e7474e4979868e0d144b2897380fe075a4b8c7332a85109621384250cea15824b6c2f32add24566d9840f1b4d1b9699987590cba2452371c71312da1b8c37286cb03b525b6ae387129287183c107405d80ba250a486c05d1219245e02e8916876701741d9420b80ba082a2aac05d0aa925ae02e92f492cb0174916496180ba461243dc05d2941200602e8c1e88bb017422e402b80ba00aa0e2c05d03891ffe02e89788c1b017430647eb80ba25b23ebc05d2bad1f4e02e887a8f9f017463a47c380ba3baa375c05d0dd51e7e02e95ec8f2f01747d4475980ba582237ec05d28c11bb602e94a28cbb0174376463780ba4e222e0c05d1001038602e80e085ef017417b45bf80ba46c22dec05d0c6d16ee02e879e8a7f01743ac436380ba1e5a0efc05d2331077602e91ca81af017406b41db80ba1f5a0ebc05d03bd074602e894307f906b632e8caa81fb17bc2f3865e8117189c412405d811601741ab89611452076c2dd85bf03a21f4c0178263035a03f426e84ff09ea053429c87410ec61f0c4c0861303ae4fb207ec1ad00ba022c131802f06ae16ec2df87d30a6214cc3a08763026a1f0c4c08613042620bc470887306c60cdc07e41d792ca1b6c2038d1c81fb022c309805d06ae499c4b08a290b7616f42d285a70f0e03f437e86d706621ffa0d6c1ad01d626744b58c6f1a4a103c63041ad80ba0d5c29f408b83ba022c648405d83ba017464881dd00ba022e4ca8c6f0f86101c64a405d8f9e06b40eb85c1131e0f5c01781fb12c228a42dd85bf081e101c298853918de137427e84f5026a1f0c4c08d1d18fa034448487f701ee0174402808b0fd517060d685c1081e101c63787c318c9075e3b08992835b17043e781ad03ae349463041d78ec2263c63c41ad8b8207744b08a290b7616f40d684dd09fa13d46308d0f1a2647fc68091b312ca034441794b111c2498a0d6c0eb12c228a42dd81d103ae16f42d285a7077a06b22e0c97313161f3c0ee897118de17042078cfc933b25845da8a288b8316ec2e084ac932b103c648497192e2324421a8ca092e31d844c78961145216ec2df899518f225c42988cbf026a137427e84f504be47fc07d8d00932b1d844c787c312c228a42dd85bf080e25c42988c7d026a13d468e8cc104be1fda4c7c9611a1228a24c5d4ed19ee103c63787c3080e345a4b9c5bb0b822afa3eac15725791f3e3e78c6f081e336a3e7ccdb0f86101c66e41dd83ba533229fc1d103b605342dd85bf131614ca0eec53f04ea264c29f8cbf03ba1f5413782ff04ea316463787cf0d9e25cc5e682e3196a25ee1688bd30bca489a3e7c53f04ea1f3a29fc98f0a7e26543e7cc6118de1f5465f86cf12e616a60608ab48a7f26544c785a918de14fc3e7804125624f9c4bd8d0f19c61eac68986030f22258451485bb0b7a16ac2d2817709ea53ac680499985a248aa4cac98f1327103c63749918bde1c624c7c76112c228a43ea85c10cc64f6c368498d8ec257aa4c5c96109fa28a24c4c2732969261e0608a8a930b06ac2d5489f8016227a4c1c1a928ad260668984071a5125ae4b08a2909fa25aa4bfc02f04c61efa2b6c3a10b0a15b45a7497b806200b463c495d8c5e25724bbc62f0cbd14fe155853e92eb536421549739a1e1adc65f49718b7616fc3b0853892df184c69a496b8eb64a123ffc6d70db61b749308cd2818f23443ff80c6823b047467749698742304a4b3c00b289d259636d86dd1a0252e4667496192c2259469c84331a1d2596225843919ed25862de85c123de2584687845118c12586225844d18e5257e2a7927292b74c6c4acc7c90da1255e395954e8557186415549558dba182c3c8866d0e0623e4421885f1b9d254e06d903092a304ec627494f81a2139c25f493d8c2e1d7465843ed8b0215d460543a18b1a2d4204dc207040a080c18083ed127a0c241d089ad0136277c1148f371d4a0acc7a6409b81360fb449e806112c10fb649e899925e6018c4b043a187420fb24a6c4511fe1252e3ed868316c1031e0f680c6928f07942c6943e928b160c616494380aa50924a0c163035d24e60418679053d24de05c8026826f07b409b42ab84ea4802116c2ab045a4f22499c0d1098124c62898a4a925f1ddc3d5492397a218e45c849218fa21d8a48bc5ff122e196a106c1fb041924662c08a56922b19dc2ff490d8c62576247dc627009a0b8c1f991791545004e009918691ef004c99148e380264d82129c01304a523260098ad8838f004c0e348bd8026588a45bc013147d22d60098ac282db004c0b648a38026566a44ec0132bc5058e00981629133004cab9489380265632396c0130e5921ee00995cc90f3004c97c48718026582a436c01325351fd600987f48e3b004c38e482b80264f4a411c0132611200600991cc8ffb004c92447c980264a023d6c01324951e7e00991428f2f004c90341b7802606da3c1c01323cd1d4e00991608e4b004c8b240278026009a2ffc0130bfd1b1617982d91f011a5e15e82bf1bcd19be36e8f1c8c8f033c36e94588403079c100460788fe29ba2fec1eb17d105863bb81608bf300f4a3b45f7816e563a248d1af092117c601e89208717038c1c545eb86d22222012c0770049008e0118c828bd3) (q (ReplayFast.packedGroup 6 0x2a965208a2288032a94152807708012a9615480d922ba4ac45114a518b5e16ac27a8bfa94874e7c585840b16d60afc6bf470fa6ba1c3a189ca5106262be251ecddb0816379250ec34703b5286e50d8f0509de3c2a50dc4ed09e23cba4e8c9d109de13b487182bf1e1527464e88a11943644e244ec4ed0f3921663ce84f124e920fe3be85fe8e7334c439c85fe90472f9c1ae8b208f775264282850f0a711a960f681370f762ba206cd2a101b1132655b8bdd2a2e3002241cab716424e945f3441787220f02156c6eb0a09036615482a50906036420b9355148619940f883af242e09fc0e98239046e0bf415684c9135a2b62264c2a503a60bf405982e10602532c44e8823142e192c42c42ad854a074c17e80b303b20754170830105520104a729231034a128c2f38aa5065e192c07482ad142e132422d814e855b3e541569086829f053c156821a882f036424182e106020aa41528a4304fe08e420b93bb0396073c17e818f12421ff435292370781105e15281d3082e0bf2352c2e10602074c352877f8026248206cc2a50906036433282a9075e287492881d326aa0b841808ac3238e09fc11b82f115b21dfc41f892d14790366561827f15860a942419355055208e4a8280d90c3645ac006935325e60bcc17891c705c20c0415482a51422192c0ed879f0e5a1cc49378299125a45ec1e084b3157e1e9c49240d9854a120c9aa8ac32a0a08e48e380d915ae07d40a6953b29f92b5e8e38a110c96581449694fc81b30a9424193551586541417991c705524c6497985e5247e2b5c00e80d901ba1f2c15083b115b2581494f892d0ac22c14585c2c504352c16154839f16d62a2c9e6878f16be0c4c35c8a7915be4e9c56d4ad98c96284256bd23f003a2592561c2a9054a0dd40e9848304de0bfc059935306e64d8c9ae8a410e1e42da545cdf5080e37a2544c5ed143d284650882c51e1d29c6020952294df13dc62e4a1d943a48c2531c4e709e2383a52bcd631ae213946b54a4dab5a3a2a524cd631ade10d46b34a47948e13b4277906c948f419c2789082948b13ac72d4a4384de0dd40e982fa948324341fe4a3f947e39dc2038e80947f103c2058e6c8e7739fc2038e748e6f1cec39b85fe8907120c1404a3da2f612ca512c4b3157e2e1a241c483144928a63d181da890709ec11c82a506ea074c9aa82a929ea28e40ca83af090628a251dc2bb021a26e2241c3c905e225948fb81d70bea120a51cc2a5014128ce71c8e1e946317d419a4a2f81760bc42598abf1d7d28b633a81da8d2f1a5c8b94a2b8a221bd2514d2b70c7226aa512d39f081e1a5c76194d294473c5415f821a944334c49374a1f8bea1cfa50ec5e523ed26e64dc8d5f058a38b23aac75503b5286e27884ef21b504ce00e81329433145c29c4a17942e2ab41898c02942f57e460a83131571284e1c781d68587145c09942c1a9fe545a15dc9e706264992154c2bb054a0b0408982a885830aec154827507990aa61548a1305860b046f3840f1c2d17068d4853885530a9415d92270bca285c5e986190b820aa41618fbc942f0a9415d9227031e0104a7a809e942b22643d74a0f9b82101c6e14a0d972214e22e0ca0d0b82103c507414f9f42101c0a74a138b820b146eb840f1ba127f60a0814703ad008601089fd211120fe41f8639216d284699d8dca941f0ab47ce4a0d9f2e0ab484a4a0ba302477a504c5ab0b5e22f4a7041318262169a15dc2a51dee0aea502cf17080e3c22501c1d5039e06c231bc7cb0ec516fe9e1840d08223c1a1e7c1a1032e075a029c07700a64d2a15dd50f14060afc15d82a71f3e0af46ec83cf054a16fc84a935d080e103484e90a50c5a0ff4afe953b1f66002c53184b32312175431b45bf85e24ecc84a862f00ee1854203909d07aa54ec85385bf1cd6139c06880a102ee32aa501c2bb057e1706a8a90ac80a701dc2df819b00a617024fec40f213527de0f7917486570cac2ff44318e5a0d8a1e7c2a5079a27dc4fe83d122b2072ca8784312b3a2f4c03b829b231207741e7800f14030d0c4e04431a2b227dc15280a1086127f64fe89f7079a0a94a878a0305520b0c5008ec4940727dca8789fd079a0a9477d82ad1d722806ace8bd30bda179433b853f0cb527fe3cf85fe93fb27dc4fe82c329a527f64fb82a51df60ab475c89391dea10d477849fb8a2a0fea218c43105520b046ba49f793ee470a4fcd41904f527de1528ef693e316f412449ef8f86027a4f6d24f014127ae06d802693d31e3c3ca8fe293cf2ab452a80f114d510ae45e842a93cb2adcaa38b0893c731549ec49df970e332c80949db9b0a4e3c76c49d98e4a146a4ebced51b5a0b1c7ed49d5917a15724e9c7d10da105d60ba81d693a30afc1568ec0939f374c7fe42b39db23e141599020939b147c28d87cb0fa21b443eb49cb8c26540a4e4d3cb2851037e06f81d693631c9c4d849c595d6198a1f0cebf07c1270632e8330885719d421545598ab2292a2b1c8bd0ac526f63bb817493771bf433049b7aaa655424dac22503b505be0b7816b004d26ce99c8f7d201210b47f849b184520d6c8c649ad839e4bf23e9c62d2a751dfe09381ef0fa60532266c41f0efe133423e49a98a42040a4d1c38923b126860ed805d2ac52676029804f03ad265627880390c26084c3fb87bf10521f6445383b7131d) (ReplayFast.packedGroup 6 0x1b4434d91e313650afe05389cf1f12101c15dc0a71be10ae60538f7b1fae0ae46d141d3807638820e2cb5d12d1063e3e18c5081b31cdc1a840258c5618bc0e2802523b9029e06c80a7031e074c4e242a983b2460c17f41d385520aec0c78aeb01b2029c15281d30da23ee40fa83d3057e0b160dc9306857f21ec03f92a4857b1e8c37e407f80fe26ba0c7c0d9061e1d8406c82bf054a0aa405382e9061e044c20083111af204ec4dc83d303e222940c782c512c20af4317935300ae192c1ff4401861e0ba415f80a70136036415482a50d42194c3268113114a1b94af98bf6861f029c06c8663057e122c45282a503a60ba405382a9237e06e41878379080212b2187c2bf09160ba40dc80d90a72029c68288a5055235e426d89b902760c3a26dc3d3039e46440f8889f2bea52548d4448b854a029c08980d8882f48845de851a85d3029ca8382c380c6019c53f42bf857e03643b082c2857f0364053866305760afc95b945e857f0aa416182a503a60aeca7a80a712ca122c0dc90370a710aeeaa980a781b20aec3b080d90576195c32882e9014e026c15482a5057e136c4528757238e199451286ab12c20d8c20b464b8a3e1fea26dc2bb0cca28e215fc2bf238e036415d82e90cae09c49dd81cf054a136c640930089b7036415d875b05d209c49ae80a7157e12cc04d86572776073c17f87fd0f9a1f4417c866505520e241d886f509b613d449244db8b5e2492162c2ff05f625840599352857f0aa406c82bb0cae48c215dd2f3057e036417482a9054a0aec16288a503a6471c13982ff01664d4c37e896526aa029c56687d70542179c1d7873f0a3a28ea162c2a501b20afcafb91c685770afc06c82e905520a940e991c704e60bec01286fd29ea25949aa80a7058a314456687d723ee179c30b83af07621cfc28e82bb142e202a162c27100821c3a15fc2a505d2074c06c82c504e60bfc05b935d04ea029c92c84b3157e0afa162d2f3058a136c0538d7905d24d54325470faa460bea26dc2c504ee0aa415284db075e028226dc2a503a60ba405380d9159a28bc8fb82fc858b0a940e982e9014e0364154861904e24c6417f935d016e26b49aa8aed0c96496416242e98f4a029e05381b9014e03648df82e904e61c3a174c0d9014e559413882c3237e0ba415e83058696034a174c0d90cb24bcc29c80a72aca09c416183d30396491c8df82a503a61954327809b057a0c141a588a314110b0e9238a38855b1e7c15640a7a5e6029c15280d90cb2074c15482e909b6229436f876503e64e2c1d781db0536200400a801d05851d9615482a5114a1b7c0e983af03e2076c50c880089b70ba415280d92bee491a174c4db054a029c17488a512722af226dc2a5014e0ba445282a90dbe036432c81d30a720c160ed851305790ba606c8271054a0aa4afb86590caa471c29c8b9103a6029c327809b05d20b14289883f03b6228c1e042e994fa0c144f240a7854a036432c81d30caa193c04d82a925e62ba4053938b14f6028459b946f032a485c1d78b0b27fa28cc4e882e90eca147428286eb09b51d9658a806315590ba645e856103b62b5c63640a795d20364152865903a64bcc1548a39033e06ac0d28195242e0ebc1e98b0b27fa0d5c1b38539146614ec3dd850503b61444262876503ae029c17483052acd0ba655b8aa114aa2ae45538ab1155204e43ec82e897f7052413b4bf7a6a625825f4c25f04aa3aba0c7c18f26dd2ed630c91f097531f7c3a64b87a08e101c81e4b6b978e55e45844b5f8c22185489d8f349647185c3d187d69617185c3cf8714960b01e423e4aeda9f248c413b4ae981b2195491882a8948704ec3fb43e197a60f82520c2f304ed284e2038e828f031df43c088c8907f076c0eec1dd107d0afea8582bf177d26ae33d88b68d2f52bc9fa429f8f960a7a15ec697080e0af434b8407227a0afc6f942c5941e0b144bcd06b080e41ba490ca1310011b7e33b8a40853f19ec39b421f8f76076a06cc97901360364152829f0dbe1b3c0c7892106ea087a490c7c912421ba410f916b04fe002c9998e2e853f25e436a80d90d9e1a6c52189ab053e558a521c0d912f21b54152959d1f1a290c00a95628dbf25e415281d30d9d0a7e152800b002a0a7c36f4ad98a3e0432099c0150265082e0ca87c30416002c04f4ad78dd634c4ab44aa5a35224b2520c391053928f6375925a944711a40eb46a98d5209224bcc0d90f4b5514a9a46a986ce0a0217ac99d04810af615e8eb2843b1094069414f8f4a076a06cc2f5256e0364152814f05f60be40e986a9039e3ecc8f0821d1355053e17a92b70c72053a187ca55061e2bc24b8c73703b5091e3e5838d06a1087610f821d0bc6063c005824705f50c4e027824686230c4c187831114c10bd615482a505ea25c40e986cf01b2122a4b8d33312e247844bc838903e21e8c1e04401a6ba02ec20042f585ea036415482a5154a2b5c51e915d14464d7457681f1043e178c0e84a3d9616122651e840f0911288e511915d26ba0f041c8821d0016290256bc0d925420aa41528a4322ba4d745768a2503f2148c561c05d07f52a9615281d31585288e1d8821d043e0034a7142f581b20aa4152802505ea4ac44bc81d326fa2a94511935d25a624b24bcd1e106d6464c3ac4401879225e217ac0d908020bd4561c6cf0915)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e45c88ef8812728340538e2b148e0f4c0e681cb04ee53e41e69319248e55943278295013614ec29c916b14fa002c007821f06621a7c0b883c11132076c28980931b4e101c6d44171813620fc1d887cb161605c41ce4331895a0ff47fa421f86622704379869f0d9651744e6417199061b7c0b8821e948f0a54522c539172221623b2c2e31541105e12a8d908703020c636437f948e394c5228e5e85731d948fb4295852a0a6e36a956d0d9d0a561e981cf232207c40e683cd01360a5436582b907760e0429c84ad082e53e46e2829b08c216ac1bf841f116d105e29c83ad07760f4c0e68fb9082e283e16c8c831b89105e30c86610e7222dc316841687030f3415c82d515da06f4a8d42b9852a0f4c0e7919103e21abc05084ad05724b541258dc52ab624e42308a0f12f2113c06083808573029c15c89391f9d0a5636891950d360a54a794a17942e0e6a14ad1e305291f5e03e8428853733a414d844d089e420214dcdcd089637220b8c7d70b5629440b8829a8faf29443eb8a16873733f467b844b0735340607f819100ba009a67ed06b210210cc83a4735813650a439a926e949f07b40f38a4e885719e4041842b0e7133ee38587110bfd33de833843920c133ce3e1809c99d341ac83384511b81338e37584d299bb1e7c5684297852e027266dcb7916fe2ce41c18b6e99a7099c12c8f42852f01e414b867a99a3010492a4ccf9eb609547eb4b859f9609547ab4b35966a2e145424365a812084214ac29520d64554831418d86ca06341094ccb812a024c5364cc588664022660c6770f09273e2de89ce8c6b18e431a4cbfabea115a58fcb1f0bf132d623d80b925a1115e22b8267037932c637e85fe8c6b2e441fc94bd0c6a0d4a37fc6ff04d609646ca47058c5e47f237fcdcb04b636422edc7050bb61bfa650c99d25a12d5e968801716ad32660318a7e992b2d8ca3f8afe98e7037c199492589fa16ba303cc7307fd111e4928607088e436c2248de2856b37f415a4c73a44224320ccc1a30332075a5c5c495171529360cf819503ad0a7e3e8829e913b178c9514859956e293455b8b6d06ba2bc204fc09d22fa027a3cec8590f3a13bc44e4a4d86be31ca0dac1b5167529265248a4d087a113c737485587760b7a071ce3f09be391206fc0e301bd192655b864910a93186516842882eb0f241d68174929b31846d3894d1fd93186630844b089a36d2630d021089e36c2047cc61011d324616783cc990724e41d69428945b19c451648c1a7222302640c54909a931f62f68e2898f349b4601430b86162dec53f830d16d10c2e1858309062a2f32185cab506162a82616c733185931d656b83328eab19dc339875498e70d6c5874c5998b224e262ac03d18a931be9c18a0a98db48544744c6198c24c846da48c19182076a630c43518c131a678d938298cb05f47484c61887a369a1accf3d1e8638c41ac8f4e98b34e0c8c048a5806e229262ac0350072358a628cc51285123a6a548173285121fe43f88e898a305cca6e4c4f8b9e040a265c4cb13a9310e436847a98771ff417f44aba56e12aa619c73710f130b61b595bc900300bca2542b3814e0aca343c4e9100103d612f80f48cd31a1c3344bdb814e51222c4c5830b110d66278835891c74f844714a5b814e296a129c5e504a52cbe2788b2e94e3029c5ed482b813620aa3d6c09b0f590c5e0538316863b029c18e431b814e0c6a18cc0a70631274637889d08d470b4453845f983ce4812266c6a3099917de05385f88247048c2fb4c1f8fbe4ea2485c4e9189d2066053890a81eb00bc07a42a7854e206237cc7df0df1305e2c18f3097ef0e947634be989ee502a364c0a70d912b4e7678ff10596369a216c0a71c42392c1658d60852b0a542209070852b41d4216907a82d705ac14a4a3b95a628ea1a6c44b201d036606c820506992276271889d21ad2ba65748db5258236b2574cae91fd22d76227901295d311242218ff095a72b4c21f844520d52b5e16c838905bd21e6acf887887030e047c84ad3a0f6418c22590769537437420390fc8703417c1c08f56873710d48394295803e0a541cd4a3ba102419c2209076947342147ea45898b12163461e44d1865a13441974399941228e4525432b8f6224bc2d34295852a0cac1cc4a398aa616aa519c5f50cee136c0ed4a2f803e224c3ae87aa944b2fa47a482511db1216693a8859251e1e7250bd5550b55284612f8f2a93f722640ed438185c60e0239cc73903b527963b0837884030e9410041bd837a3b2c12a8ea693af1a8493441bd84be06f24e8c38d065d273e4ce8244938b076c4dfc38d0fd5152e2a585a4937308a45cb49af8f3e50024d5c77703b525963e687ae92a31f2c4d5440988123bf23fdc8ad167e4e62176c1db0aaa1bac4af87fa82db05b42af40af815e0bb2489d0ef27551c4e3cf8712914b00ec6af47358e6a20fa451c02f23d513b62768a10858f47ec208840d20d1040e0818538856b26fc56982b5058e3b12405c5e30bde1c4a400c02d12a10aee05382ba8ff719d43c247d78cee0a723d2c42723bd04b62ff87370cba04b20fbc3d903ed1d9633b81da8e1f01744fd81d68deb3f7c12d8f408c972a6c0538c171b2d0aee15d8ff089b718ac39f448b881a3b3a200ced1080e3b3a188c0a713ad0c3e05389131d9a36941658fe085d3) (ReplayFast.packedGroup 6 0x96c8134a8f951e2a743938dcd14a5374621f8ff0949f293ca734dcd953253a454e4dcb9c0e3a4c0be90a49b9309a4a994d1984d234625ddc44b086a3a22130c2611d9e18247f74b93953a029c5c98bba937b028401f89bc9b8b10942af4dc389d6137c80e4d9da54a0c4c17d45c38b863fca66ec25b1e8d170e71f8fbf0b863b3a302c5070c090fb61f68cdc984b16cc2db85b9184929e69c68b1a94e729cc2c08a789a831a84985410f807e043a0b5c01d02d60a8a1f6c3ed0ad6303a621c155070d2b6e56d8ad50aea2b7a1d0c58107412b6e2c0856b15b52efe80b84e5204515ee2bd8c010b0e304a2bdc57b0b02301203ec07d18852b4e0538ad284af095c819440988122efa61dc5831a81255604d8c3a9003184c40042b7856e2552027c04f1b3927ae1d8948e91ef17cc47b42538136094a104c20913d5205e0f2881692a31f444a84a338ce628ca371c6170dc526fe3e689be9a3b13e468e4dc18182378a083c56f181d03fe08380ff004d2e360538b8d174936fe0488a94949f07ac5274db5a29e24e21b6c36d233521e627292e0847b4df411e87d110f11b063ef86c081bf037c1964daba0560de26a0c58d1a8136a62b58583169d0bce17992d086df0dbc13d82f31c5d369e12d8e30983345749a78c18817311e459f80b89b4b405c72384e92045367617882408e3b08dc38e4d9b801e52342f794909b2f13e49664d9586860e340ed447b816a11ea251c29109453646ae98ffe9b1b298c5c24d7b805e01a26bcca87283135d6393953c9ae72c7452a830d161135c617f81cf11412a1e95b8a869ad7573c05b80bb07f51eb63d692e90945359e738840f1d213596adc901e9a3309547b84a879a3218e42f18a869abf3b7c1288f4e9a8b14749b24d01833634026a1c37706e6198a6a0c577189908065598ab914d608045544d3fa29e50a269ec0c11bd109e652a8aa714d62ae413c8aac9a732d14571951716a1128e25182f89a6b3d1412d90109a632f64588951717e113262648b1493f3346459f45c586ce27e2063c0c70b891d263f087489a57173c3ce4d299fd63fcc2708fec9a4b4adca54934e99a756dc27195c28863081c11c82f3086111de13d836f283111d676782651fdd064e0c98cd2817311dc23a80b92615347628684d69a334adc31c87ad2b8a0be268bc1492c51344e124836f0489343ea968ed504ca4042684c4a305f9312676c8265203d306e59c809114fd306659f824124d2013c23e49378d2a236a05ac0b5126d1dfe0178613042a4fac4b7472b9832306c3958c48833b480c3bf4193833a064c0eb4cfd9e0209447af4cf7802e5242361c6450d8533a632291d699bb0fb46094cd3801658aa01bc0371b05333e3e587d10e7133065a98c15074a2fca33ac67523c527be0cc85ae937b066c4f742f5848616f43bc824304820bd42de8015002e26f2636cab717462e5ca6b8afe970b440485d840b21c12cb645e856494c72cb455b41118222181a52bca5714c63a8c6f44b3d8a1e076a582ca9901222cf239bc41f0e6d2b9e00682171f7210a253ecfc9018236fa528c7e11c321f843a24a47a6ba57f20e8c46903a129167fc8fec942f12a41fc4a159e8608cc7f24a0f97a629c2506c4071ac927463c187aa812748bc04949cd80ba075c0e880b5004d25ce020861922d501ee03d8972892b125424c8a988813103420449b596c62adc1ad8b96924355f4490495b8f864d2a45bc0db0fd51fd610d84890ec7114422793688dff0fe41fd85ed28f9110e221912109ce3a4a263c09b1429087644c87a8838f143c2aa4093a38e024a0dec4fd19b9024e26386ff27820f341d683bb037a09fc049826706b1024e04d809311ee06f49e887630d9e1a6c0e3869f04fe0f4c0e586ff27820f341dd87f529ca186c11195e5001a1b9c492821c8feb06f436a86cf2b460f4c0e7919103961bfc9e083cd0776283ca5b8a168dff06f426383d3039e464413f89b6898f024c0de93d10ec61b3c26387f504fe0f341d693c126560d647588cd3275a539422786fe8feb06f404993d10ec6026c47b86cf0d36071c26383d303e216bc3d1c0a112991dfe23281d68dbf1e8c1d944c781361a6c34e877e87270e4c66041bd812630b40de4417813626d43f54359873a29fa0dec0930cb206f41ac82672a350e765bf8b6f16f22c7c59c4359812619640de83d303e20f343ad8653073a1b2c4b089d12a36115c9008358873b196436891951fea517402c821f0016227c28f857d24aa115c5b941bd81260f4c0f883cd0cb20e74a8d81bd170a333c958844f082d0e7632c87570ca6193404d84c70d9625841b188bd0739131e7e58fd7232a3f4459a81bd256254ba1acc25906b10e767eb8fcb089616ac7e943319fc63f843c78fdc852b28b48ea421f8a1a0162049c295012609fc1e981cd10b24f441a94093879a024c14a83ad148a2bb4a7c83d3039e072c1dd8a0d0c9e46449e0809b14fa087c3658331095a131c0ed88bd00c616ac1ce846101a5131e29c8a7d0136144c45b850f099a018c1cec5ab15ce03046f784071bc50cc6365864f01360e740ed88bd06610e7629c809b0a2622dc28784ad099a0cc62d5894c843f14e429d93c101364edc368895b232a01bc26384d10fea2afc807856100c62b9a049c295012609fc522417180e62c12049c093052a)) (q (ReplayFast.packedGroup 6 0x61a150caeb25e64a7491781f52bee0a847dc82c50da246fc1f082f522a2050c24842f5ab3a103415d42c5a53a2bac979922f2bee0a8414e8fb903ea1b2c16282f5078201ec0ca82bf0c5a050c0cf42f5858a456c05042c58d9648bc94e95f715d64bcc68282a11f724c7c0fa915100fe01ec1c881db09b6049c8ba82c512410a869798eb0853b2bac55b92f3263e07d48159217053a2d8c5468b97090e2e8c0dc852b05ea26dc4dc8b9d07ca3d0a14ed22f253a40acafb83b1242e4bcc57581f51f721cfcafb83b1242e1b2c2ab807b853a0a84154807a8e7f1b448df8bb70aaf02848a8454b807e06946794423942e14c2040c54b03b5013e7dc8d050c7a12b41ab847f230618bc92b8ec7009e30648ae807b0ef6155c90180810e3e1cfc0a485210f3a2adc5a592ed180101f6214807d08453a762898d6a9d2b57241404a7b999e29ea746c10904111d46979853889b350442a485f50ea21364a7880e09cf73a1474a8ea1088239ea742ce7b1d4210d42258e8d1d3a3ce42038e849e7311849ed48058c32201279bc4610959389e1e79416929355eca4e847d0f96252253dc72d0a71286648490c88b2314dc2c8853886db145c50c836d09b51afe3ad8b0a86a314040a486bf02190c4e0ec8351062527b64f68a7b1ded27b690689ec92ef4a948e089770491376e71390da93d33ebc2038fa686630cc44f48dda998b112c6624f079e0e3cc60d2819b07a13c1e78380a09e5f0d9c1e64f2baafe2aca78dcfc5204a3e1c15b90269e0f3c1c787c2d507993c1e0a482d522b2473a03ad2eb00e601d44fe8108836f1f2c3e881b69df701e40134ef5834e00fc8b44db189fe042a4edc1a5069d1db6a1582a2870b029c4ed8db105964082191c15f070905663b6832302b108ee11d86170dce1f22775cd6b27053b8e0b383af036136f686a90e309d239e25ddd125081e432a0b7c16f24a529965328b3881b319dca9d8363117a0e4c06c4a438c320c624bbc64f050105060a3814119e5201613889768bef098c52144058c2e50f21dbc6db01a2201447092e101ee1c043ec813b076d0c665dd8662849b184c01782630425000e81f800320a2110482e40039f8e0c647aa8ef51dc6000c41485f7207d000e202904d1dd63bd4771905d0c1e0c647aa824d014e210c41a88a715464124a098461207e3e3c01e866d27920a2c6de8003000e47bc366853d0dfe177428384c30a1a4152775d05d1dd60c647aa82e31f1e0b84202904d07020b4c49c4405a0ba10d481f4319a0ba0c6482d903f086a1014826904908820d2c8284e51905a216c18e43198c5e3f1c0538ef51dc63bec728825f27b220b442d8f072092015c1ff831904e646a4a0c82e1062e03148288e9920ba40fc21a904c86333c1c82480571df60c647284f07880e40fa18ccef51dc63f1c12f80a727b220b442d92d12bea0b8418c93330d5e198a77dd05d207e006422584351b7a41641aa904c9deb417477a902f1dd6417416a903f08962cdc82c4ef59dea40fa77cc27524a93bd682e8ef500820e7c225843520b2413403c809d03420f4277ad05d1dd700646de4a4d8a9252a20e8c61904ea4aca0cfc19f03a2293253dca7b034a051409f895a9d9b1e5486e4ecb84d23de2763c99d2be92b4630b875b09fa32c456841b783b60ecc99b81b69d8b1e7c9984ec397222cfc5e849d1a5924862328c01f0ca2195c4e84cb18f421e7c6584e8ba76e1eaa737c04b07e5370e13a8e8a9a53185c4c8866097774a0c04943658c1e0d924a0c09b001e005ca37894091931ec43d789910c361e0a3b9d603177639d421c8e6e8c6f1ea431b87750ee623225dfcd291b862efa31bc6370f513afe31a93989d73184ca0682129d671d7c6bb4eb1951a01945b14cf7a48e0f022f1c5e70bc633dca4647138c2e076c44c87129d5b34149564e2f8952465262ace2f23c904f60f592990279277e27c93f093732e3c4dc8b62851b19b414642eb85d63012452cc551149276639889d887c30f844ef404d8c4e0132754d0cf217a10e48654ea78896441a751c441086a439274cc62d22ed3a2e138809280a70bc402946e38eb61b8a743d479217d3a068ae8c19038e146a50ed35d0d5628726eec2691bb939fe7f9840f204d38f67b08e3d1f4d39de0ed834713e1203e3e0880e9cbf383486a84372221088631882209c93173c72649e98f2627a48144ddba0421e4481143938cba0e4c0ed47099bb638fa026c2e3009a1c2239bc2e31f550a7e39b829e9c73300c3418c048d7f1d7c35f4e318f9a1eaa717c25523a138ae48683fe9c3f097c6c04dc9803e18744e844759b9211d270cd27b175137f613782d105f1292e37d8b7e810311f40408dfd1495369e6d38e489c2b438c20391029c2357e45d34e0f8f42292a5afcb5f23fd382ea44919e9bff081402b80269bfb156c214437197220dc429849918bc626426facccf0a3537c66b58d249bcb1f2ca6a93269bbb3aa48124ddb881e39226ebd5631ff5302e32192ec87430e846054da99f1229143c78d909a9b107c2ff4a319462379470b844b1c2128c651890df089a44d2518c451089e43624bac0e50102155c4ba4389871228c4abb4a1184d22842605cb550b06304a544cda916a215dc60546b18d6235320b2c16522962a24630483f907e22da6e9c1a5239d3736020822284b7) (q (ReplayFast.packedGroup 6 0x96613582591e95209e66e9018903b1b9c62e481b8292277a12dc25b1e9d1df627a91708bc709bc2f182228d4f07542328b2c874f0e9c8858433224d0a8e34f93831969095e421883504ad05ae00f85ff05461df40b546338c3207443168271100a18cc49686a72506457459f8513254a03644b0481790ba0c723f9c7f31cd6399c2208e608fe71fcc73184071cc11fce7308e6b089610d47348f391cc91eb614787ac8fab1b6c27480d1290d1f1e6658dbf16751f161e389368a6755b425a43b38e4e1d22183c5cf09fa4f6c23383b30a6214cc3ad86cf060d0ece9ed84670b9e1f14548875b0766568c25a47c589fa173c79c850d27b6119c28987c5026211a44fb47c59c1e527a3d7c50d28851b96741817f1be519f681080c11c2504669f3800f29b5044e27e8eb2809f1d8413a86192506013c0e8811304ea33443b084071f1229a46f98f690182227412a921714cd013e13a8cd103a22bf40e8840d2a16101c027844d21f5044e08982ab0cf9044e13a81d10ec2044c08c8e15244a33443728afd1bcd1b960bf8dda823309d466886e50ec2186477c82030cc634147dc95010da22b4402741138ec209d430c92830dee09d40898cd10f5e0b3c372804f0ec209d433193b70231013e3b081d104ea334433185cf0f8a1f1c02785388f8f14844d483788f8b1d84027853a8f5f09d4668811305b61bdc3b081d11df2003c15586631a0a3ee408c89bf004a0eb41dd83790f0a22b48a9853712be2af208cc7610dfa04623c1c6cb16151d361e29472839314340e4473f88c2478a20ec04b0c4e0954a6142ef89ea13620e4c4f51902007420e404782aa4f7497182ef123e297402381c8876f0edc25f47298d6e408a347c4f10d1d1b96372818102fa384a372cdd902fe42aa35dc0d11c151a66622890f22911a3e30880cf0dba51d2208cd6722c610446b3467d9cf20744509411984ea0462315c84310be1b746e7408b87b2022a0e0c1c1119a20541ed45c5a38e14ea23bc5cf035611da2b5c7830f5d121e30788b1114e20cc47c8487042915561f985dd1255028e03b81ab05a6028a2a1c26327f5132e04e8e4f0141121e34592e0800b4fec00288a2885f121c21a8439085e4362248c0cf0dba2cca217c487086a10bc24090cc890f3f3488490c308964454240c5cf27b6565c25a44778f4e24920a7c4770b5e169ca4c814f125d11de27e89250f421bb2221c03f0857069c215944d1b6110ae0d38141807e05021f0c60b0db613a4a4587b886471dc4191416f803e05ba1d3c4411d4d061e2f7818686df1f445004359876230aa184d17f1196213c90c856b22ce234447887e316c21fcca4988470cfa1a5424d830d0d8e180c48881fd0c46211441b9379078e16cc46988db0e5210f445d854307ba209a17ac36f05010a5e14b80a0858b081c21542a196ae495a0bac3b902e90a762e28280845300fc68041c7838e28f2105c477050106f63ad81bc8377113c2214189840e1b920c3c5e7099502b62c287e302ae1da43ea86bb031101663bb8f24804b0094367869f253a4bcc98f89d7030e2ff495886d527b6253401286cf0d3e1b549ed80ad00b24bcc98f89d7030e2ff494e92b11bba34642288488830f02b401286cf0d3e06ec02c86d50b9e14ac917814325e62bac0fa81871142516c6c64187804a1b3c34f92a1253a07d452d8187129906ee012829a830f082c050411fa2b602be1d680a0815b009436785252b01009615093c1263e2bac14e929d075a061c02780ad0a4a4bcc169802524ae33441d085210b5e28941ac40ada63e4a74979922f15d60a7415083ad2782061c02782d3004a021455b863d073e0d5c08f8e2f015e16dc0dd868f0da211fca26852b228228f46958c05015a2faa057cd7516ea2fb46048bdf155e2f245fc876b0fb208a418480ae823f2adc16282f50f8a1f1c34786d108fe047c5f68aaf169a2df4603411f956e0e9c5bc8ab317c62d445e5811f03ca0c24055881d02aa2fc21d3cbad03ce07b453542f5956e35d41d385b705e9009635080251b390e9e5f68b4d180e0f0c3b58155074d0bd655b87d907c22adc3ec8d7527ca51c20ddd31f15d62adc6ba82a1253a0eb414e863d245e0d5c97981b91c5e0bd42408b7517da2f7c0dd8bf889031f643a6890327ca0f865b78bd913622f0a17acbe7157230242468bfe858b2d546098b7f17ce2ae460481e50fc22eb44d8847f237e2f3a0c3d2f31d59013e027818708fe0a849e0929d075a0a74575839f245e0d5c979931f037212a492b82f5015a2d545bf8be715720b145e742f597862dbc5a38bd915520b1611480910612363a056cab70fb20f0c3b580ad16e229fc5b68b3916d216e44a387270d32206a056c2c503762a9c5a28bc1015a0c2404881550b1a205a162caab16922f142c68309015602440aa8816837706ec0328aa083772adc393876b0fb208a434c80af09020c242928aae809f061c23f8aeb156e4bcc98f84ad009e30649ae82c5154e29fc55081bb15650b1615093c1253a0eb414e92f300ca0e72027c187095a1b2c1508aeb25e611840278619044648043308ae70dfa257c162404f830e4a7415083ad263e1b2c9e092f315d648bc0fa82d9009e34fa162c61904461984007862b0aaa488a0c3d2f30da21a748df929d05420eb4575922f03ea198430c82d90286) (ReplayFast.packedGroup 6 0x339c576865e82cb16dc2d984f50a1a30c20a7c02327b6322c69b8407081e348c6ac84690c5a54ec1e784b90b6a505c05093f9054a352c3dc88b1115620cc44a88f300e2327c3518cb88257008c2e784b918f6346c69184f1025610d468a402b803200ac62f412b8b6a16cc27a8549186900ae00c8c71004610d463384071e72318a011c019097215c4015812b029e142c2eb84f11dea008a0a7c4e50bad04ae2eb802b0972150400c8571029e164c095850b02ca10d429a94110bea51343be412b807a04aa0a7c02b003215c42a084b90082069c285814f0856008a0d3c165008210d429a81a380f202720b2c177034e06ac011833f0f222cbc2cf84f5111610d429a414f808212ec453843511f214d48d58079067e0b548dc402b8a82168422585d6803300642a0844f0bad00661fd844f0056006425c83fb0c1616d42db85b319ea053c0b28cff07ba1b6c25d88b11152221c42687e9059a12b42308cf10dda32a40d194a9146e30fc65993990cda4f242f082e10c3e188412182711a0d068e0158cf5059a12e41fd8165095a1184231846500321144681814f0b66154426681a30b2e32bc5ac8091158d068e2288d030b6e16cc0d1859905ba2d6c0488ace85bb33c467f84bb11521fa4101939905ba07346fa86190cd10b763768ca9133a257433441a399fe12ec45487e919e21bb465488870db60f7430585b70b6616bc5138c31187a4e643c8867f0d1633842f08bb1059e068c30f82fd0f2d0b361fd84510b9e340a0b2c3fb02ca11446814165805633d400c85b50b6615242e784f51869053e0158cf500320fec25c8c8f08a2340c0a78cff0a9205941998ccc82cb12e464783fb003200ac67a814f19fe114468191b3105e23842a482cb010a16d42db85b312de1a0c0b28c4b186e147462041658a92293416c8606829f00d4095c487097500ae21e83fa8033137425c83fb02ca153c2e784ad11ba006467f84e918ee0fec2e784ad003216cc4a08f3908ca118c30089fd281e2aeca4c814f0a3604ac01592d7182500ae0d48ce1059a007c9cc8941010a16d42d98cb3005631345dc842105ba010c4ec402b8b6a16cc2cd932908ba0bac60e40198b9e16d42d989410a92222c52684650b4a169c00c937f196600ac60e81a306fa3382477c0a71979237622783fa8ddb16e42db88ee8a9f23742a783fa82cb23741fd81650a9f113c68141658b9e1e1c26e85b70b664f6c2d289490a92118c2a7841f180e1e1c2e785af0b4a4f6c0b286ec92930fec4a0c43d089e33d246ec45107f72374686405d8a1a11841fd8c2512ea175402e48dd880e348c21b8d371e721c762268d528e1f1bac2ff46a1996601c467a46698816341a303c5b90b6a16cc5d784a9176517ae28685e68abf20cc463426b84c609ac64e44b99aba12e468884351a76101c693844b1e72355a26ac0a704be0842235c669174a1a2c60a42eb86fa00620cbc5970e39059e78c8f0a82cb05a40f7812722ea06742348948828710bc8944111a782059c17584a903de14ac29281430242173c23f81112ba214bc90b87171a5605942f58ee3173a0a549a78196852b47542f6829482cb57440b381ef0a4a050c29785cf035e034c98f8164852b475450f829485d7059c01284ae82431ffc671846b095e1a84090414382ce173cae885250a5607bc0b484fb26260bac26a814310f61f0c2af8a3d077225022afc55f08ca371226ac1ef07a50bae3e694b711b9065e5e38beb05d6300a0b3c167004a14bc979866282cf044485b412192fa557c26a411183de14940908111242e165402e915b0c0d048608885250b2a574429781210bd60592090c111032e2af2088c52503de4f1c08881d508d22b0a088c525278e179c295921703de059c0eb870f00ba21ec0908467147a157c0884167a78e149490b816702d2181c2f380d3128f4f044b349378a7e3ee2498cf510da124963ed93b08dcb1b9487d463ba64e18ec2b54921847e4f12487cda5121e2604722491f92e22702487cda509c613bc80e48db8dee1ec2434c7770df921163b08092906f16140f3915f23d23bb2413c061162920762e790209037447c7908e91121244aa407ca0f061d07763e581dc8f8b078ca28475d8eba3ab23b3c0251a85128643486430942203a323c00d003a191a38ecd250959128e00684a2838721d40e1446d913a11b237fc9030c864522251c01d0945191e38e88e28bf30d9c614413d8bf2233c483869511a6232c2c285b30fbe0d74437872702360b048a493e522de1f1409e86230c821d9c32341b593f61b3a0c1c30f030606d237ad2170b4d19d6a5b84610bce19d4498870e8bcf118437f433389ea3db215bc025061509660128378844709641348255056e088c2278f7684470adc111825917fa092c91e826904aa01049f38ecb1e0e13c471a42b784b209a412a8f62844709645fe824b247a09a412a804125623d747bb822327ce26642f285e71d963cec15b8f5308823dac217844b23c647541998d1884b32ff4125923904b2206c40e8db3256226640208dcd204a1bd49f385e50bce3c6c217844b0882478c8ea901f1a6a0cce232932518e653c4199481d903648e422790249037103c91c425b8dce29ba12cc4dd04b228e45fe881b1b4e13c4273825b103a209a40dcbfd04b228e41258043255e096c272881b104d)))) (q (q (ReplayFast.packedGroup 6 0xac00c94e519c2175c199813f19e2013c6818181197a029c19f82d11966343433686030d6e1e54346887f07550cfe9278b3a85d7103c09f8d210b96013c12dcd4f089635620f9c1f3005600644c98041191a186ca7285b50b6e0bac26e833f1a0e096c62e8eb30dae33fc06884c311621fc4433834f194a328ca018ca6869f00ac00c899300824f9c12580490c4632f4a618cb2867f0bac0f9801909ce103c12d8d4885d70bac0f9c1f30666103c644433383e631da175c019005601044c98c8d05d6341c0158019132601046468ca9197a32cc12d8da119fe20f445784bc85d704fc2078d210b9632b46648cb71ab22a1c1718435178e34cc23085e70a3a12b216ec8ef236d0b3600a809b25d60b2e02a8017007e06440cd89cc83e73c1c01541af805e0944108414f803213dc373802b0b9e11dc9ed87a10a62007c0a7413f827e06bc2038668835f006427b9466827f04fc2038cfe829f21b459e413f880e00640a78c770a0204fa0a7c14f080e034425e88a90fd21bb465486690032185c3ad95eb2506343466c82710276323c3078542829f101c26e813f18ee138c681814f080e137409f8c770bae138c68181af199a173c06885b90b6e07cc64782cb059a00e410a88290fce229c4d385dd1cdd0b363078d0c859700642eb802b08ee33841648d0c83e7006437485b70b66186c38c8527180d06be20380190bae00ac26e813f18ee138c681847719c2034437080971162219c419832706fa32cc68686a3191e00e430791bc829f175c2e780190816341c3ad8a90827f101c25b83eb0056110c09f8097116222a445588330fd22254038814f0dda32a4102802b0bae110c01f80190b7216dc025840b07e6341c30f8a690c2e1d6c371865b0a7614dc26385d50e4a152a0a7c02b0b7216dc0a48f0719b2323c0258263005e0fcc2ec8212827f00ac01f80eb003216d42db85b3199a453406d94ef18ae4e6408793cb022230fa087c02b021e31da051c2cf256d00ae09f802b014610dc2278d36827f04fc0a741a78b7216d42db85b3187e12a4611413f827e069c23080a30056113c2038d22834f04fc25685cf027d06962db85b307ca30c20a7c0a30056113c38e4145945a109a09fc02b0146113c2a0412b89c612f2051c02b01463434015812b028a323c09f814e82cb185c0ef89ba829f175c2dc85b3197a097c0608a8109522a1209fc02b028a323c165812b1282175c00c85b90b6604fc68386170c9e1b2c65e879f018249bc16c8a991c5e2a4a0a2c02b0256250400c809b0bae04fc6838dc30d961e7c56885ed14d104fe2eb840b1e7233c2095d42d0bad02d62ca816903e606ba051cd0308a2343204bc6e101aa269a015c02b18d631c42258c5e805700ac6318571009f0c1c00c402b880e317a011c09d027e05143e140198046006425c802b009e13740518c5f1a1a340c27784e118ee33fc7838c8f016a20a4126921119b2025c67040b58fce02d421c8cf4816b037401f933f069e17ac2dd8cf10dda32a2051c04f0056008c25c84eb09ca354c6a38407086a028a04bc1491b0d013e01580b5012e013c78381650256112c166803f097216d42d9933f069e0a940bb81a519da1e4c2c7855f28f504ae01580b5012e013c78381650972354c21a8d2f069e06946759211029e20a2027c02b016a12e4095804f029f101c45381a70976008c0a7844b1a9617ac166c4331a6d053e0118d531a8e10d42f58d2e809f00ac05a80970972026c01188031052103c203814f02ca069c0278d531a9e10d431981d1059a34ba027c0b50136008c22584331ab2013c69b8633059b024ca2341a79a3e112c69141659936112c64f414f939623cc03382a52c3e0002095cc850896322a05ac02b003212e42da85b318be3434681878f087233d403c80b51052230c2c78177069e02740508c7700820a940d340b58032317c25c8d0d0056340c21c8cf500f21e3c2da85b3016a163c0bb834f013a028463b812b00820a9447f8c8f106623ca05ac4b91a1a00ac681843919ea006462f88c7118a20cc47e812b1e0e0d3c0d280b4825712e445384bb19fe1f9c0118d0d0056340c21c8cf518ee04ac2f58cf0825716e42db804b0aa902d6b128c8e814734bc02e8d1e812f0064638844b18d501c603c80770d4100ae25c812b1a1a00ac03881ab19c21e4400f8023088631dc2e785b90b6a16dc2d98cbd014e028c04b8099242e30bc6268c470b321c9461e83cf09d202d42678cfe814716d42d98bb30b362ee2038c12b004600ac2218c770b9e12e4686860b0b6a01c40208c8f014616bc3c38165105220b445388e70f7233fc26c8cf50cd632f4053814e82cb04ac25c89cb04be32f2051c12b0056110c63b84b90082323c68685b509ea0f8467f4071825600ac2218c771a1a12e42da816509ea33fc3dc88b11156229c419889511f246ac67080a3196601c467a92c3054a0b540d3c8f3191d059609580230056173c25c8d0d0c1616bc3c380a1013a0a9403c807719ea32cc7d18071110a23940a7d4a50d1904ae01584430056008c0a78f390256101c63d412b880e008c79c84b90b6a348c09587b907c2229c64988f9008246ac67281ab1aa9053e01580230b9e12e42da814f086a31fc203840f09e23454699862d02ca34b43dc83e1114e325c47c82030c3218cc0e891ab0126) (ReplayFast.packedGroup 6 0x38b4794803b01a2138c458880910ba140403180f68a03092c357831c89c7020427f8dc31c5a13d479484fd1e6a06642e7865909bf263c2838750899b54ec2348e2727ed01169fb8539008a50e21dbc6db01a20eda0ccc65912623fd48ca864f2a7649647d98199282e2ba20ccc19922b1119e717920e810302042e78659126238bc23340818cb20204256893108cf0ba4574408189be196429886550c9e026c34f91950102076c39c851308ce133490b85a489bf1954327809b117a22642d244bd807212f20e3c1c7147a25ac2b1850f0ab113666c48d6f1c3644fc25e8e0c816b0b648a88a9f0b0216342ba8a99167602d454b44bb81364604a548e2f117a12ea26bce512415134e4e08d950fd5133e25e84cf0182114480d44cf939620bc4708daf1c1a1e3c49585df014e0d9225ec9cb1062201c41488a70f7e1ee42bc91a489772b6ca6f8a730b06163456f40818a62143c375891701010ba649882e88973195432c95eb08c624c2254c3a71d51129620390f4893f101c2fb90f2891704eca988542890f16341b244778d961404238c659135d0426979810913da196432a95eb0b8a042432c86552bd6577c27f894d09fe034c053851d092a111c1a58d9718d90c1624393f48213196432a95eb238e09c432c86552bd6193c55d853b0a7213e404d9247079a0f4c1d681cd039e042444f847105b225b436888b72352092414983051be911c64a98cc7235225da233c4ad099a169a231d1c7095911763278617129a034c7a8879f24dd110e5928942886f196438b442789163b52184c42716d22de43b48a7f061210ae5bd8c99004a2bc2213ca7f0e8215d43c38499084e2dcc525871707ca316a213c52b27dd0fee12f82551c390fce1528a71244e192a1a1c343069209da1f0ce751cf211446b143b58f4e25321d5c3ab076a1e9c37483b11e66462c00e83e10686318406943e187e60f841da91c707f62e44616853887f70ed41a4853314510fce98f83b487c31e9c1d58446876b0ec4a0243aba42e0eac1da80a087571ba490b95ba870b16f4122434fa2423c8c83d8e930bee433a1a6c46707f10cfe04d87c886030b8418087fc8667388472582c90fe5006600c874c85ef006434c40478032011a175c0190d610b7600c8c44852f00649f2428d80324dea13ec019103d09ae00c87ee84b70064408424f803223620e9c24f03a63b3a127c03d007238fa114c22920263744810422984523fa42228fec845311041a641f39c7e390421a8e4a834f0bdc4e741a5870a47dc159419f894e1b0a071ccd301c656da0cad26b0ac105b63f195370605053e70286b71c0d051633280a0812f22f4a9d83cf0b5501de04d862d009e05140a78f051fda183c05380d3005e097c1088831100e01dc04b93f70d12108ca0b84a909ba08a40bb85391cea04d400040978d96143403b804f012e053c7f680a70cd6051478280d3005e183c12f8211105a239c41788e11062201c41488a70d5e0d943c3862d1616434c307953b0d5e4374b06909101ca4bac73a85050fa901de0278097029e3fb4053866b028a3c14069802f0c1e097c108882910861abc1b287870d96026c006806b002a007403b93f927ee05b47d38513051a0a2c0ed837b05c6487c7b095eb1af21fac8d4414f8872025a0a2c1d11b86290a04bc04f012e034a087d119221e508c7444097809e18b47f3810f1dfe097c04b410f8c7a45b46e18660812f025c0278fe7014e4304316953b0d96026c357860f005e08441b2882f0bbe199c7d188e1021e127c09490c7125251e426e90bf027f143421141298c2e27fa087ccc301cb06540cf4097809e43043c3878f0f06431a038c78f00bb2c1c54f404f9d32118400a86890a260512015c5130bcd006604b8019009e00aa00cc071012e006430b862d0eb6196c53489310bd100ae03880970032185c316875b0cb6026c015805d0d961e7c2ff80e513aa22f474c94df00160a5a072c071012e006430b862d0eb6196c53486cb013616d42d981a70a261c4c290851d1656018c56a4097803201c430b813f094a1d6c6788d23012e324c101844b1a3e13f42e786e31a5206945488dc3029e049c5668df4812f04fc0158071094a33c400c875b0c2e025c68f84fd0886173c3718d2918f62a440a7824b026a1fdc68d4097827e348c2258cf080e304fc03882eb19e101c603885cb081e175a038c09700e203940f980190b72013c08781291a9e337c6a4826b0bee137c6448501086634cc230834b04fa2e0a094c40f00e1043e03881f3021d025e03881f3012e043e2078c9c812f039404b83d508e1025e03880e5012e103c66f40978032025c27b87ae812f01c406e80e7140e20bc2078873191233541ea805d0276093c656407181ca07cc00c85b7009e341c6478cd91a0609940388cff09ee14343d783d509ae09f46548129199a0ce45c040719a0e07cc64782650c12039466c812b18ee01c406d8ccd012e507446a4071803231dc280802b007e341c0f98c8f04ca03942d988d5105222144538071012e37fc666810f04fa315c0888b78825704ec06884e327f503960f9801904b61d7c2eb8d07191e013c1a88d0318ee017467f812b116220cc16e405d809e006437384f70a1a1ebc02e84d3002e039495f880b07fd096e12d840f0b95096e027840f04b507ce0f982eb1a0e)) (q (ReplayFast.packedGroup 6 0x430486386eb1d0d06661b2960d1d99040e8c082d7267d013e04b8e2f010219641258e3f1cf224c4017860f0ee6013c10891811cda20a471b8835083a12e47194097812e059c73c809702ce00bc0408e75020619647a886550c9e092c04d86af033217fc09482ad043a15ea0ccc4451ce2199c1b287870f1e1afc74241679b8604245fd89ed1ba6393c9e092ea820702046e1865904963fb471f8ff102122fec307802f012614e429d821106a2141c26e84f9105220bc7f98feb114e23849fa94791f7e254c7ec40978102253401780811b86195432c864f0496026c7a880d3088e0f84256804f02122fec23b845926ba14e410e8b5f0a0e1cd410882d9105201743f3932d1cde189c7b08f650f1e3d9a040cdc304961abc04084ff09fa2d7c0b381a1020638fc199802f042220b442d80971ac6030418e40978206020427f81a102ce13f473d8e7909ea39cc36d84dd005e092c6e18b5f03320ccc108882f11c224a47308829106a38fc2e786af095a1b2c32a864f0136025c59b82d3035639b471b92b7282e19b420e83651c661e1c12485ab117a0a7c0ed41038496370c04084dd09ea13f40cc81670342173c08182a5014e2b4c59b8ff11fe607f49088fd88207059c01c81990b9e1abc1258dc30102137427a84fd034212b43658b5f0caa193c04d810321c6435c068829507d2431c04b866b08fa0d94353878703590a560d0808109ea13f408190d701a20f74871824b09ba06642e781670d5e19646e184ff00722d7c10881fd1052229c416885b095a07ec36586550c9e026c79c84652176012c3f2806b0ba6076c14a84530a7a107c23484c0852b1abc69e831c8207092c04084dd09ea13f40cc85cf02ce068431e86af0cb2370c01c8b5f042207f441488a7105a216c41888070d96159c32a864f052a0db479c90b300960e646f080c101ea0c6c09a813b05c214e4081873505b22a3a1ccc1990b9e1abc12586591b86020426e84ff09ea13f40b381a1095a00e45af82111062201c41488a7052a0db423290d50d961954327809b00f2174c0ed8453083e0fc42ff90650cba122a1b6c1a1010213d486a84fd0332173c0b3824b1b862d7c108882d11ce1abc25686cb0caa193c04d90bf0cd610f41b2960d1bc21e1c8478097035611f40ea8a0883fb20c44038829114e00e47f982951fd5068604084ff033207f41cc8f39142606842278a0c8343020427f81fd0496059c26e8dc303320ccc1cc8f391426173c25684650be220bc47084fd1cf600f436586550cb2193c04d86af00f2174c0ed81a1282e114c20f83f10bfe25c404986d712ee24a466187f2834301e427f8599079e068421485f506d90e6604084ff03fa0e6404b8a4886670a94053842d166e0cca1ccc399086a284a1ccc4071cf907f604084fd073207f41f480971c2a10d420390ec83fb020426e84f509fa06640b3803d049618f46e184ff0b9e07f405384ad0be20e641db8829114e1b2c32a86590c9e026c3578f3908ca38542278a8b00f2174c0ed84530a7a107c49984698dae17fa229c079049610a433385f506ca1e1c2d583cf03420db21f8c551083e21ec53d43b7a266101c21a90f708c2444a1ccc167049618f46e1808109ba13d427e81990b9e07f405385f11062201c41488a7095a00f436586550c9e0a541cc8461012e397c21a844f1bf1025e0cc85cf095a11a432786cb0caa026c04b84cc873300f42f88829114e20c440382950732101c87a843521cd0e6601e85f11052229c4188807052a20b4473809b0d5e101c87a844f1bda01e42e981db0732107c2ff8a7b0cba04d428c90408733475433383652c1a1e1c4c2909883fb00f45af950d105220c441788a7100e12b40fe84611b220a542038ff6852b1b6c49987bf234a14f46ad41fd807a07f414a84351f12406c1f583b6852b400c20383b683fb40a40dac4352015059e0cc8dc302ce3b3c76e81b503ef10d476941b59e7210020b3c1990d96370c04084ff0caa196432781b51e7207dc0b384071c49059e32786590caa370c04081990d9606d40fb8f3909fa13d40b381fd080e3c420fec0a70b9e137c2e784ad08ca3ce45af809b0d5e22ac45388e711f2059c50291ab089e101c7798d7f166e0b4c0d58079256e3af4a0b85d30cda076c34687870b560a7c2a8841f13e229ec43d809283ef3ce405384fd16be13d427f84dd0496388c7818f0b1dfa00b4068804b03ee35f4060829503fa22c214acd7d0db60f7478487b7097e14f4a5482d91d7624d4336806d07e248d20fec6af102d07de27f8e2309ea3c0c0168f3909fa3c2c2e784ad08ca105423f84dd0ace092c042807908a6174c44b81db117607dc29c81350d7600b420a853d25ba0a5490483431dc107de03c85d303b63bf422c85071352288428b8ebb256e0f3c47d941713e23aaa0dac0a70332173c3658dc3010213f45af84f509fe137432a86590c9e026c3578d81036a388c7818f0b1e123bfc36d80d10cd607dc28384bf1156239c346960d0f0e3bc459b82d3035625441cc41f79c46034436d83dd005a3bfc2e784ad0a72133477e847d135a09cc75581fd0c4e07dc410841b115e1ee20dac1990b9e370c6c086cb0caa196432784e3086a06d43a844cd8b9e133425641b58b9e12b404d84071e1a11a404bc51303b606d404b44e39b86020427a84ff09ba) (q (ReplayFast.packedGroup 6 0x1abc7a880d3012e08745af80b508a200146be8de9241613bc267878f105e1dfc4708102816b370c04b8b5f0102000c038804f04961abc7828dc109ad025e001808101a619647a88039009e00b40388dc30c9e092c04d86af0c7a1bdc22e812905b2199c516871f012e3c146f18dc11f4e0d94a228a9d045a20a43ec874505ca210c48182972489025e32786591ea2026c0018081088e04a43338039009e00b40388dc304961abc2288d7d06ca1e1c3c14039800601c402780eb0102370c32a86590c9e026c7f890db1bce3d4406980c102fe001490b821d1676117416c4005816a49bc37584ba800701c402780811b86092c042809700063c2486d8d0b00722d7c871920b09de20a4418882f1086201c470815127f6001400080cb019a031406180bf02ee16340c0826b04fa02843819095112e21dc169845502b248cc7d54151809e025c00180810072370c5af90db21c613bc784824b097a4354038920b105220d40a8813b20d609cc7b2813521c6370c78486591ea203ac04086550c9e026c15685ff02d61eec0ed8a2d0cee43141538faa82d71964327824b0a3a119c85c841d04663eac19b8a3282a302046e18f090cb23d4432a864f0496026c03b8135027614dc835850f0a1a144413990b90c1a076c7b2841d0bfe19dc7d5407781364fec06481c68073000c6e18f090cb2025c7a88071009e092c01c906b027626bc26e84f713c6034486a4039809e370c0018f090072020486d80970cb23d44038824b08e2038c26e84f7207a54c486a93d9105220c4453880728ca15dc07c40038496193c038800300ee013c01c8659012e3d4423880fb01d6020432a8659055a1c5207dc09b0d5e1e1c67d866706c9038e040893d0756131a03bc00301c609cc04b86591ea202046e1864f0496026c3578f0516ca3aac2228f0100ee04a477e86791d76022e20e883910b62f6a026c09b17d213dc90b944d038d000e0718273012e19647a88071009e03ac0408dc30caa193c04d821d16be000c7828a1b16ca3c2c7558445005a1e3c78080771dfa01342fa82ad0dd647545658f030a7a018c35d404d81361abc2ff926f0cce3aec34691ad0839000e04080970cb23d4402780eb0caa193c001879d09ba026c0e3946f27825132001c04f0496370c5af8071241620b44738829106a00e40fd80e304e6025c04086af01f619fc0cc80031ec24374848804d083a2a8c119808b1f4e0b8419b86dd05a640e4a378388809b020432c932d00ee24c2001c67f1b862d7c1398071009e020432c824b088a1e3c0d0858d21a23d9c6558077000e034406790bb009a435c00189a31f5903ee027824b1b862d7c038920b105e238401c80e304e6025c32c8f510caa193c04d86af06ca177c333866b0cda1c0c8638fad00f248548ea8db505a605ac45e891f11d1038e038804f01d602046e1824b0d5e038c5af80fb20ce3b9c836837f0f1e00e49058365105e177c3f640fb81360204071821d009e370c07d81511e0a286c785878f1809054607180970cb23d44038804f01d6020401c81510316161cafc90dc831702043ce809b0caa193c12586af06ca199c3874151809e1abc125808100e2038c6e18b5f241604ec418880701f6026c10e8097010a03ac32a864f02a22f5400080d121a6435c3c78c39164e22f40ca40fb9b86038c5af8093012e19647a8808500e2013c07580810caa193c12586af09ba141407d8151a41620b4473882f10e623844188807007204ec5ea8519000a269400080cb02a2030c05f826b1026040c33f858d0332062a081c3650bbe199c38192ab000503ee04080eb0a0a13746e18b5f0caa19643278f0516ca3c2c016813b0f1e124477082ad255628b4287834909b5038e040809b01c6226490b8ae10141038e04b86590102370c21b84dd01c6183c78284450f063c02071c6590f06195432c8be9009e02046e1824b1476038c2228f0521a604ec07d40e38102370c8658f01009e092c038920b1062201c01c86550cb22fa47a8864f01361abc22280e321924194371813b025213740008667090d038e02786590102038c3c18a3a81c7092c095409780e2013c07580811b86195432c824b0d5e3fb47678ff103a6183c1088829114e040c0718be9012e3fac0958fca81c7013c0758dc303a63fc476780710102092c3578787242e131c1b28cc30cda3dfa04bcfed01d62fa404b893d01c63fac7df857728c9040e767860f01d6074c108882f11c23fcc3c7892b0bbe0d9204bcecf01d62fa449e80e32bf501c602780eb0102370c32a865904960a940538ad3057602847f68ecf1fe205dc90b860f00e257ac7e5813b2a0604ac4188feb100e2fa4726800080e33fb46da95fe809f370c038804f054a029c56982bb1c7e00fca9140718102370c7828e231e1211440b38d7c809f02046e186550cb2193c125809b0d5e025c717804f02122fec0498351043a2d7c0388ff121b6438c7b28f51035e20bc41688e110b6040c6e9909528f243540d6c4f901ba071a081cde701a603048c08737063501c65af824b020600bc1088829108601c48c080d280e30b640d6845100e237a20d6cfed1c7a378a0d0c78f0f2a425a081c24b0d5e00fc6e981031fda0cc4017843906ca50847f3410396be092c04d86af1ea2040c84f802f042220bc41688e111ce0664333866b0bfe) (ReplayFast.packedGroup 6 0x21402384710da2000c12584dd000213dc2f88829114e00f401683d70102193c23f804500ee119c256846100e23dcc82b9117225e0124067946508360832038c6150866412c038911080ef18546ed8b87094a01c606794650aee32aa026c0050496000c01c85f1105a239c30a80010cb2193c02380710f061b42023c6590d961a7c1744039808e370c00180810072112c2208f1e8073011c6e18003003a09cc00080810c9e092c04d86af0d9604a42258b65145a19e40158ec100723c4a023c001000602046e186590c9e026c7968edd1ea210fc5b28f23025228b40158a04803b011c6e1801d0102000c7968093087e2d94791834b140900760238093000602046e1804d08822d9478f834b003901362258002808f000c03b844b00ee0214023802d000610fc022404780ee024c01680030102370c21f8433008e0f5431c834f08c20e6c2fb9110808f000c03b80050496185432c80471ea2000404086550c9e25e4026812b094901de01680030126020403b8e9b210217dc89783d51bb501de01680030126020421a844100ee1cec747834b1d1101de001824b005a001432c80471ea2000432786150be220b447380710102024c21a865517d201dc41488a70fee04d425c8e2f0a72141c4a786d70e2901de8878e9720fa110488e834b093d01c604d86af00ed011e049802d0002000c0408dc30caa1964327824b01361abc02386150be220b447380712042391c7e985f7202e2fa411d80778f0e04a4333868c80e3000c040844b045233141a58f88808f011c76c402d800204241a88092800b00146e1808100060004327809b0d9604a403880a70566408433c84352009000600180811b860004053802d0566408421a8229148a504c802402d8002000c040802d009e01c605382a5089633147c489671d31013e053894c805b0004002c0a7010208a2000c0030102370c0008005005a013c225843f16ca3c5c79b8f22809f0fac6e180030002013c002402d9b86000c0008005005a0fac027c44b1409011e2258edc805b38bc00180811b861954327844b16ca00b478b4005800202046e186550c9e00147178b65008e3c4c016c02d07f1011e7178dc301023b645b291811d82092c35784b900733b640458eae800b000c6e180010102001400ec4071e2500160018dc300020204796844116ca3cdc78f4001a5e6000c12580390be20004002844b086a20a445388350102195432c864f003a141429d85371c5e141c0879181005a1cec54d8a4513d2263c25c8f6f083a43ca016c51324b20054460401d8102196400e893104510076001824b007217c4000800508961abc21a882910be00f40fd8dc316be0f5c04086550cb2193c04d863d0d961bac2ff866706ca007402385391c5e00b4233873b15361e2c3c4804f08c61b743378cd70a320d5c41289270c4a0062027c4072085011e286850f145a011a00ec09b0c9e195436586eb0bfe020432c853b0a6e071c71785d50a1a143c00e801701c229140ed8677017a12e48ee403987ca000a002c0010006112c0018001086a11042278081000600140b38038808f101c8744039880e37ba002c0810caa193c0b38e03007237ea000c003010219543278001000a3a6c20691271bb6059c06980399d32179c2308015009d0016000824b000617c441788e11052229c040864f01360014226843f008a042401c809301b60dbc023950b088e0e9c166803f1df5011e32a864f01361b2c41f40458006020432a864f1ade1dcc5098e9300f2179c230804e8073000c21f84eb0102370c32a864f02122fec022804700721b2c34f821f2a15011e0b38e0c808b51e402294650aea25ba022cdbb1ba640b201cc09b0359001600080030c9e39ec226840d1c2a10cc70d912d059a3a6488d40018496000c2f8882f11c220c440380810c9e13b40008005087e113421980451c2a44b470d911b08c217ac03c8425039600e2022c433087e12f4022904b209e414c2f58b86808b220c2c6896e800b17c441788e11062201c414885f007a0f5c6a8913920ae1a3c441866f12de335ca8980cf0a32078c3ec811b008d000612580030be220bc4708831100e20a4453803d1b862d7c04086550c9e0004022800522721f5489740458136039c955869b038d0016001824b010213b4219844d0cb2000400281350a7638bc29b80eb1b861954327809b09b20ba436585d50cba17fc01c84bd2222018c03c82c5084a28b454a82d70e7a0e2a01cce1522363ecc33a40058002000c125808109da03ac2f88831100e370c5af809b043a195432c864f000a10fc2268433007213640228e15225a446c211846100f2013e28988c0808b12f4b0d81770b12101ca0b8e2f07fa43d201cd2ab0d3601da002cddb227210344849127027e44ba000c0eb0102141401680010102196409a85390a1a00146ed402d8caa193c040850525561a6c37980e71b86196404d851d1a8a22f40ed834309b5001609a809b0102087432c8bbd00c62b6a000c0030496137404080eb0a0a17c441888070136087400080050a3a14342628c3b1bb5001612580030be220c440384dd000205dc04080eb0a0a1fe401e809b043a196432780051bb6119c02293f9282e19f2002c58d164205dc29583a080070204001894d0072013c001802d00e203ac0408dc30caa1964327824b0136))))) (q (q (q (ReplayFast.packedGroup 6 0x260c0694127821200fc0218107801a38a2082c23b06ea02b611d80430502000425a803f008608ec14080ad04ee18bc22381270016092408482d905e20b7c0b58107020a3baa093c043021200fc42a41059576041409389ee820f00343d240ad8476010c140800b04ee18bc124810925ce010c084803f25b6010c084803f05b2042411d80430502002c13b862f049200fc16f80430502195c008810905261cb413b822d14820004119862f007e03ac1cf93bb15d6078408681db09fe22f40698415048202b44b4856d020d02b60568bf50646303a056cbf717e62fc40568bee84832d545a38b4f0ada0c8a11dc109008600fc005824322fa471c11d8c2905be0b641d6828304822b7466d4241812657d412086c50d9d090e0848043007e0b7c96582d9048609f41bb810d28ae14a4069844719064a8425a427d82920de2121c76713c908ee65f8fb684670424021803f259508b61498430821302d497986c90212087c0b191c7007e14e455d853b09f2365c22380d308c23afa10fd34926661d641c688b68213010c05a8163050209dc31786c9002200340058249043e4eec0e7810905f9087e02180b502c609dc14082270002471c10f403d814e2e4a01bcaad18022f5c6014035806e00f401a8dde806f00dc78040bd8f6a02f20b1c0b506e6029c0b18a8c814b029457f42258962282a10fc0a715fe2e5c55b8ba305822e92009c755002508760538afe821304249bb896083fb04243ab82b883bb000495441c795de4bdc57941af8912086c2e78762835b125c56041a19236247448388f117521f04360419d8fb232ec3cd419bab061a0c60f41999c222e720cad1810cf206720c5c2a518b20ad20b3c6170255034602b898880a313d428694bb0a9a3c9c2f7953b27f201444fe819280770a04000875b0c2e575200ec01d032a3fd2015c0932835007600e802b03164052015c6f7003a4934808803b1c8613fc114401da01a066480a86db03363b540178613003a390c06884e9005620a4418882f114e201c470893301f24b8429e81770af21e1c2d6900e80570074721819b1daa066480a89cb0076343a00ed2b903363b540178199202a40347f484e500563f0406a801d1e8a3154400946d10520ce44538fd127ea1d84a1b401da01a066480a819b00563f040b3814915d2460c3b0862f2ae214ec29b822913a638bc00e851a82cf3fa42728ed51fa209347fa88290c0a24b2015d00d0332066c0d08ae901b600fc7fa802b00ae18e46ff816725a21aacb0a41a1a02a3fa42728ed518aa068401f8d171fa2024c13b897f265e2e220d0cfe916ba36b20cdc19b1c863c1c574419b833200ec95c4199a57203347fa419593660724114402b9fd2404c76a957107aa00ac225900f13660d54574418b89fa08a201dcfe9201a4054308818b032a404c7fa901503320d5c7f4863d07d600ec125819a8077405476a86db1fd2139c01d89950f7e1a2c78e419b9daa139c01d8c5523e624b47e08507060906660e88ff4832b03ac0158ed51fea064630c862d0255062e3a087610d0e3f420c1c5cf0a6503663da810d01b1060638b95f91cf505fe18082fc82e3078c0f28a5482db218c31f85e082d717b42f2812a82cb552c08687f282c7029cab041598dfa04aa0a8c2df016a060a0a2d427139504fe1c28222825b04b455b412f96aa03c4590412d96fe0c245bb412b8cc2000432d410fa83209da084c78112c1040e496827681f71a5c59440e98c2e0c62073cb1d0d062c82071cafb0d062be2070cd691ce2113c74940d99ca6397421a8e5701c2036472c84071e723952070ce5b1ca6112c72e40d99ca6110472e40cd8c5a0312065c4a324290316202800114d102f60868e7a816b3e4c053809f804a4b5204bc0a71749022e078857f02d9020609481650c5e1de46c5402387a60f340e7802280ef40a43a1902480eb54ec07240718f42076a026d33d04f9011e00086d4808b185c4ac402b9fa2390c7f485f72019008e16782f8800b008c0a2800480470014000802a802b0bd416b4005800a4a84367802301264c2c0058015013d008e00292a111ee008ca0b8d130446000c367869f10a20a6c9ed85290a5e1dcc01cca6515e1008e9e08022800b1d8400284628047008c01c876114b63fea01cc96701263504367946f0136193432986cb12c21d5c04982250072105c01683132549001601186cb02e2194c47b809b12c21d5c45e80051a4a11f40ea81cf1942024a01cc09b0f96077415c402d84860a84096402b86ea2cc421d40238056008c016819b032226843e68039012624b431c8515144500e63b086ce805b01d4015402381361cbc01182cb282d00ae01585290a3e14cc49688450d9d00ae0158017289a558c9ef80170046076c04d800f02c623dc90b86cf2a76194c3b093f9117a024c074839313f100ae015809b2ac6008c0ed802d0002193432992590ec24fdca9d80931d0203644fc402d8056558c367402b928e505a011c7cb0e6238aa00ec3fd1f6604bc713400583b622f46304003807e008c8e74001800a020402780050002020432c8003003a2532001c001000a00b400180811b861964327824b01362534223845d01a63d4416c8129145a00ac3c188a5242e2cec01c84070dc900e6225844f01f6361200ecf5108e100160268039000200740718273000a) (ReplayFast.packedGroup 6 0xb360328b72818f160c06342cb8e4e0d743a442c58102497a15fc7b30f7a1b1a15ed0bd0d5a3d7a15dc08118ad0ae65598aa7156a29ac3938c0a856b485c9a842b394c600e473d42ad942231220c0c78703010aa632888ec854f0eec90e41a5834a019c0328a58834b069454140bd833202f2151c61b1b990a86203840f20890a7e55f84a8829f11cc66296008147118400e829f01460a8495b82d3029e29fa150c01d0daa0c2a14fc461053e028e1118d0f01462cfa14fc6d516f5053e060814e852b1a4c3f1937084fb1af45bd422594160b620f7d383077d065e0008b3f04f9059e8ca8abe82b300940cb4127808a07ba07fc0ff0e9501160938a2f0002341402284ad02d6485c0ac848506561ec4497816705be0b5ca188df10a4257c2103c1f71d9d065e00095f082cf3be40e88cd1001a065c3424159824e28bc0008d05008a1b2c0b5809b0c2e059c112886902b23be46688ae701a5056616f815905ad011604d80451d1505660b581592bd61de49ae9430824f57dc093802500024b52093c2a5061e29c40938bd3237e0a94027412794e2049c0b541ef80021d720eac6b7012d06f6a368b29224506ce2f1800b1b3506c61ae87c4834f007416c80b482a3054490b8151034e0444af841a796fe16045bc416983e205a40d98f310361054659c81510b1a2dfa0a8c15116f2159c0fc88a1016a1e8a0d2c06315e905462c18b3882971d6c06282bd1139047e134934c82132724a544005800a1b5207fd27b0b9103961dc81ef07a102060a4924680f7020403d86ce813f009c11b88e2810301ec4b386c901d101ee0008bb4809f1d8404f86630212013c0a592172bee155c3b08081013e03fc8ce816b096a175403d83910f51013e04f942d02a21d8404095f702d60f2402781a5023e0f0403d80e4834b047ca5b80a723ee069466282ba809f013c0a8c761013e0424331414b813e50b2084c3732b1503fe591846c813f000404f80810ec205ac084814b00fe05440408001016a04240a586cb0552464452381cf01fe2cdc6da90ea82a30bc41e487ce829757dc54382be821357dc00080b501021d840b5810922a22cdc15982bb22a2331439f82be81cb0afc3e9862d01c9042600080b50ec205ac49c8bd3011d0206afb876102d62e540008081101e027a040c761172a000468286cb003e57dc0b581090c2e0d4404081bd131a25540a88a03014104265ca86cb05521d840008d05016a05ac08482fb256e4a9438281d5039e0d1c1a081a7072a12b42e787b1129a1e144de84fb014104265ca86cb05523bdc5ca8001016a57dc187894d0212052c96a4013840e004a11ec00b047909f600082a284931f7c67442438c620d32120c02f09a9061e2fd81868477074c2e1420384062322119c6b505d5089630b8cb083c30fec8f64095abce2a7404a8a768383306c53f8b7f16722dec5b781e5020d06e62c09288835f15fc18181c10b8d065644f800f1d19041e3418924820306bc85b40438966010a07fc1091299010e55f801c801f02b401f800f00860b7c4c1894c801f010c0078105015a01de8e3801195ba12d400e400f807e010c16c800f00160044489845705e657d48e3821f07a634140fa8224802303fc0568043002200fc007932b122a490c7fd810118ea2b5c374832d1cfe18d42308ab70e8601dc21e9006820300440568ffb02022a941f14101815a0044921847f265603fc01f804305b20a0c16f8859020230a41d691c719b503fe00880ad008600fc7fd80ff2596041a07fc00d001635ac63e83fe81d3375c9214011807e010c42a803f00860b6416f80ad001e002c07f866301d234140498c7525a257d414791a916fe29fc9fb80111fea36a42e7839c81ff02b4005875b16fe004408393f715d64a7c6d44011815a0044006800b01fe06a45b98da927f22efa0bacecf081e3b6a093c6730cee14fa084cae9032a023a082c001050102b60828109008600fc16f82d9015a320c0f040ad820a00fc084804303720b7c1e480ad024e003c00684af143a02ec9ae834502ea075a0dcc105015a0da41b58367024e0424021803f001e00349e0810d05be0b641d682330d963ee471481b90476291c6cb423b875a08cc15483c9068e0bc40ed87cf02eb05d42ad855301a508ce36792a12add049e01f81050212010c16f8983088d04160218105238e049c7db823304762b743698b34847708ec02181271f6e471c0848c2922fa041405682410c6a2cfc11692b6848308cc09390b6847702b48e3803f046604248be8447253e13fc1b8422da5ce08b2119c03f0086042408281271f6e11fc16c82df075a471c614917d045b0a0c66d4127a38e04140568109008600fc007800b07a607340fa8127043e3414112cc750b81049e3e887cd06a61b141c241078a4e2b62082c043050202b413b8235021200fc006810502d638a2082c109007e010c16c828104ee18bc0568657020a19cc0c44105808602b4084803f04ee08d408340ad815a471c056810502124f04086921b075a08ec021803f001a0b6427f851d01a650a46b582e101a64854139821b14623c5424486b704610416979823a815b08ec08280ad024e4aa2056c043015a042401f82df130612d42234127807e02b408480430476000416c8273024e4d741124127815a00fc084804305be0b64093867903c3)) (q (ReplayFast.packedGroup 6 0x224455b889b11a256c401581c71c5e2bda015c0251f31009e0048007004e07448314027800e002430c8357004e2cfc0154027801209c47af8053003a557416a82cf1bbe3e94060876480131b5400e86bd006e00248668053004e012c8ef806904de032a034c01d004e092c6ef82e11e0253ec416885b01820c6a025c009000e433401b8ddf150e0b8400e804b04623c02025cc9100a500de029803705a23c0400490cd003a1af4013824b219e180c170802f103100de0038a870011009e03f801c8013009c004829d000d00a664182d323bd009e00e86bd219e002412590cd00a6009c1378f5f00523e9416885a91bbd00a65ed825710ad009e029801d20c62ad40608ddf05aa3c1c79f82f31ae50026003801d167e088c13e4007803a0024003830b004a57c4003c24b0012014c0348001000e09c413a8f5f20c645f4013883b10e600a409a93cf15d60d841d682b1066e0ce41979034805300746b982f31e0e4a7c223402780d2001c029827504e23d7c858801d083a32447d240078012014c003808523be0b6464182de800f092c8678f010c1e0074053802f042220a441a884300d2000431e90b100a6377c01382d31f4a10747af827320c6031486880290f0e1e3c00390cb009600dc3a0802f04962bac0c68bab05e500de8e395f9006d012e27f84f51ce20bcc50c402984e6418c86890cf00a60b4c7d2866d0496183c00e80a7005e084441688e71052210c3468029061a0424003402985d62ae2013c24b219e3c040348053211a0b5c727860f003a029c0178211105e21f400480c521a21e441d4837b262a55bca18896102d500260138081001209d485b4009803a002486686d501650026858804b004e02041ec801d24aa334415580c5001600a46ef8e7121a2030453f893b04aa3d7c0d9895d206a075c0678865001201b46378fa48103009c00e9063010202dc6ef8267018229fa05bcf0f00a50206013938305c242c4029801d014e092c03482711ebe094c5518839108e216c04082d123c60af2040c01d016e377a034d0cd081642c2013d0b1004e102c86640278102092c78082e12162007405380bb004e418c1398f5f0092267a013cf01010203cc091818f010a4e0c8588053003a0d5c07a88291086053401380ad135a01a41698f3e80d30b8400e80a71f4a0bf448088512179009e00e8f01005e092c025813501ea20c43fc8069018602fc06290d11052217c05d80a706ae09dc0fd83d9013633e43a9802702820b1406480eb028e082406e820d01ae40d486481bd05e21b8419d8f8b1f4a0a1c0ad837d104a09ac1f78813030a2d220a6c2e100a60074053829100f207620a0c35701361d4c0a040f38102063c78082e1029a03cc86741d99f4a240485e40f3a0c63c0414080c521a2007407a882d10b620a442182770176092c170805305d6001c84687910dde0c5a003c053003a029c1698fa50cda240414590bd000e276c73882f312124fec07990c909ba13bc0bb92292195053612590b1003a433c3078241105220d4551840b1ebe09cc8664081abe23c0400e81d920c609740c782e12162029c017840b219a433c3078081042220a441a8aa31ebe18bc562814183ea0532040c08102810766858840b219a46fc3b086632199075e19b834119ae40d20c7d383044a014a05bc0c1062d02ce35e807f84d22dea029c305003a02d40008b8d003a02d405b82711e0209cc83180f5040a1b24053823500a64e0c03f80b3141607f417a40f5848202ee30790ce8167007436482fd016607640e78fa500fe02dc05a80532162012c1ec938305c209c4780802f04e6418c00080a7105220bc42188e11202031486880bb05e602b468480c901ba29748648ddf2c3a063c8469479219502ee0538ba514a62c048e38295160501fe05b801d016a014c858804b04e609c478086c9026a01fc17e81cf03b226b4162895b01ea377a03fc135016e007405a80532162012c9c1823504e609c478080a700022e9412582f101760a640fa93cf00fe03148ba90cf23f22e7c35988a3172e12345cd40bb826a02dc00e80b500a642c402582711e0209cc00082050d9203d46ef91f70bca07f474a4053817607d400e86c90176073c17e80b7016a09cc83180a703ae0bcc029951f1bbd075e10e801c81771f4c00e86c901760bf405b80b504e6075c17f9359071e0f2a17fc0b7003a02d411bc23724b102ee05b801d016a08dc05d9258816f007405a824b0d92029c7af830506063c0418482e126ba0bfc05b80c523f2012401786cd0c4e49648584309803a02d4182800117190c1618290ce86070c2418190ce861318647af801d0d923e9417d82e3244e007405389871bbd0c0e182827112e60c0a182c01d219a1b540ea43039b6a477a157c2af0c550c068be93cf02190be6afb83cc842b00bc10a42b3821a0aca17ad1c718da2162110c3df0441052e4388362824f392c723844b1c7d04261dd8c2904ea0b5a062c14b243603140ac84b4818b0c0406286290be61d6c0b585ef15a218bc0668617024e2b7425484470142513417a935d08f6010416b8109070213dc6bb4127824e0be2180c0c50eb6485c44e42f9818a18bc04942f5957e478c25442f3827639c214fc4b1053d0bae45f81591f3230a20efc09b1126077a174caad15d60b960318b14834b2bac0fc93bb0349) (q (ReplayFast.packedGroup 6 0x91411181c080eb16640b4405194c203c453a401380ea30a4028804501360314950807527820eec1e895590396568c367885505b62b8434f869d0d364c3c30d80130bfe35dc3738c51026101d603a8051018a296c95080450d9e020430d916b001a3e341da864a8103454418783b1176d01d602880c514b60094022809b242e1b3c34e869b19f604343da95ef1ac101460ac86cf0d3e568c3d493db0da901168d08051077630a490d804480af568c09f40518daa0a6c02895e127b5014602887b112ca03143674051a42e012e1dd80a080770a84044903a806b3fec03a9242804300d40109092806b42b4851844121250086856842f089642a479c802080634adc014402b80021b3a014c4ad003f056436a400b8016377c20781591c09002e00580311c0e007c702801d009607548ef8c8305b1007e0158dc70052092c0288e0900161d8400f80b3156d00ae0158ddf0016360c30a80350052092c109882f10e60d8419b83570062101c0878dea8053014470480311bbe002c6c180351c0e00a416491bb0f2220bc43e84351bee0ea41bd9429034d00a6018800b1baa36b405a8029034d00c601d8031005635ac28f850d0a4e2c5422f8051818a4ef2018c01d006200ee6f584071bbd00c60188663277900c60538ddf0016360c30a80350496084441488a71d3a2a1c6b585070a2a1434018878d277a38046ef80c50562382422f898f27ea35a48ab8db88063477c04193bd04e64852005d3bd0016364c0188ef9001a09d4015801d04aa477c5789215056d002e6ef8031055635a40628e0909e23be4005802b016e25746dc8337274500c60628e090062377c01d8e01080e37ac02b93f8806300c40628e08806318646ef8031080e37ac31687d3024a04aa018cd931bbe00ac6e380311ad251546dc803b238a380201dcdc7006235a46ef86110d0e1d0401d40319bbe0314704803108be13ac701805111bd00c66ef802b080e37ac31681910eae477c2239627145a13fc90189fd162900ae01580310e82377c9de803b8322237a015c0310056371c1af803b02a2380c3a08135027635a48e38aba80770204015803a810300ac6e38e09026a04ec6b4801f1756111a015c2c30102382405d801f9c0e37543c88ddf006a360c8dd84351bee185441788e110f2380441888071052217c00f801d05be111c36484f5111636e4347802b1ad2367c05680dd1272020c04f40bb8586092c0408031016738241ab8ddf1b06111c8ef89831ad2101c2078deb132a07247004081810251a42234081818a38140258e06806304d404080b31b8e04ec6b493bd1b06371c6ef8615018a3824126882f11c200c46dc80bb1a3a237a05dce091c02117ca674031818a3824126882f11c2098c6ef861500621b749f48eb909ba13ac22f8e0301ba02ec0d48dd50f22381a05dc10b015a0072059c0b32779020604093bc816f09bc0d94081810202ce3b08ab68103371c09d8d69010204d46e3813b1ad24ef4223930506020be2040c4ff088d01fe34891c880db43e4207935a80d330a41dd83d105b6073c16b82fd00823234a954055a0fe3f4c35b908080a7047c9d7404b803a1b5416f81d4806f0aecb14402b8cda0aba013c26704d241e200bd31503b5002603693472791001e0138053000e2a1c1488d6b00560024066850d2192005c634935d07ee0cdc01b8f01237e201201bd0d1003a001c0048053014e00bc12f8613042220a442f803701a2418c0258e7105e62422025c00f041100de86886db206a03541924017800e009c6b5850d2192014c543828f0522007401580090c5a029c31c95fd07fa3d7c32f80fd1f32005c11e8255219e186419a90631e0240d419c84428057009c1708007001218b4029801d04960004015906304ea03141398f0121a247e47af935d048201244148835114e08bc19b80370a0e0ff45438fb3002e015414787610a1a0ac48648335206a4fd426e84e909c239c48658149032500de01380090056418c139800726ba1a22015c00700120d5c01582710206009c0298037256e0a4414984790d56001c004801d06ae00ac1388f010176090441488a70c5a026c283812921a201a46ff80c90096036c06e903521921b74261853d0ef5012e1ab802b004e014c01b92b7000e00241388f010c5a026c35582930252434400e80a7009501a600380090c5a026c01380370d56014c95b8293025243441ab802b04e23c0400e80a7015a012e73882f312120f548644037800e00240138357046e00ae0298007004e026c13b935d0946094ca7c82170f5a30cc0158a8709a20b44167838123bd00ae013805304a6128c00380090c5a116c16887a4804f00ac1ab8007003a00dc0138f01003a00ac12e80a70176083c417887300960d5c003827700c6506419b83608097014c0158357238e45f461480090c7a001c1f58ab914d62acc8af88cf111e104a01bcb3f01260c2a015c009003a00ac00080371ae600ac831801d000e0fac004863d049609cc7af80271e0203148fc8241105a216c867805300c6104c18b831d11220b8c35c88d11f4a2d9c0148508806f00ac1b990628057418c01580271e02007400480c523f2001c120882d10b62cfc67e8f990d5e018c18e402b804e3c0400e8009018a47e4003824110621fe459f8f5f009233f431e83eb1af6104c7cc8761111a) (ReplayFast.packedGroup 6 0x486c1858010805f12d456e8007002f103c0a1400d801a468490b944d29b6505c062804500064a7490d801706ea0d9c017804112f609bc10c809d00f200cc0378010806700cc3e5867b019100ce022807101ae03341fa829e805f393c16b876d04f5005e15190f11c9e0b5cae08016801b000c94e91a12ab2003400183d11316073c6fe91a3018a09ec11c80c323b500368d09217289a536c456823f06d2556499980690526030c29d40059746459c5c74003800a000c1dc8162800b00140068003006a1a74367400d800a003492194471ff5003600181ab029d001600181ab04520ee4027400381420b54006802f04c2001413d800303a6092c1528cc3282e3fec92180e902ea18e46bc8a87125a0f541058211066e0d1c1a085071052217c453803314520c1ca2d809f1aca14740e240338e1239fc11d8cd7131e3f0a017c00301420b5400681d3000a092c152941706ae18f4062800104e62d7c008802f042220a4417883511c200cc6c88ff51f1239242e78127148a112c495878f1e863f9450a85df0db20d942ed8aa30fbe1a5400c4033800200449fb800127f214742be8c03092e007474c85cf029d00be76e8ecf0802109c74c81f6801b02841dd80050496000c05082d519865134a0b83ad06ce0dd40ee832d001a09ec6bc804b216e28fc10d8f1500764adca16808900da2e1436e8144801b02841d6800506ce0dd40ee8373005e003400182d5198602141ab80c504e600cc026816b07ca2adc028805700a6147415c80670b5613d403582fb150e4854abd406b80c635ca033c4a90a0a2ef48ea405383ba147425a404d86ce0dd40ee8373156e013495b8d7300a2001c25a851d00c609e2028c499092e2ad2019c63d06ce0dd40ee8373282e0d5c019806700a64f1c0038591035a4fdc0b5842900a1015e02b827880a703141ba81dd06ce0ac426d805280cf2adc6ba83a115ba293c00384ab1e5500ce1ba8373006614e202bcb1518062fac6028b4b03d2041a019c0c516be51341b3832d06ea077412580a1054a505c04293f702d60ac41f284db006628145c38a13042a02b428c403386ea0dcc02993c70b2210a4019405386e60dd429b944d03ba02841528085095e50b495b80b280a31d840f7404d895e06b4003404b9af25482019c4071d4500be05083ad013a001401783c906e60d9c09987c2805f00141ba809d00f201cc05082d51986505c019802f018a022495292b728d202da017c003005e00141ba80730496028416a82a5073e02145af8211105a216c1e4837306ce1f0c06f811503ba012c026864700a21f443e68a2a809b014c0b8804c80a729ac1868b42809b01345548107157101361868bc3020e2f3a025cb5f005e092c042831d10320f1c0558b53009605c4026404b80f2159c2c685830ee6012c629404d809a05545f94051894620ac139861c8097147460180510f3a14443e183e5093217540034033800a0dd40ee809d00f20f243e180a105aa2d94a1684090fa616fa002c04b006600143b08f99003e00946278258809700cc00280a119865134a0b876127f2496468293f71f322a1c71780450b5e14841bc92a70ff500ce661804b150e00cc0028481003e0c2a025c005090242da019c033000a505c92180e90d9e50b2019c04b018a4c0c01980050006028416a82a5289a074c1088829114e014c6c88ff51f32173c0c180450b5e16ac26e84f50a7a0a14a3287b909a638ea029c03301420a94025800305aa074c002941700a638fc206801d1e7207ca029c0c52606084441488a700a640a47f9840d003a3ce40da4053a7ee141c062805327f23fac2be942280a74fdc283840d131e007479c93f90939012e00280a105aa3b3c76e8401084e3ce40fb4033800a028416a804b006651a476f403381420b54025817501420b540258edd006601e4103403381420b540259417054a00146618eb7000638840198edd1d9e014c0fb94110ba619c449b40539d9e0f5c7528edd0c1619b40ff8e21054a3b5c36d805310962084115862712023b447698e9908820072029cecf115e253c21a85070802109c2f38ed2806718f476e866d0ace0d5c11392d1131257d413682e11d920cdc4208cd71102219443088af108e240414582891da64b7403580330f72152476b404b81420b54001800528d2330ca0b80a1054a099403380af0b9e4f6ca168057256e01142d784f500964b442178052809709440f0804b1abd02be00e92431fea10347cc9259150e065c8c7405780ce09449ed8f3905de4adc7fd8d9125a20784025c9091e8d001605082d5015e012c3b08005077603aa025c0dd015e012c05082d50776015c075c1c100a611d422582ac80af1874a0b86d5004a4a8436780bb00ae52dc15981870259037633180252be1026e04d814a805b026c01640d7813618ea068c09b0c6d033604d856a80fb026c03e40cb813606da064c09b199d030e04d8cfa8177026c45a4081813621b2025c0a1075a1d7c050804b07761c5a025c75f018a505c27b8081009649748f180b72542015cad1855d025902de6cc829e81030284661941707764adc3af80c5113a57c42958025096a0202059c505049601bc1768b650ee635cc9ec80ad905a216c0318139155229ac55c81070639027e04d827b01121ddca5687110e1616f46a6408984f6227435440818daa)))) (q (q (ReplayFast.packedGroup 6 0x1c0268035002a0ad490b83bb009e009c9ae87b5020a2534546803d2bce190c6b64035a38e0eec001808f1299005e069846102010056aac9217014200542ce851d018a02a200ac59d000e485c00a80a102c21474026894d1be203ca00ac59d2935001e51a801507ca01440034015808a485c0838015092e002c3e380172ba200d40488b4a806b041c90b8ac914da190c15383bb0ece31940104017820e125c086801713ce038200bc107092e002c048806315c9005690b80a107764ad400b80150f61005e0838497000e031401a8016808b0ba490b852f021a010c02c85230106111c8ef85d1010a01143ff85f50fad021652b81bb000e11246de408381020284016800300a62bb4175828080fb00bc893407b8e2e57e489c4079aa5248741954027814e009c012407186ea09fa013c027054a03f2013c027014e485c15287a2804f009c90b80a7054a02845744001800201ea037cab900ca2dfa023d217008e4f0402ec0fd0049011e0889217014e4f0402e4041820602dc03b401f804e031485b8041003e165c0218079132204240389217282e0f9a00fc0c50082165c02187a7242e011c01385670dee01f4037801f010601c438f80370622002c0828b3b012a2c14321808924f9020e08486c90316125400e401f803e042485b406f80861e9c3d08027008e01042cb921700fa4cdc2a882df0c36007c38c86e900dd01f62108083157e0b6caf7800a80df0f7c03788e9290200743258494808352a43d3804300fa4cdc2d1808500820b6a042c04300fa4cdc2d185030bca52a402380270f4e02840428b3b092a002c003844f1b9502163d383f280fb011c03e87110de901f602380270f421bd438580c3121a01f2020c07900810006000808480a30004028406b800201aa084c0010441039e00080e6820f000460140978002025a082c001174900f6000803c8207000493240ad800202b207ec00108d503d60008e3881e700045c640eb800235ca074c0010e55038e0008cc081bf000463c40db800255c206bc00116a503360008be4817300045f940a380022f3204cc0011569024e0008b1c80f70004608407780023052039c00113e501b600089f4809b0004257404b80023032023c7a72435010602582da80670eec019403f805a0b5a019c0010082486c04c804715ba00fc06284fd096a00ca01fc02d007e02046148379009a38c46b8823f05d63722026c7ab0eea27ac0169592808f1ddca60403f8082026490d803f09fa37944b289ab00022b7425a80c5006500fe0008135008200fc90d8081005a0a943d884f50cc612d456e86491035010690b84cb005b0b548ac82d5005a3c3a017c001096900b60208ef9000201040d1921b005d00ae0008b8b009900460008010805310ec0294027800250b2012c02500023fc400884af103a33142308f88804b3fc4206801c803f1e7c76280812bc9000601295f1003e000401382d500f5009e082801f00060006000806c803f00ac34f802900021b3c023801f03ba04042918242803f000402395e127b62532009c5cf1461003e8e38013001e12d4299802507a60f340e783ad0126007c0138ec30a71009e8e3800f096a14cc00986cf004a024c1e981cf079a0eb400f8a43278201dc17e853905a62f441a580731c3e00c200fc6cf0c5e1ccc3ac93330ca60624378817f0059003e02991c7002600dc00f800f0cc6009c1d688890a722e444918bd1014602e2013d3cf238e00dc00f866300ee003c0138b7b019a2d0489440cd803e198c071841102760b1a013d1c7006e009a03bcc29002500de23f816715b9004e01b8093006e471c014869f00260f4c01283cd039a01dc1a481db048e33da03bd1a9019900de05a8076801f471c0078037096a004402980570cc635ac85b4037806e45f400791c7004a0654066d3330a7100de00791c7016a004401280290a721a7c10f400fa38e1cf48d480db001e02d4008801f079a14cc4e2400f801e45f48d480370a420652013c027003902a63fa80d30bce111a04ec6450b9a54443e08e18810f032455b404b85ae010404e40098b0a484c46688eb102a232c43a88d7094e1f741e19433270e0554776876b0706021c3cd86dd022e012c13580a90011032606480a701990346af78a5e819b004c00840c981923ac4065c3bb0101032600d921717462cec040839f0086004c1d88375174a2e6406887e302aa159caf781be8103020405dc37500a5020602982a90087010c36f875f0799010e05d870d0e0e02043af80c9238e010a064c05300361b2205dc7070e1a0cfc0ef80ba816f13740c0406f80de015a016c62f005902ce24d819a815f079c0d740ad826a059204fc49b0371026e18a819e811f4bcc05a408983ce079454c4085982a2d4c58f8bf280e7504c169808e8063015c03991bf171600c405a822d00ad01ce05a805700620a3c141847f19b500c602b803100ae4adc0298663150e12c485b406da4360a6a033c2550581015e15b95f080a72bacaf8404d96de2dfc59c883716f1012e1e380ab04b501168ef9435088d00ee3228ba8806b47548f785ed0bca4cdc38d80cb0135005690b80a10ba22282006c003001a00540208993242e505c0b7403395122eea00ac00d0ef203140019217282e02841cb803304f639dc1cb801500de03a2019c045001a485c05083970006) (q (ReplayFast.packedGroup 6 0x2adc030800f009e2bfa002c02700520114546800516760e7c90b83af174e2e643b58137156e00b6575802700524b54006c02700522a340028b3b09ba0004022800d073e0ef433283af174e06649b58b98801b009c0068029171e001459d80450cca485c9aa8ab7174e3cfc0528b968053003400284dd000201149e08a6b168607b49738b4700522bac8158ab716aa1dbc3b59271073e4f3c1ab836927a900a69e0800515c6018c535400d800a009c022800d0ace15a4014802d242e2cea016cae10eee485c5a74029801a13742bd400d800a011400087e300a2009c9f988d111e2003459d8a8d26e6485c07e400d800201440068ab7008a4fcc46888f10492232c4278005005229ac59c830d24320a0c00f801706ae0e7c1dd86a516a900a60008051001a2adc02293f311a223c412488cb109e0ee4014802d243100a60f880e514fe29548be88a103d60d5c1b38ab92a4a2a9a006c005004e003454693c114d500360008695008a1f8c0289213061a4c4446588d1298e213c478863d1222089c006802900e22ce2014c0e5077210ecaf8400d8002009c006894b174d003604080cb077a2cea002c001004e01140bb857f001a2adc01c82e10052032c54695ef000900a601c80450002251401480450afe003455b81e700020144b0788cd102a05dc26e8ab915524a4457589e68053003455b802700762a341d680288077011401c8945000100e60068ab715d601142bf817709ba0004086803b0b5e00e45b58bcf0d063a6a01dc00d010d00e601c817709ba01140f3800100a215fcb0788cd102a009c2d7809100762e9c59092e707b605545fa403b8d0601f201cc00d156e05dc0008027151a032c9738ab90d060802016c283002d007e34a8bd7268a2442007c0b5003d0036007802d008a1d042bf8177001a0d5c0008027185248bc1e98a8d2bde2e5c64a95490009007e0008051004e0114546809d16c50036007802d008a079c00080510afe583c4678907116605dc26e80270076003400f95ef16c602843228039016a368a01cc177014201540b18db2803f13742d38777077640ac1e8832b03961bdc00f856501fe12dc322803909e500363a0804503ce0004028960f119e241c0bb804b00aa01641dd8ae1002e0cac101877729521bdc06982ad065200345ba40598142058c4a640558e8205dc31e8d2917520cac3e083bb02c6305a025c0dd00a900ee0bb84dd004e4bcc01d83671852036201dc00100a201145878aa70122022a007c0450e8215fc0bb84dd000216bc01b84dd02ee011401d85af005a15fc000805115722f9c4a28091179e02bc9aa8b2106d2003a01dc35709ba05dc2d7802d008a1d042bf8001001e00dc1258001008a2ae401d894526aa2f3a007c04b001e2f9a025c74109ba000401bc68300f500b60228741000215fc0bb84dd009600b438b85af006e1d0c3949138806f13740bb802d0b5e012c31e8001008a079c028857f2c1e233c48380372a4a2dfc55c8091015e2c841b98054805b01140f3800100a215fcb0788cf120e01641d986f702ee1374195839f0776123c0164059808a079c00080512c1e233c483835706ba30a4016c0272b5e00b2025c001008a079c028857f2c1e233c48380370e4e0cdc0bb84dd0fc6009c75a8a5106ae1bdc37d803b00f227ac1cf83bb01a22e6201dc051004e01145d38b7f10462ae40488f3f073e0eb452f8bf4806f1c9c1ad803a805b1c9c19b87410002009c4da803b16c5000601b8027020a011400083bb005a01da000c09900023cfc0318092800301140258ab70fc2000401381050132016404980e501ae016c05180ab0122031a02dc0e501ae0264973902b01722df403b404b813210ec2d88095085500060138105008a021403b80a7005a10ec0008ab6805b02641d683b901722df406b4001808a009c082808500ee02240538f3f01260264039800101ae3ba44668815049601b4060805f00b6321c777936d009604ec076815302e6083418f886f019a0d9c772802d14f901ce0228027020a021403b8089014e3cfc0498ee9119e21ac46b87dd013207b4039806d02ee45f41ab83670746033408383c502360cf405f805f00b601d4677825b019e012c0ae9452814f0264215805725ce02e45be80d701ca02560308092811302140138105073e022404980e51e7e038c97380568113018c04c4085808a02640f68027020a30a4065902b242e2adc04980d71dd2233c46b880d010a026405f806108560d9c06681b102f20b72042d21701ae009c082902b0126032c55b83bb0132011405680c1190e012c041c7770b2e2b8202cc0610855013e1ab93ce8083043402040459566018c0328b1b25e62de201ec03d1641010e0738024807b00f401fc683004900f626e810d006b001c00a84dd006a279c05b8ab8806b001c00a8035238e486c26e80a7017a0eb41cf8ab7062a0acc1b3803d2bf22c845aa8bf517ce046c078828c807b001c01a87df073e0d5c26e8e7b007a00fc3938747120624144758045008604ba022cb1101e22d1a021c76b052e1acc3cc403faa7e2c3a01ec0070c8600d626e8040802b07e405d83d2800f001c2e78014802f00fc16d4015a436471c00a80db000e01340018016802b00d402191c7002a0ad402c8043002a001c1ba81f90776069405a85230242243a01ad1c70006) (ReplayFast.packedGroup 6 0x6c55b81e7205630a400b8a5506ae0a0c01492e715521dc43a78c43005629fc0338645175a03ea015c009001a0014556801f1572020c558804500021f8c028800f14d6308446588bb0ade00a49738aa925ba0b848158a5511ae055c00d8ab703ce092c9aa8317154e215ca8b82dd00924bec20d80b08053002400f8ab9001a40ac52a804500021f8c028800f14d6001455680831562308446b815700362adc0f38aa100ae17e4553951705ce0b7200fc01b156e0114004800f14d624fc006800100a2457c41b88d1155223c497383ad1542092453f8f3f14aa007c011c13d1e5e2a9a00fc0010d2a00240078a6b008a079c48c401b808a00240078a6b001a000402880c9157220dc554801b14aa4b9c1d6843b154217f453f401b800a00242968aac801f4f040064009801a0024815800e801300040048045001e0034072801f0035003e0048001003e0034022800f07720eec00dc94516a9003e004801f001a00040288045001e2c8400d843b002e2adc14189d11dd1006e00f8fb4801f00340048001008a22840f880170506486400d88528013007c004800d00a201145e780cb07762adc0118b0900c23ba45b488cf0bf2241c5e0800f0596159c46d4023801a002400f902b179d007e004801f00ae00a200fc009001a011400087e300a2007c55b8aeb278210ec1cf83ad0046270c4e38b0916862f0c2c28155009e03b42494023803e2adc1ba800d2782011400087e300a2008c186869510a623d448893450d8d007e979801e80470004022801b91a6006c909401f80c60034011917d0f0e00240008045161203ac53c92131196213c00f40238f0e00241b3802301d6010a011c051008a3ba446888f100461604007402392960002007c009000a00040288045001e2f02004c009001a159c00d83b9242e05a41f6401b8ace00341d08a890eee2b82004c02300a600bc00692e7005a008c00d8337008a000490988cd11d6232c45d8875156e00cc4cd899716de2dfc3b586f9007200c4578800922fa0ee41ab8075002e2ddc141815f0e9e00ec96e400996fe2dbc4cb899b008a000490988cd102a07b40158b39011a4a441d28008806303940184039806600b40118001007e2dfa004c0ed001100ce0008315002100be0168023000a037c07a8024805b008c0068005005a2dcc8158826805b0034011803300364b9c1dd8855002e0f4414981cd005a0584a54802f23bd00b606181191241008e9aa801b801a001400d8bdd00462f9c06583bb205630a41e88379039e00b45868d71047209bc1398dc8805b1c44385882a8047006c0068039004603945a240238072003402280012426006c01189e1119a23ac40a88cb05c207b43f1805125ce2bac79f8bd9156e0e7c3b5802d1dda50cc1c191d300a900e602280012426006c4f088cd11d6205446588bb10ea0b840f6800d0fc601445878039156e4b9c5ec876b0df2012c5a2802d1dda50cc1c180558e461c848e4404b801a4b9c5ec876b008a2adc4f089dd000a2f7400087e300a245f41dc835700ea005c5f0828302be151c2a2803b870e1b8406a8419016605b41924039808a0004909801b004600e43328b448073011400092130036008c4f089dd119a20540f6800d25ce10ec5ec839f252203b4027402396da008c0308b0e804700045b688d111e201145758ab70d06026a00dc00d0036008c01c80cb1b5630a201cc00100a22dfc18a80548047003400d93c10002008c01c8b388047006c00692e7008a0004170800500a2008c5b78039862a00fa011d213119a23ac40a88cb10ea07b43f1876b1dda50cc9488383270e0e948e9923b011a033c9e483211096212440388e101ee1c04007c00f2a2d006e02280012426233c435803b001a4b9c97981ed1196233440a88eb004600e455b801b278210ec1cf800505d2147c031804a80ab00bc00e404fa426233440a81ed001203bc948404b808a000490988cd11d6205446788b903da1f8c5888b2115c62c5c9ee8eed0ed64a444ab8681011a242c2b94039801a014402287272a2e258c9e0800100a200143a084c9001a4b9c698823905c2011469c802d09060eec614806904de09cc14980c31b9100b643a87e31dda1dac9c39433052e0e94016400b8182002a016c3830df248ec36e807e804700ec00680450002484c4658039001a00b40118ab6805b0f1402880450e4e545c016403b801a089c01d802386ea008a01dc00d044e0f1402280012426232c170800500a22adc393800f005a00e61b98023804609da016c00d26ba4b9c002804500021f8c5888b1516261a4c14b824f16421dc41dd8d712a3a2c62007c727078a484c46688eb119e241c43588cb0fc60d74a8c95750596452436e80cf00be1904a7b883d1076201c470886301f21c0c1938233286500360138a8d2ac22bac0478005004e2e745468001008a2adc0068ba10c86577437b8161011e0172006cab7001e009c59d808f004a01145468001001a484c46888f1119622ec02892f316c6191415f8403082a03742174029804a1a0c000400f808a009c54681ed00a2485c5d3800f073e03f49cb400fa79e485c55b8045004e2a34000800d24262344478837316c603f404d400d801a009c0229217001d0036013800d0089003e2c08ba6801b160c59d4005804e00a40068b63008a2a340f68005005a))) (q (ReplayFast.packedGroup 4 0x1c55c80050b1a29aa002d3c100090026000921b156e02640048a7f0c8a003c0008051000e2ae400d8357004e2a341d68aa90d0606846134009801e00240008ab70132001c55c87db0022005c553801f1542471c979802706ae295454693c1075a29ac554876b02aa190c8a4801905ee070c481401f956e005c553872700220264000800715721f6c34a801b06e6009c52a8a8d075a2aa414b86fe8037471c0004017a7160002008d21b0001003e96c80008013000496c8ab7013200149e08a6b03c629549798a7f0c8a0374004400d8b9e44da004c02103c6295404c8001000e2ae4ae886831d3e05ec70b8003238d00160138a8c800300440008357001a30a400f4001803600140048aad001a011400087e300a2003c535801f01960eec041902b07a230a455b8017156229540e582830ade308446788cb101a21d445d802315521dc496f8c430e9e05f40d8811d01f5008e0028009155a27ac1ac846f0e22044a00fc009001e29ac49f800d0002011455c801f25ce0eb4550805708763cfc55b802314a9007e0048ab90002011453581e715521dac1d2809e803700a40068009003e2ae400d8ab7008a003c53581e7000230a41ab84a08053011400087e300a200240078a6b001a0014556801f1572020c5588c21119622ec43a856f0776) (q (ReplayFast.packedGroup 3 0x1c5c008800d25e600f2006c001000e01bc00b8001002a2adc00786432bf2002c00384dd0e2e002459c80dd0b16003200bc065000900460318004801700040058015000e137438b80272782066407e9028801f003c01393c10209003e06b8001000e01dc00a95f90016137438b80052436471c00180911b6d002e00091c7002a001c26e8717000a002c18a800f008e2dfc9a883730069003e2c38001002a002c00485cf000e137401b400b8002471c1ab921b073e137400a8ab7000e01dc04b95f907720eb406b80410172162c29283690ed603a40ce400980020014028801d2436471c001800a800b000400a80090002) (ReplayFast.packedGroup 2 0x800b0006041c29580030022024a001c00b000a000c17292f30006001400582cc8007000429580070d0600240268001002a2adc002921b238e009400195f10c8601ac9ae82730025001e0058001000a001c60280630a562c82005c00b001e000400a800709ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35301 : (runProg 6 (evenMask 217) (s35301,get4 s35301 0) p35301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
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
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h36 h38 h68 h72 h88 h90 h96 h98 h100 h102 h108 h118 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s35301 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,(R Z7539 u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4448,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,(R (R Z5568 u26 26) u90 90),Z1817,Z1817⟩,⟨Z2541,Z7016,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z238 65),Z3613,(R Z7683 u118 118),(R u65 Z238 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4776 u72 72),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R u38 (R u36 Z2031 36) 38),Z6140,(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨Z2764,Z7142,Z2764,Z2764⟩⟩,⟨⟨Z496,Z3854,Z7795,Z496⟩,⟨(R Z1181 u95 95),Z4944,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 Z2178 108),(R Z6548 u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2989 u26 26),(R Z7250 u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z690,Z4140,Z690,Z690⟩,⟨Z1468,Z5241,Z1468,Z1468⟩,⟨(R u38 Z2362 38),Z6909,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3165 127),(R Z7402 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R (R Z7562 u88 88) u118 118),(R u65 Z30 65)⟩,⟨Z913,Z4640,Z913,Z913⟩,⟨Z1912,Z5818,Z1912,Z1912⟩,⟨(R u49 Z2597 49),(R Z7039 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3684,(R Z7710 u118 118),(R (R Z297 u72 72) u102 102)⟩,⟨Z1074,(R (R (R Z4799 u26 26) u72 72) u90 90),Z1074,Z1074⟩,⟨(R u36 Z2047 36),(R Z6228 u118 118),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2841 127),(R Z7172 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z539 79),Z3879,(R Z7821 u118 118),(R u79 Z539 79)⟩,⟨Z1248,(R (R Z4978 u26 26) u90 90),Z1248,Z1248⟩,⟨(R u108 Z2272 108),Z6591,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3019 63),Z7275,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z712,Z4232,Z712,Z712⟩,⟨Z1508,(R (R Z5335 u26 26) u90 90),Z1508,Z1508⟩,⟨Z2390,(R Z6944 u118 118),Z2390,Z2390⟩,⟨Z3209,(R Z7444 u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3514,Z7599,(R u65 Z67 65)⟩,⟨Z964,Z4710,Z964,Z964⟩,⟨(R u38 Z1936 38),Z5854,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2658,(R Z7087 u88 88),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z365 4),Z3739,(R Z7744 u98 98),(R u4 Z365 4)⟩,⟨Z1090,(R Z4880 u72 72),Z1090,Z1090⟩,⟨Z2108,(R Z6368 u88 88),Z2108,Z2108⟩,⟨Z2880,Z7198,Z2880,Z2880⟩⟩,⟨⟨(R u108 Z595 108),(R (R (R Z3996 u26 26) u72 72) u90 90),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1369,Z5087,Z1369,Z1369⟩,⟨Z2312,Z6643,Z2312,Z2312⟩,⟨Z3071,(R Z7309 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z731 15),Z4304,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1551 u90 90),(R (R Z5418 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6972 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7494 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3557,(R Z7644 u98 98),(R u4 Z158 4)⟩,⟨Z983,(R Z4748 u72 72),Z983,Z983⟩,⟨Z2004,(R Z6064 u98 98),Z2004,Z2004⟩,⟨(R Z2697 u100 100),(R Z7118 u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z447 65),Z3774,(R Z7767 u98 98),(R u65 Z447 65)⟩,⟨Z1129,(R Z4901 u72 72),Z1129,Z1129⟩,⟨Z2142,(R Z6495 u98 98),Z2142,Z2142⟩,⟨(R u49 Z2932 49),(R Z7217 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z643,(R (R Z4066 u26 26) u90 90),Z643,Z643⟩,⟨(R (R Z1415 u26 26) u32 32),Z5193,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2344,(R Z6887 u88 88),Z2344,Z2344⟩,⟨(R u108 Z3117 108),(R Z7358 u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z758,(R (R Z4371 u26 26) u90 90),Z758,Z758⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5516 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6995 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R (R Z7520 u88 88) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R (R Z7544 u88 88) u118 118),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4484,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 (R u4 Z1825 4) 36),(R (R Z5576 u26 26) u90 90),(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨(R u49 Z2545 49),Z7021,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3649,(R Z7688 u98 98),(R u38 Z256 38)⟩,⟨Z1045,(R Z4783 u72 72),Z1045,Z1045⟩,⟨(R u36 Z2035 36),Z6159,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u38 Z2770 38),Z7148,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R Z506 u90 90),Z3861,Z7800,(R Z506 u90 90)⟩,⟨Z1188,(R (R Z4952 u26 26) u90 90),Z1188,Z1188⟩,⟨(R Z2212 u44 44),(R Z6560 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2994,(R (R Z7255 u98 98) u118 118),Z2994,Z2994⟩⟩,⟨⟨Z694,Z4168,Z694,Z694⟩,⟨Z1478,Z5295,Z1478,Z1478⟩,⟨(R u38 Z2366 38),(R Z6915 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3182,(R (R Z7409 u88 88) u118 118),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R (R Z7566 u88 88) u118 118),Z35⟩,⟨Z922,Z4658,Z922,Z922⟩,⟨(R Z1922 u102 102),Z5830,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2621 113),Z7049,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3699,Z7727,(R u15 Z305 15)⟩,⟨Z1078,(R (R (R Z4814 u26 26) u72 72) u90 90),Z1078,Z1078⟩,⟨Z2064,(R Z6255 u98 98),Z2064,Z2064⟩,⟨(R u127 Z2850 127),Z7177,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3884,(R Z7830 u118 118),(R u79 Z550 79)⟩,⟨Z1274,Z5044,Z1274,Z1274⟩,⟨(R u108 Z2280 108),Z6600,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3031 63),(R Z7281 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z716,Z4256,Z716,Z716⟩,⟨(R (R Z1522 u26 26) u32 32),Z5345,(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨Z2397,(R Z6950 u88 88),Z2397,Z2397⟩,⟨(R (R Z3224 u118 118) u128 128),(R Z7450 u98 98),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3522,Z7604,(R u4 (R u1 Z91 1) 4)⟩,⟨Z969,Z4720,Z969,Z969⟩,⟨(R u38 Z1940 38),Z5860,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u36 Z2667 36),(R Z7092 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z406,Z3756,(R Z7748 u98 98),Z406⟩,⟨Z1094,(R Z4887 u72 72),Z1094,Z1094⟩,⟨Z2113,(R Z6391 u88 88),Z2113,Z2113⟩,⟨Z2885,(R Z7202 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u108 Z607 108),(R Z4022 u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1382,(R (R Z5107 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2326,Z6663,Z2326,Z2326⟩,⟨(R Z3094 u44 44),(R Z7316 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4316 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u96 Z1644 96),(R (R Z5425 u26 26) u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2477 u44 44),Z6978,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3247 63),(R Z7501 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u4 Z162 4),Z3572,(R Z7649 u98 98),(R u4 Z162 4)⟩,⟨(R u4 Z989 4),(R Z4752 u72 72),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2010,Z6075,Z2010,Z2010⟩,⟨(R u49 Z2705 49),Z7124,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z455,Z3817,Z7772,Z455⟩,⟨Z1136,Z4917,Z1136,Z1136⟩,⟨Z2146,Z6507,Z2146,Z2146⟩,⟨(R u113 Z2947 113),Z7229,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4092,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1426 96),(R (R Z5208 u26 26) u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2349,Z6894,Z2349,Z2349⟩,⟨(R u63 Z3127 63),(R Z7368 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4392 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1730 38),(R (R Z5524 u26 26) u90 90),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2528 113),(R Z7000 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R (R Z7524 u88 88) u98 98),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3449,(R Z7549 u88 88),(R u65 Z22 65)⟩,⟨Z887,Z4504,Z887,Z887⟩,⟨(R u36 (R u4 Z1837 4) 36),(R (R Z5581 u26 26) u90 90),(R u36 (R u4 Z1837 4) 36),(R u36 (R u4 Z1837 4) 36)⟩,⟨(R u49 Z2549 49),Z7031,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3656,(R Z7693 u98 98),(R u38 Z262 38)⟩,⟨Z1052,(R Z4787 u72 72),Z1052,Z1052⟩,⟨Z2039,(R Z6196 u98 98),Z2039,Z2039⟩,⟨(R u63 Z2811 63),Z7155,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z510 u90 90),Z3866,(R Z7806 u118 118),(R Z510 u90 90)⟩,⟨Z1195,(R (R Z4967 u26 26) u90 90),Z1195,Z1195⟩,⟨(R u108 Z2219 108),(R Z6567 u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3008,Z7259,Z3008,Z3008⟩⟩,⟨⟨Z702,Z4188,Z702,Z702⟩,⟨Z1482,Z5314,Z1482,Z1482⟩,⟨Z2375,Z6920,Z2375,Z2375⟩,⟨Z3195,(R Z7424 u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3495,(R Z7588 u98 98),(R u4 (R u1 Z39 1) 4)⟩,⟨Z940,Z4680,Z940,Z940⟩,⟨(R u38 Z1928 38),Z5839,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2632 113),(R Z7054 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z323,Z3706,(R Z7734 u98 98),Z323⟩,⟨Z1082,(R (R (R Z4821 u26 26) u72 72) u90 90),Z1082,Z1082⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z6288 u118 118),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2860,Z7185,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z557 79),(R Z3980 u72 72),Z7839,(R u79 Z557 79)⟩,⟨(R Z1285 u90 90),Z5051,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6616,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3050 127),(R Z7290 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z720,(R (R Z4260 u26 26) u90 90),Z720,Z720⟩,⟨(R u96 Z1530 96),Z5399,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2401,(R Z6955 u88 88),Z2401,Z2401⟩,⟨(R (R Z3229 u118 118) u128 128),Z7458,(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3538,Z7617,(R u65 Z127 65)⟩,⟨(R u4 Z973 4),(R Z4734 u72 72),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u38 Z1944 38),Z5867,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2682,Z7106,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z415 1),Z3761,(R Z7753 u98 98),(R u1 Z415 1)⟩,⟨Z1108,(R Z4892 u72 72),Z1108,Z1108⟩,⟨Z2125,Z6423,Z2125,Z2125⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),(R Z7206 u88 88),(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4036 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1390 u95 95),(R (R Z5111 u26 26) u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2330,(R Z6693 u118 118),Z2330,Z2330⟩,⟨Z3099,(R Z7322 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z746 79),Z4348,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z5484,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u108 Z2493 108),(R Z6982 u98 98),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3257 127),(R Z7505 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3582,Z7660,(R u1 Z213 1)⟩,⟨Z1000,(R Z4763 u72 72),Z1000,Z1000⟩,⟨Z2019,(R Z6095 u118 118),Z2019,Z2019⟩,⟨(R u113 Z2738 113),(R Z7130 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z472,Z3829,(R Z7780 u118 118),Z472⟩,⟨Z1167,(R (R Z4923 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2156,(R Z6535 u98 98),Z2156,Z2156⟩,⟨(R u113 Z2956 113),(R Z7238 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z659 79),Z4108,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1430,(R (R Z5227 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u38 Z2353 38),Z6900,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3140 63),Z7392,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z4408 u26 26) u90 90),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u36 Z1773 36),(R (R Z5528 u26 26) u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2532 113),Z7006,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R Z7554 u88 88),(R u65 Z26 65)⟩,⟨Z903,Z4632,Z903,Z903⟩,⟨(R u38 Z1879 38),Z5640,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2571 113),Z7035,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z290,Z3672,Z7699,Z290⟩,⟨Z1064,(R Z4795 u72 72),Z1064,Z1064⟩,⟨(R u38 (R u36 Z2043 36) 38),Z6207,(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,⟨(R u63 Z2826 63),Z7162,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z517 15),Z3875,Z7814,(R u15 Z517 15)⟩,⟨(R Z1204 u32 32),(R (R Z4974 u26 26) u90 90),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2229,Z6575,Z2229,Z2229⟩,⟨(R Z3015 u90 90),Z7264,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z707,(R (R Z4198 u26 26) u90 90),Z707,Z707⟩,⟨(R Z1496 u95 95),(R (R Z5328 u26 26) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2381,Z6934,Z2381,Z2381⟩,⟨Z3199,Z7436,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R Z7593 u98 98),(R u1 Z43 1)⟩,⟨Z950,Z4696,Z950,Z950⟩,⟨(R u38 Z1932 38),Z5846,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2636 113),(R Z7080 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3719,(R (R Z7739 u98 98) u118 118),(R u79 Z344 79)⟩,⟨Z1086,(R (R (R Z4825 u26 26) u72 72) u90 90),Z1086,Z1086⟩,⟨Z2084,(R Z6343 u118 118),Z2084,Z2084⟩,⟨Z2874,Z7191,Z2874,Z2874⟩⟩,⟨⟨(R u4 Z576 4),(R Z3992 u72 72),(R Z7851 u118 118),(R u4 Z576 4)⟩,⟨Z1343,(R (R Z5059 u26 26) u90 90),Z1343,Z1343⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6624 u118 118),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3061 127),Z7296,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4292,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u96 Z1540 96),Z5414,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6964,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7484 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3546,Z7629,(R Z139 u68 68)⟩,⟨(R u4 Z978 4),(R Z4744 u72 72),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1977,Z6044,Z1977,Z1977⟩,⟨Z2691,Z7111,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z437 65),Z3765,(R Z7763 u98 98),(R u65 Z437 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4896 u72 72),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2134,(R Z6455 u98 98),Z2134,Z2134⟩,⟨(R u49 Z2917 49),(R Z7211 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z630 15),Z4056,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1402,Z5174,Z1402,Z1402⟩,⟨Z2340,(R Z6703 u118 118),Z2340,Z2340⟩,⟨Z3106,Z7340,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z751 79),Z4364,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5509 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),(R Z6990 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R (R Z7512 u88 88) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3595,Z7670,(R u65 Z227 65)⟩,⟨(R Z1018 u88 88),(R Z4767 u72 72),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2027,(R Z6132 u98 98),Z2027,Z2027⟩,⟨(R u113 Z2745 113),(R (R Z7135 u98 98) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3842,Z7791,(R Z484 u26 26)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4934,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2166 108),(R Z6541 u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2976,Z7245,Z2976,Z2976⟩⟩,⟨⟨Z677,(R (R Z4133 u26 26) u90 90),Z677,Z677⟩,⟨(R Z1444 u90 90),(R (R Z5231 u26 26) u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2358,Z6905,Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z7396,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4418 u26 26) u90 90),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1812 u100 100),(R (R Z5560 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2537 113),Z7010,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,(R Z7535 u88 88),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R Z7540 u88 88),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4452,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1819 36),(R (R Z5569 u26 26) u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2542 49),Z7018,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,Z7684,(R u65 Z239 65)⟩,⟨Z1023,(R Z4777 u72 72),Z1023,Z1023⟩,⟨(R u38 Z2032 38),Z6143,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u38 Z2767 38),(R Z7143 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z498,Z3858,(R Z7796 u118 118),Z498⟩,⟨Z1183,Z4948,Z1183,Z1183⟩,⟨Z2181,(R Z6555 u98 98),Z2181,Z2181⟩,⟨(R Z2990 u26 26),(R Z7251 u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z691,Z4144,Z691,Z691⟩,⟨Z1470,Z5285,Z1470,Z1470⟩,⟨(R u38 Z2363 38),Z6910,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3166 127),(R Z7404 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z7563 u88 88),(R u65 Z31 65)⟩,⟨(R Z914 u90 90),Z4648,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1918 u102 102),Z5823,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2598 49),(R Z7043 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3686,Z7715,(R Z298 u102 102)⟩,⟨Z1075,(R Z4810 u72 72),Z1075,Z1075⟩,⟨(R u36 Z2048 36),Z6235,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2846 127),Z7173,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z543 79),Z3880,Z7822,(R u79 Z543 79)⟩,⟨Z1254,Z4988,Z1254,Z1254⟩,⟨(R u108 Z2274 108),(R Z6595 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3023 63),(R Z7276 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z713,Z4236,Z713,Z713⟩,⟨Z1509,(R (R Z5336 u26 26) u90 90),Z1509,Z1509⟩,⟨Z2393,(R Z6947 u88 88),Z2393,Z2393⟩,⟨Z3210,(R Z7445 u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,Z7601,(R u65 Z69 65)⟩,⟨Z965,Z4712,Z965,Z965⟩,⟨(R u38 Z1937 38),Z5855,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u36 Z2664 36),(R Z7088 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u4 Z370 4),Z3742,(R Z7745 u98 98),(R u4 Z370 4)⟩,⟨Z1091,(R Z4883 u72 72),Z1091,Z1091⟩,⟨Z2109,(R Z6372 u88 88),Z2109,Z2109⟩,⟨Z2882,Z7199,Z2882,Z2882⟩⟩,⟨⟨(R u108 Z601 108),(R Z4000 u72 72),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1371,(R (R Z5088 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2316,(R Z6647 u118 118),Z2316,Z2316⟩,⟨Z3086,(R (R Z7310 u88 88) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4313 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5419 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2454,Z6973,Z2454,Z2454⟩,⟨(R u63 Z3242 63),(R Z7495 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),Z3559,(R Z7645 u98 98),(R u36 (R u4 Z159 4) 36)⟩,⟨(R u4 Z984 4),(R Z4749 u72 72),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2006,Z6067,Z2006,Z2006⟩,⟨(R Z2698 u100 100),Z7119,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z449 65),Z3793,(R (R Z7768 u98 98) u118 118),(R u65 Z449 65)⟩,⟨Z1130,(R (R Z4907 u26 26) u90 90),Z1130,Z1130⟩,⟨Z2143,(R Z6496 u98 98),Z2143,Z2143⟩,⟨(R u113 Z2940 113),Z7226,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4067 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1418 u26 26),(R (R Z5194 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2345,(R Z6891 u98 98),Z2345,Z2345⟩,⟨(R Z3119 u128 128),(R Z7359 u98 98),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4372 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5517 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6997 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z7521 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R Z7545 u88 88),(R u65 Z19 65)⟩,⟨Z864,Z4492,Z864,Z864⟩,⟨(R u36 (R u4 Z1828 4) 36),(R (R Z5577 u26 26) u90 90),(R u36 (R u4 Z1828 4) 36),(R u36 (R u4 Z1828 4) 36)⟩,⟨(R u49 Z2546 49),Z7023,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u38 Z257 38),Z3651,(R Z7689 u98 98),(R u38 Z257 38)⟩,⟨Z1046,(R Z4784 u72 72),Z1046,Z1046⟩,⟨(R u36 Z2036 36),(R Z6163 u118 118),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u38 Z2773 38),(R Z7150 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z507,Z3862,(R Z7801 u118 118),Z507⟩,⟨Z1189,Z4953,Z1189,Z1189⟩,⟨(R Z2214 u44 44),(R (R Z6561 u98 98) u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2997,(R Z7256 u98 98),Z2997,Z2997⟩⟩,⟨⟨Z695,Z4172,Z695,Z695⟩,⟨Z1479,Z5307,Z1479,Z1479⟩,⟨Z2367,Z6916,Z2367,Z2367⟩,⟨Z3188,(R Z7413 u98 98),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3489,(R Z7568 u98 98),(R u4 (R u1 Z36 1) 4)⟩,⟨Z924,Z4660,Z924,Z924⟩,⟨Z1923,Z5831,Z1923,Z1923⟩,⟨(R u113 Z2622 113),Z7050,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3701,(R Z7728 u118 118),(R u15 Z308 15)⟩,⟨Z1079,(R (R (R Z4818 u26 26) u72 72) u90 90),Z1079,Z1079⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6256 u98 98),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2852 127),(R Z7178 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3885,Z7831,(R u79 Z551 79)⟩,⟨Z1280,Z5047,Z1280,Z1280⟩,⟨(R u108 Z2281 108),Z6603,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u63 Z3037 63),Z7287,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z717,(R (R Z4257 u26 26) u90 90),Z717,Z717⟩,⟨(R (R Z1526 u26 26) u32 32),Z5351,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R Z2398 u102 102),(R Z6951 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R (R Z3225 u118 118) u128 128),(R (R Z7451 u98 98) u118 118),(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3524,(R Z7610 u118 118),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,Z4724,Z970,Z970⟩,⟨(R u38 Z1941 38),Z5863,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2669,(R (R Z7093 u88 88) u118 118),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z408 1),Z3758,(R Z7750 u98 98),(R u1 Z408 1)⟩,⟨Z1095,(R Z4888 u72 72),Z1095,Z1095⟩,⟨Z2115,(R (R Z6396 u88 88) u118 118),Z2115,Z2115⟩,⟨Z2891,(R Z7203 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u108 Z610 108),(R Z4028 u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1387,(R (R Z5108 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2327,(R Z6667 u118 118),Z2327,Z2327⟩,⟨(R Z3095 u44 44),(R Z7317 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z742 79),Z4320,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z5427 u26 26) u90 90),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2478,Z6979,Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R (R Z7502 u88 88) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z194,Z3575,(R (R Z7650 u98 98) u118 118),Z194⟩,⟨(R u4 Z990 4),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2013,Z6087,Z2013,Z2013⟩,⟨(R u49 Z2706 49),(R Z7126 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z459,Z3823,(R Z7774 u118 118),Z459⟩,⟨Z1153,Z4920,Z1153,Z1153⟩,⟨Z2153,Z6519,Z2153,Z2153⟩,⟨(R u113 Z2952 113),Z7231,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z656 79),Z4098,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1427 96),Z5219,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u38 Z2350 38),Z6895,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3128 63),Z7380,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4396 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,(R (R Z5525 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2529 113),Z7002,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,(R (R Z7525 u88 88) u98 98),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R (R Z7550 u88 88) u118 118),(R u65 Z23 65)⟩,⟨(R Z888 u26 26),Z4512,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u36 Z1839 36) u44 44),(R (R Z5583 u26 26) u90 90),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u49 Z2550 49),(R Z7032 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3661,(R Z7694 u98 98),(R u38 Z263 38)⟩,⟨Z1053,(R Z4791 u72 72),Z1053,Z1053⟩,⟨Z2040,Z6199,Z2040,Z2040⟩,⟨(R u63 Z2814 63),(R Z7156 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z511 u90 90),Z3868,Z7807,(R Z511 u90 90)⟩,⟨Z1198,(R (R Z4971 u26 26) u90 90),Z1198,Z1198⟩,⟨(R u108 Z2223 108),(R Z6568 u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3012,Z7261,Z3012,Z3012⟩⟩,⟨⟨Z704,Z4192,Z704,Z704⟩,⟨Z1491,Z5325,Z1491,Z1491⟩,⟨Z2377,Z6925,Z2377,Z2377⟩,⟨Z3196,(R Z7432 u118 118),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R Z7589 u98 98),(R u1 Z40 1)⟩,⟨Z941,Z4684,Z941,Z941⟩,⟨(R u38 Z1929 38),Z5840,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2633 113),(R Z7058 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3710,(R Z7735 u98 98),(R u79 Z340 79)⟩,⟨Z1083,(R (R (R Z4822 u26 26) u72 72) u90 90),Z1083,Z1083⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z6311 u98 98),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2863,(R Z7186 u118 118),Z2863,Z2863⟩⟩,⟨⟨Z562,(R Z3984 u72 72),(R Z7842 u118 118),Z562⟩,⟨(R Z1286 u90 90),Z5053,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6619,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u127 Z3051 127),Z7291,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z721,Z4264,Z721,Z721⟩,⟨Z1534,Z5408,Z1534,Z1534⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6956 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),(R Z7459 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,(R Z7621 u118 118),(R u65 Z128 65)⟩,⟨Z975,(R Z4735 u72 72),Z975,Z975⟩,⟨(R u38 Z1946 38),Z5870,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2684,(R Z7108 u98 98),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z423 1),Z3762,(R Z7755 u98 98),(R u1 Z423 1)⟩,⟨Z1110,(R Z4893 u72 72),Z1110,Z1110⟩,⟨Z2130,Z6428,Z2130,Z2130⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z7207 u88 88),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4038 u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1392 u95 95),(R (R Z5112 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2331,(R Z6695 u118 118),Z2331,Z2331⟩,⟨(R u108 Z3100 108),Z7329,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z747 79),Z4352,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z5500,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2495,Z6984,Z2495,Z2495⟩,⟨(R u127 Z3258 127),(R Z7508 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3585,Z7663,(R u65 Z221 65)⟩,⟨Z1005,(R Z4764 u72 72),Z1005,Z1005⟩,⟨Z2022,(R Z6096 u118 118),Z2022,Z2022⟩,⟨(R u113 Z2739 113),(R Z7131 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3830,Z7783,(R Z480 u26 26)⟩,⟨Z1168,Z4929,Z1168,Z1168⟩,⟨(R Z2159 u44 44),(R Z6536 u98 98),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2958 113),Z7239,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4112,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 Z1437 96),(R (R Z5228 u26 26) u90 90),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2354,Z6901,Z2354,Z2354⟩,⟨(R u127 Z3151 127),(R Z7393 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4409 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1791,(R (R Z5529 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u113 Z2533 113),(R Z7007 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3335,(R (R Z7530 u88 88) u98 98),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R (R Z7555 u88 88) u118 118),(R u65 Z27 65)⟩,⟨Z906,Z4634,Z906,Z906⟩,⟨(R u38 Z1880 38),Z5650,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2576 113),(R Z7036 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3680,Z7702,(R Z294 u72 72)⟩,⟨Z1070,(R Z4796 u72 72),Z1070,Z1070⟩,⟨(R u38 Z2044 38),Z6219,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2834 127),(R Z7168 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3876,(R Z7817 u118 118),(R u15 Z518 15)⟩,⟨Z1205,(R (R Z4975 u26 26) u90 90),Z1205,Z1205⟩,⟨Z2241,Z6579,Z2241,Z2241⟩,⟨(R Z3016 u90 90),Z7268,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z708,(R (R Z4199 u26 26) u90 90),Z708,Z708⟩,⟨(R Z1497 u95 95),(R (R Z5332 u26 26) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2384,Z6935,Z2384,Z2384⟩,⟨Z3200,Z7437,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R Z7594 u98 98),(R u1 Z44 1)⟩,⟨Z951,Z4700,Z951,Z951⟩,⟨(R u38 Z1933 38),Z5847,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2645,(R Z7082 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z346 79),Z3733,(R Z7740 u98 98),(R u79 Z346 79)⟩,⟨Z1087,(R Z4832 u72 72),Z1087,Z1087⟩,⟨Z2104,(R Z6344 u118 118),Z2104,Z2104⟩,⟨Z2875,(R Z7192 u98 98),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z579 4),(R (R (R Z3993 u26 26) u72 72) u90 90),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1344,(R (R Z5074 u26 26) u90 90),Z1344,Z1344⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6627,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u127 Z3062 127),Z7304,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4296,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 Z1541 96),Z5415,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6969 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),Z7485,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3547,Z7631,(R u4 Z146 4)⟩,⟨(R u4 Z980 4),(R Z4745 u72 72),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1978,(R Z6048 u88 88),Z1978,Z1978⟩,⟨(R Z2694 u100 100),Z7114,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z440 65),Z3769,(R (R Z7764 u98 98) u118 118),(R u65 Z440 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4897 u72 72),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2135,(R Z6456 u98 98),Z2135,Z2135⟩,⟨(R u49 Z2920 49),(R Z7212 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z632 15),Z4058,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1403,Z5179,Z1403,Z1403⟩,⟨Z2341,(R Z6704 u118 118),Z2341,Z2341⟩,⟨(R u108 Z3111 108),(R Z7341 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z753 79),Z4368,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5513 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2511 49),(R Z6992 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R Z7515 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3596,(R Z7671 u118 118),(R u65 Z232 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4768 u72 72),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2028,Z6135,Z2028,Z2028⟩,⟨(R Z2750 u118 118),(R Z7136 u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z485 u26 26),Z3847,(R Z7792 u118 118),(R Z485 u26 26)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4936,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2169,(R Z6543 u98 98),Z2169,Z2169⟩,⟨Z2977,(R Z7246 u118 118),Z2977,Z2977⟩⟩,⟨⟨Z682,(R (R Z4134 u26 26) u90 90),Z682,Z682⟩,⟨Z1447,(R (R Z5232 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u38 Z2359 38),Z6906,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3162 127),(R Z7399 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4420 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1813 u100 100),(R (R Z5562 u26 26) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2538 113),Z7012,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3382,(R Z7536 u88 88),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R Z7542 u88 88),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4456,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1821 36),(R (R Z5571 u26 26) u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2543 49),Z7019,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z247,Z3642,(R Z7685 u118 118),Z247⟩,⟨Z1025,(R Z4780 u72 72),Z1025,Z1025⟩,⟨(R u38 Z2033 38),Z6155,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2768,Z7144,Z2768,Z2768⟩⟩,⟨⟨Z500,Z3859,Z7797,Z500⟩,⟨Z1185,Z4949,Z1185,Z1185⟩,⟨(R Z2187 u98 98),(R Z6556 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2991 u26 26),(R Z7253 u98 98),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z692,Z4160,Z692,Z692⟩,⟨Z1471,Z5288,Z1471,Z1471⟩,⟨Z2364,Z6913,Z2364,Z2364⟩,⟨Z3175,(R Z7407 u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R (R Z7564 u88 88) u118 118),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),Z4656,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1919 u102 102),Z5824,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2607 49),Z7044,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3688,(R Z7716 u118 118),(R (R Z299 u72 72) u102 102)⟩,⟨Z1076,(R Z4811 u72 72),Z1076,Z1076⟩,⟨(R u36 Z2049 36),Z6243,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2847 127),(R Z7174 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z544 79),Z3881,Z7827,(R u79 Z544 79)⟩,⟨(R Z1259 u26 26),Z5031,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2275 108),(R Z6596 u118 118),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3024 63),Z7277,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z714,Z4240,Z714,Z714⟩,⟨Z1510,(R (R Z5337 u26 26) u90 90),Z1510,Z1510⟩,⟨(R Z2395 u102 102),(R Z6948 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3213,(R Z7446 u98 98),Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z88,Z3519,Z7602,Z88⟩,⟨Z966,Z4716,Z966,Z966⟩,⟨(R u38 Z1938 38),Z5857,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2665,(R Z7089 u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z372 4),Z3747,(R (R Z7746 u98 98) u118 118),(R u4 Z372 4)⟩,⟨Z1092,(R Z4884 u72 72),Z1092,Z1092⟩,⟨Z2110,(R Z6375 u88 88),Z2110,Z2110⟩,⟨Z2883,(R Z7200 u118 118),Z2883,Z2883⟩⟩,⟨⟨Z603,(R Z4004 u72 72),Z603,Z603⟩,⟨Z1375,(R (R Z5102 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2318,Z6651,Z2318,Z2318⟩,⟨(R Z3092 u44 44),(R Z7313 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4314 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5423 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2475 u44 44),Z6974,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3244 63),(R Z7498 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),Z3560,(R Z7646 u98 98),(R u36 (R u4 Z160 4) 36)⟩,⟨(R u4 Z986 4),(R Z4750 u72 72),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2007,Z6068,Z2007,Z2007⟩,⟨(R Z2699 u100 100),Z7120,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z450 65),Z3810,Z7769,(R u65 Z450 65)⟩,⟨Z1133,Z4914,Z1133,Z1133⟩,⟨Z2144,Z6499,Z2144,Z2144⟩,⟨(R u113 Z2943 113),Z7227,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4068 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5205,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2347,Z6892,Z2347,Z2347⟩,⟨Z3124,(R (R Z7360 u98 98) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4374 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 (R u36 Z1723 36) 38),(R (R Z5518 u26 26) u90 90),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R u113 Z2526 113),(R Z6998 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R (R Z7522 u88 88) u98 98),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R Z7546 u88 88),(R u65 Z20 65)⟩,⟨(R Z885 u26 26),Z4496,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 (R u4 Z1831 4) 36),(R (R Z5578 u26 26) u90 90),(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨(R u49 Z2547 49),(R Z7025 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z258,Z3652,(R Z7690 u98 98),Z258⟩,⟨Z1048,(R (R (R Z4785 u26 26) u72 72) u90 90),Z1048,Z1048⟩,⟨(R u36 Z2037 36),(R Z6164 u118 118),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2775,Z7151,Z2775,Z2775⟩⟩,⟨⟨(R Z508 u90 90),Z3863,Z7802,(R Z508 u90 90)⟩,⟨Z1192,Z4962,Z1192,Z1192⟩,⟨(R u108 Z2217 108),(R (R Z6563 u98 98) u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3002,Z7257,Z3002,Z3002⟩⟩,⟨⟨Z696,Z4176,Z696,Z696⟩,⟨Z1480,Z5311,Z1480,Z1480⟩,⟨(R u38 Z2368 38),Z6917,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3192,(R Z7421 u118 118),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3491,(R Z7586 u118 118),(R u4 (R u1 Z37 1) 4)⟩,⟨Z935,Z4664,Z935,Z935⟩,⟨(R u38 Z1925 38),Z5832,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2623 113),(R Z7051 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3703,(R Z7730 u118 118),(R u15 Z309 15)⟩,⟨Z1080,(R (R (R Z4819 u26 26) u72 72) u90 90),Z1080,Z1080⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z6283,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨Z2855,Z7181,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z555 79),Z3886,(R Z7832 u118 118),(R u79 Z555 79)⟩,⟨(R Z1282 u90 90),Z5048,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2284 108),Z6607,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3045 127),(R Z7288 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z718,(R (R Z4258 u26 26) u90 90),Z718,Z718⟩,⟨(R u96 Z1528 96),Z5360,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2399 u102 102),(R Z6952 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3226 u128 128),(R Z7452 u98 98),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3525,Z7611,(R u1 Z104 1)⟩,⟨Z971,Z4732,Z971,Z971⟩,⟨(R u38 Z1942 38),Z5865,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2678,(R Z7094 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z411 1),Z3759,(R Z7751 u98 98),(R u1 Z411 1)⟩,⟨Z1096,(R Z4889 u72 72),Z1096,Z1096⟩,⟨Z2121,(R Z6411 u98 98),Z2121,Z2121⟩,⟨(R (R Z2906 u118 118) u128 128),(R Z7204 u88 88),(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4032 u72 72),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1388 u95 95),(R (R Z5109 u26 26) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2328,(R Z6668 u118 118),Z2328,Z2328⟩,⟨(R Z3096 u44 44),(R (R Z7318 u88 88) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z743 79),Z4324,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R Z5428 u26 26) u90 90),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R Z2479 u44 44),(R Z6980 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7503 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3578,(R Z7651 u98 98),(R u1 Z200 1)⟩,⟨Z992,(R Z4761 u72 72),Z992,Z992⟩,⟨Z2015,Z6088,Z2015,Z2015⟩,⟨(R u49 Z2707 49),(R Z7128 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z460,Z3826,Z7775,Z460⟩,⟨Z1154,Z4921,Z1154,Z1154⟩,⟨Z2154,(R Z6527 u118 118),Z2154,Z2154⟩,⟨(R u113 Z2953 113),Z7235,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z657 79),Z4100,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1428,(R (R Z5222 u26 26) u90 90),Z1428,Z1428⟩,⟨Z2351,Z6898,Z2351,Z2351⟩,⟨(R u63 Z3137 63),Z7382,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4400 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1770 36),(R (R Z5526 u26 26) u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2530 113),Z7003,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R (R Z7527 u88 88) u98 98),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R Z7551 u88 88),(R u65 Z24 65)⟩,⟨(R Z889 u26 26),Z4624,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1871,(R (R Z5585 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u49 Z2551 49),Z7033,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3665,(R (R Z7695 u98 98) u118 118),(R u38 Z267 38)⟩,⟨Z1058,(R Z4792 u72 72),Z1058,Z1058⟩,⟨(R u38 (R u36 Z2041 36) 38),Z6200,(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,⟨(R u63 Z2815 63),Z7157,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z512,Z3873,Z7812,Z512⟩,⟨Z1201,(R (R Z4972 u26 26) u90 90),Z1201,Z1201⟩,⟨(R u108 Z2224 108),Z6571,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3013 u90 90),Z7262,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z705,Z4196,Z705,Z705⟩,⟨(R Z1494 u95 95),Z5326,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2378,Z6929,Z2378,Z2378⟩,⟨Z3197,Z7433,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R Z7590 u98 98),(R u1 Z41 1)⟩,⟨Z948,Z4692,Z948,Z948⟩,⟨(R u38 Z1930 38),Z5843,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2634 113),Z7065,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3716,(R Z7737 u98 98),(R u79 Z341 79)⟩,⟨Z1084,(R (R (R Z4823 u26 26) u72 72) u90 90),Z1084,Z1084⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z6312 u98 98),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2870,Z7187,Z2870,Z2870⟩⟩,⟨⟨Z565,(R Z3985 u72 72),(R Z7849 u118 118),Z565⟩,⟨Z1287,Z5054,Z1287,Z1287⟩,⟨(R u108 Z2291 108),Z6620,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3056 127),(R Z7292 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z722,Z4268,Z722,Z722⟩,⟨Z1535,Z5411,Z1535,Z1535⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6957 u88 88) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7466 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3543,Z7622,(R u65 Z129 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4737 u26 26) u72 72) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u38 Z1947 38),Z6032,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2686,Z7109,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z426 1),Z3763,(R (R Z7757 u98 98) u118 118),(R u1 Z426 1)⟩,⟨Z1119,(R Z4894 u72 72),Z1119,Z1119⟩,⟨Z2131,Z6439,Z2131,Z2131⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),(R Z7208 u88 88),(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4040 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1393 u95 95),(R (R Z5114 u26 26) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2338,(R Z6696 u118 118),Z2338,Z2338⟩,⟨Z3101,Z7331,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z748 79),Z4356,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1659,Z5502,Z1659,Z1659⟩,⟨(R u108 Z2498 108),Z6985,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3260 127),(R Z7509 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3589,(R Z7665 u118 118),(R u65 Z225 65)⟩,⟨Z1011,(R Z4765 u72 72),Z1011,Z1011⟩,⟨Z2024,Z6100,Z2024,Z2024⟩,⟨(R u113 Z2743 113),(R Z7133 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3831,(R Z7785 u118 118),(R Z482 u26 26)⟩,⟨Z1171,Z4930,Z1171,Z1171⟩,⟨(R u108 Z2163 108),(R Z6539 u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2961,Z7240,Z2961,Z2961⟩⟩,⟨⟨Z669,Z4120,Z669,Z669⟩,⟨(R u96 Z1438 96),(R (R Z5229 u26 26) u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u38 Z2356 38),Z6902,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3152 127),Z7394,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4411 u26 26) u90 90),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1808,(R (R Z5531 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u113 Z2534 113),Z7008,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3341,(R Z7532 u88 88),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R Z7556 u88 88),(R u65 Z28 65)⟩,⟨(R Z911 u90 90),Z4636,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1897,Z5698,Z1897,Z1897⟩,⟨(R (R Z2593 u98 98) u118 118),Z7037,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3682,(R Z7703 u118 118),(R (R Z295 u72 72) u102 102)⟩,⟨Z1071,(R Z4797 u72 72),Z1071,Z1071⟩,⟨(R u38 Z2045 38),Z6223,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2837 127),Z7169,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3877,Z7819,(R u15 Z519 15)⟩,⟨(R Z1208 u32 32),(R (R Z4976 u26 26) u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 Z2269 108),Z6580,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3017 u90 90),(R Z7270 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z710,(R (R Z4200 u26 26) u90 90),Z710,Z710⟩,⟨(R Z1499 u95 95),(R (R Z5333 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2386,(R Z6936 u98 98),Z2386,Z2386⟩,⟨Z3201,Z7441,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R (R Z7595 u98 98) u118 118),(R u1 Z45 1)⟩,⟨Z960,Z4708,Z960,Z960⟩,⟨(R u38 Z1934 38),Z5849,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2647,(R Z7084 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R Z349 u72 72),Z3735,(R Z7741 u98 98),(R Z349 u72 72)⟩,⟨Z1088,(R Z4877 u72 72),Z1088,Z1088⟩,⟨Z2105,(R (R Z6363 u88 88) u98 98),Z2105,Z2105⟩,⟨Z2878,Z7193,Z2878,Z2878⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1364,Z5084,Z1364,Z1364⟩,⟨Z2295,Z6631,Z2295,Z2295⟩,⟨(R u127 Z3063 127),(R Z7307 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4298,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1542 96),Z5416,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6970,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7486 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z151 4) 36),Z3551,(R Z7632 u118 118),(R u36 (R u4 Z151 4) 36)⟩,⟨Z981,(R Z4746 u72 72),Z981,Z981⟩,⟨Z2001,Z6060,Z2001,Z2001⟩,⟨Z2695,(R Z7116 u118 118),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z441 65),Z3771,(R Z7765 u98 98),(R u65 Z441 65)⟩,⟨(R Z1127 u118 118),(R Z4898 u72 72),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2136,Z6460,Z2136,Z2136⟩,⟨(R u49 Z2921 49),(R (R Z7213 u88 88) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z633 15),Z4060,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1404,Z5186,Z1404,Z1404⟩,⟨Z2342,(R Z6711 u118 118),Z2342,Z2342⟩,⟨Z3112,Z7350,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4369 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5514 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6993 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R Z7518 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3602,Z7674,(R u65 Z233 65)⟩,⟨(R Z1020 u68 68),(R Z4769 u72 72),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2029,Z6136,Z2029,Z2029⟩,⟨(R u38 Z2756 38),Z7137,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z486,Z3848,Z7793,Z486⟩,⟨(R (R Z1179 u88 88) u95 95),Z4937,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2174 108),(R Z6544 u98 98),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2987 u26 26),(R Z7248 u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z688,(R (R Z4135 u26 26) u90 90),Z688,Z688⟩,⟨Z1452,(R (R Z5233 u26 26) u90 90),Z1452,Z1452⟩,⟨Z2360,(R Z6907 u98 98),Z2360,Z2360⟩,⟨(R u127 Z3163 127),(R Z7400 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4424,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1814 u100 100),(R (R Z5563 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2539 113),(R Z7014 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3392,(R (R Z7537 u88 88) u118 118),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R Z7543 u88 88),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4468,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 (R u4 Z1822 4) 36),(R (R Z5573 u26 26) u90 90),(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨(R u49 Z2544 49),(R Z7020 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z249,Z3644,(R Z7687 u118 118),Z249⟩,⟨Z1043,(R Z4781 u72 72),Z1043,Z1043⟩,⟨(R u38 Z2034 38),Z6156,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u38 Z2769 38),Z7146,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z503,Z3860,Z7799,Z503⟩,⟨Z1186,Z4951,Z1186,Z1186⟩,⟨Z2189,(R Z6559 u98 98),Z2189,Z2189⟩,⟨Z2992,(R Z7254 u98 98),Z2992,Z2992⟩⟩,⟨⟨Z693,Z4164,Z693,Z693⟩,⟨Z1473,Z5289,Z1473,Z1473⟩,⟨(R u38 Z2365 38),Z6914,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3177,(R Z7408 u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z7565 u88 88),(R u65 Z34 65)⟩,⟨Z917,Z4657,Z917,Z917⟩,⟨(R Z1920 u102 102),Z5828,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2610 49),Z7047,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z300,Z3697,(R Z7721 u118 118),Z300⟩,⟨Z1077,(R (R (R Z4813 u26 26) u72 72) u90 90),Z1077,Z1077⟩,⟨Z2050,Z6251,Z2050,Z2050⟩,⟨(R u127 Z2849 127),Z7176,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z545 79),Z3882,(R Z7828 u118 118),(R u79 Z545 79)⟩,⟨(R Z1260 u26 26),Z5041,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2278 108),Z6599,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3025 63),Z7279,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z715,Z4252,Z715,Z715⟩,⟨Z1520,(R (R Z5339 u26 26) u90 90),Z1520,Z1520⟩,⟨(R Z2396 u102 102),(R (R Z6949 u88 88) u98 98),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3222,(R Z7449 u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3521,(R Z7603 u118 118),(R u4 (R u1 Z89 1) 4)⟩,⟨Z967,Z4718,Z967,Z967⟩,⟨(R u38 Z1939 38),Z5859,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u36 Z2666 36),(R Z7091 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z377,Z3749,(R Z7747 u98 98),Z377⟩,⟨Z1093,(R Z4885 u72 72),Z1093,Z1093⟩,⟨Z2112,(R Z6388 u88 88),Z2112,Z2112⟩,⟨Z2884,Z7201,Z2884,Z2884⟩⟩,⟨⟨(R u108 Z604 108),(R Z4018 u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1376,(R (R Z5103 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2319,Z6659,Z2319,Z2319⟩,⟨Z3093,(R Z7314 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4315 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5424 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2476 u44 44),Z6975,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3245 63),(R Z7500 u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z3561,(R Z7648 u98 98),(R u36 (R u4 Z161 4) 36)⟩,⟨(R u4 Z987 4),(R Z4751 u72 72),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2009,Z6071,Z2009,Z2009⟩,⟨Z2700,Z7121,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z452 65),Z3813,Z7770,(R u65 Z452 65)⟩,⟨Z1135,Z4916,Z1135,Z1135⟩,⟨Z2145,Z6503,Z2145,Z2145⟩,⟨(R u113 Z2946 113),(R Z7228 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4076,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1425 96),Z5207,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2348,Z6893,Z2348,Z2348⟩,⟨(R u63 Z3126 63),(R Z7361 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4376 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1729 38),(R (R Z5520 u26 26) u90 90),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2527 113),(R (R Z6999 u98 98) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R (R Z7523 u88 88) u98 98),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R Z7548 u88 88),(R u65 Z21 65)⟩,⟨(R Z886 u26 26),Z4500,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u36 (R u4 Z1834 4) 36),(R (R Z5580 u26 26) u90 90),(R u36 (R u4 Z1834 4) 36),(R u36 (R u4 Z1834 4) 36)⟩,⟨(R u49 Z2548 49),Z7026,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z261,Z3654,(R Z7691 u98 98),Z261⟩,⟨Z1051,(R Z4786 u72 72),Z1051,Z1051⟩,⟨Z2038,(R Z6195 u98 98),Z2038,Z2038⟩,⟨Z2806,Z7154,Z2806,Z2806⟩⟩,⟨⟨(R Z509 u90 90),Z3864,Z7804,(R Z509 u90 90)⟩,⟨Z1194,(R (R Z4966 u26 26) u90 90),Z1194,Z1194⟩,⟨(R u108 Z2218 108),(R (R Z6564 u98 98) u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3005,Z7258,Z3005,Z3005⟩⟩,⟨⟨Z697,Z4180,Z697,Z697⟩,⟨Z1481,(R (R Z5313 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2371,(R Z6918 u88 88),Z2371,Z2371⟩,⟨Z3194,Z7422,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3493,Z7587,(R u4 (R u1 Z38 1) 4)⟩,⟨Z938,Z4672,Z938,Z938⟩,⟨(R u38 Z1927 38),Z5834,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2624 113),Z7052,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3704,(R Z7733 u98 98),(R u15 Z320 15)⟩,⟨Z1081,(R (R (R Z4820 u26 26) u72 72) u90 90),Z1081,Z1081⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z6284,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2859,Z7184,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z556 79),(R Z3976 u72 72),(R Z7838 u118 118),(R u79 Z556 79)⟩,⟨(R Z1283 u90 90),Z5050,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2287 108),Z6615,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3049 127),Z7289,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z719,(R (R Z4259 u26 26) u90 90),Z719,Z719⟩,⟨(R u96 Z1529 96),Z5392,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R Z2400 u102 102),(R Z6953 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R (R Z3227 u118 118) u128 128),Z7457,(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R Z7616 u118 118),(R u65 Z126 65)⟩,⟨Z972,(R Z4733 u72 72),Z972,Z972⟩,⟨(R u38 Z1943 38),Z5866,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2680,(R Z7097 u98 98),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z414 1),Z3760,(R (R Z7752 u98 98) u118 118),(R u1 Z414 1)⟩,⟨Z1107,(R Z4890 u72 72),Z1107,Z1107⟩,⟨Z2122,(R Z6412 u98 98),Z2122,Z2122⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R Z7205 u88 88) u98 98),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z618,(R Z4034 u72 72),Z618,Z618⟩,⟨(R Z1389 u95 95),(R (R Z5110 u26 26) u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2329,Z6691,Z2329,Z2329⟩,⟨(R Z3097 u44 44),(R Z7319 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z744 79),Z4340,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5430 u26 26) u90 90),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u108 Z2491 108),Z6981,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3255 127),(R Z7504 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3579,(R Z7658 u118 118),(R u1 Z212 1)⟩,⟨Z998,(R Z4762 u72 72),Z998,Z998⟩,⟨Z2016,Z6092,Z2016,Z2016⟩,⟨(R u49 Z2719 49),(R Z7129 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z470,Z3828,Z7779,Z470⟩,⟨Z1155,Z4922,Z1155,Z1155⟩,⟨Z2155,(R Z6528 u118 118),Z2155,Z2155⟩,⟨(R u113 Z2955 113),(R Z7236 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z658 79),Z4104,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1429,(R (R Z5223 u26 26) u90 90),Z1429,Z1429⟩,⟨Z2352,(R Z6899 u118 118),Z2352,Z2352⟩,⟨(R u63 Z3139 63),Z7384,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4404 u26 26) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u36 Z1771 36),(R (R Z5527 u26 26) u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2531 113),Z7005,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R (R Z7528 u88 88) u98 98),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R Z7553 u88 88),(R u65 Z25 65)⟩,⟨Z902,Z4628,Z902,Z902⟩,⟨(R u38 Z1873 38),Z5590,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2569 113),(R Z7034 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z281,Z3671,(R Z7696 u98 98),Z281⟩,⟨Z1059,(R Z4794 u72 72),Z1059,Z1059⟩,⟨(R u38 (R u36 Z2042 36) 38),Z6203,(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨(R u63 Z2823 63),Z7159,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z513 15),Z3874,(R Z7813 u118 118),(R u15 Z513 15)⟩,⟨(R Z1203 u32 32),(R (R Z4973 u26 26) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2225 108),Z6572,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3014 u90 90),(R Z7263 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z706,(R (R Z4197 u26 26) u90 90),Z706,Z706⟩,⟨(R Z1495 u95 95),(R (R Z5327 u26 26) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2380,(R Z6932 u88 88),Z2380,Z2380⟩,⟨Z3198,(R Z7434 u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R Z7591 u98 98),(R u1 Z42 1)⟩,⟨Z949,Z4693,Z949,Z949⟩,⟨(R u38 Z1931 38),Z5844,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2635 113),(R Z7072 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3718,(R Z7738 u98 98),(R u79 Z343 79)⟩,⟨Z1085,(R (R (R Z4824 u26 26) u72 72) u90 90),Z1085,Z1085⟩,⟨Z2083,Z6339,Z2083,Z2083⟩,⟨Z2872,(R Z7188 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u4 Z567 4),(R Z3988 u72 72),Z7850,(R u4 Z567 4)⟩,⟨Z1341,Z5057,Z1341,Z1341⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6623 u118 118),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3057 127),(R Z7293 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z723,Z4288,Z723,Z723⟩,⟨Z1536,Z5412,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6958 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7472 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,(R Z7628 u118 118),(R u65 Z130 65)⟩,⟨Z977,(R Z4738 u72 72),Z977,Z977⟩,⟨(R u38 Z1950 38),Z6040,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2688,Z7110,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z434 65),Z3764,(R Z7758 u98 98),(R u65 Z434 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4895 u72 72),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2133,(R Z6444 u118 118),Z2133,Z2133⟩,⟨Z2912,(R Z7209 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z622 15),Z4052,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1394,Z5167,Z1394,Z1394⟩,⟨Z2339,Z6699,Z2339,Z2339⟩,⟨(R u108 Z3105 108),(R Z7333 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z750 79),Z4360,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5503,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2504 u128 128),Z6989,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R Z7510 u88 88) u118 118),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3591,Z7669,(R u65 Z226 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4766 u72 72),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2025,(R Z6131 u98 98),Z2025,Z2025⟩,⟨(R u113 Z2744 113),(R Z7134 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3832,Z7786,(R Z483 u26 26)⟩,⟨Z1174,Z4933,Z1174,Z1174⟩,⟨(R u108 Z2165 108),(R Z6540 u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2965,Z7241,Z2965,Z2965⟩⟩,⟨⟨Z671,Z4132,Z671,Z671⟩,⟨(R u96 Z1439 96),(R (R Z5230 u26 26) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u38 Z2357 38),(R Z6903 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3153 127),(R Z7395 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4412 u26 26) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1809,(R (R Z5559 u26 26) u90 90),Z1809,Z1809⟩,⟨(R u113 Z2535 113),Z7009,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,(R Z7533 u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3462,(R Z7561 u88 88),(R u65 Z29 65)⟩,⟨(R Z912 u90 90),Z4638,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1911,Z5817,Z1911,Z1911⟩,⟨Z2594,Z7038,Z2594,Z2594⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3683,Z7708,(R (R Z296 u72 72) u102 102)⟩,⟨Z1072,(R Z4798 u72 72),Z1072,Z1072⟩,⟨(R u38 Z2046 38),(R Z6227 u118 118),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2840 127),(R Z7170 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3878,Z7820,(R u15 Z531 15)⟩,⟨Z1235,(R (R Z4977 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u108 Z2271 108),Z6587,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3018,Z7274,Z3018,Z3018⟩⟩,⟨⟨Z711,Z4208,Z711,Z711⟩,⟨Z1500,(R (R Z5334 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2387,Z6939,Z2387,Z2387⟩,⟨Z3203,(R Z7442 u118 118),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R Z7596 u98 98),(R u65 Z66 65)⟩,⟨Z961,Z4709,Z961,Z961⟩,⟨(R u38 Z1935 38),Z5853,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2652,(R (R Z7085 u88 88) u98 98),Z2652,Z2652⟩⟩,⟨⟨(R u4 Z359 4),Z3738,(R Z7742 u98 98),(R u4 Z359 4)⟩,⟨Z1089,(R Z4879 u72 72),Z1089,Z1089⟩,⟨Z2107,(R (R Z6364 u88 88) u98 98),Z2107,Z2107⟩,⟨Z2879,Z7195,Z2879,Z2879⟩⟩,⟨⟨Z594,(R (R (R Z3995 u26 26) u72 72) u90 90),Z594,Z594⟩,⟨Z1366,Z5085,Z1366,Z1366⟩,⟨Z2300,Z6639,Z2300,Z2300⟩,⟨Z3068,(R Z7308 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z730 15),Z4300,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1546,Z5417,Z1546,Z1546⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6971,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),(R (R Z7491 u88 88) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3553,(R Z7643 u98 98),(R u4 Z152 4)⟩,⟨(R u4 Z982 4),(R Z4747 u72 72),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2002,(R Z6063 u98 98),Z2002,Z2002⟩,⟨(R Z2696 u100 100),Z7117,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z446 65),Z3773,(R (R Z7766 u98 98) u118 118),(R u65 Z446 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z4900 u72 72),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2141,Z6483,Z2141,Z2141⟩,⟨(R u49 Z2930 49),(R Z7214 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z634 15),Z4064,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1414,Z5191,Z1414,Z1414⟩,⟨Z2343,Z6884,Z2343,Z2343⟩,⟨(R u108 Z3113 108),(R Z7355 u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4370 u26 26) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5515 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6994 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),(R Z7519 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3604,Z7682,(R u65 Z237 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R (R Z4770 u26 26) u72 72) u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2030,Z6139,Z2030,Z2030⟩,⟨(R u38 Z2761 38),Z7141,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z492,Z3849,(R Z7794 u118 118),Z492⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4938 u26 26) u90 90),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2175 108),(R Z6547 u98 98),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2988 u26 26),(R Z7249 u98 98),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z689,(R (R Z4136 u26 26) u90 90),Z689,Z689⟩,⟨Z1466,(R (R Z5234 u26 26) u90 90),Z1466,Z1466⟩,⟨Z2361,Z6908,Z2361,Z2361⟩,⟨(R u127 Z3164 127),(R (R Z7401 u88 88) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4440,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1815 u100 100),(R (R Z5565 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2540 113),Z7015,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,(R Z7538 u88 88),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35301 ok35301)
