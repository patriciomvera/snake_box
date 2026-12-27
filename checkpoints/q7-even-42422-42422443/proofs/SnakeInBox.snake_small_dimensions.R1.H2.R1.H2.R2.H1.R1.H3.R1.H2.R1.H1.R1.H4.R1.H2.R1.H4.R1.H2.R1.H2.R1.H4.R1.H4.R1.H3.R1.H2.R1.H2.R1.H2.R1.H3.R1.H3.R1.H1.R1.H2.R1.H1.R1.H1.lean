import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s37391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 127557845188644) (lf 57349)) (node (lf 303139) (lf 1080959579020197934) (lf 303139) (lf 303139)) (node (lf 16040714439) (lf 100063611633688) (lf 16040714439) (lf 16040714439)) (node (lf 7584210991) (lf 8855392018564662329398) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 3285391) (lf 101167015591986) (lf 2885787659)) (node (lf 26941189316623) (lf 1008919579315667022) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061472918) (lf 8855256896282189807644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549875) (lf 9298239996915272777818) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161191059) (lf 113262784528400) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 1080949679992307728) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 105564391538752) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 747672307484622856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111123) (lf 11544100931) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 1008922871206674448) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 1080980470345105492) (lf 15638257831) (lf 15638257831)) (node (lf 3227925) (lf 7305739392490930634764) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3244363) (lf 118758664699946) (lf 1335431)) (node (lf 10847144907794593103878) (lf 981891933365026870) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102158438020456222074355730) (lf 113257751363608) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129856946225) (lf 8855392020763685584954) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15944059559947) (lf 3473785) (lf 8707854095871248138296) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 981902377450422358) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357895706) (lf 9298113862040845713436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880247) (lf 9932890132) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 11543273496) (lf 10537312403) (lf 10537312403)) (node (lf 12416639145) (lf 95669054717968) (lf 12416639145) (lf 12416639145)) (node (lf 17248821469) (lf 1135026964140097626) (lf 17248821469) (lf 17248821469)) (node (lf 2105591) (lf 9127198728) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 138549740724348) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 94568469200920) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 1135039059036438640) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359007) (lf 828743699055018004) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 8707755008982864412714) (lf 10000343173)) (node (lf 128105521160359) (lf 1008908582051905594) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327135158293) (lf 1135039055815114776) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248952553) (lf 9298113881832055013440) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973575) (lf 3473791) (lf 127557442535506) (lf 1140973575)) (node (lf 12550856883) (lf 1080987066810892384) (lf 12550856883) (lf 12550856883)) (node (lf 53332555816989) (lf 113261241761870) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 13289119814) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 123158389325848) (lf 5838921751) (lf 5838921751)) (node (lf 16845856939) (lf 954858784151683088) (lf 16845856939) (lf 16845856939)) (node (lf 1876163) (lf 95669055324206) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 7453376393276635529224) (lf 8658034785) (lf 8658034785))) (node (node (lf 221199) (lf 116559775957027) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 116559507521560) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 8265006131814288850990) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 127553281785876) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 1769520) (lf 13355901063)) (node (lf 129204361732267) (lf 1008913531800387648) (lf 129204361732267) (lf 129204361732267)) (node (lf 1761367) (lf 864785696924631068) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 8265105228598277226574) (lf 16846315699) (lf 16846315699))) (node (node (lf 26940249612301) (lf 89620666875920) (lf 9003002008747719229510) (lf 26940249612301)) (node (lf 134152768077972) (lf 105557411430416) (lf 134152768077972) (lf 134152768077972)) (node (lf 139103053766869) (lf 1135002774884286510) (lf 139103053766869) (lf 139103053766869)) (node (lf 9298289549712696230074) (lf 16375513183) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345598984) (lf 927831143905607708) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2072769) (lf 1008908577555300368) (lf 2072769) (lf 2072769)) (node (lf 7852630117) (lf 927847087897952320) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 666609713080860684) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 13087637624) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 138550008840216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 8855446057362144362542) (lf 16980484331) (lf 16980484331)) (node (lf 3309875) (lf 11945787428) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 90119) (lf 3547567) (lf 93469628776486) (lf 90119)) (node (lf 1368227) (lf 107214061633582) (lf 1368227) (lf 1368227)) (node (lf 1974479) (lf 1080966172666970136) (lf 1974479) (lf 1974479)) (node (lf 7449731119) (lf 1008906380142968886) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3482023) (lf 127555295051826) (lf 2885902347)) (node (lf 61026049810447) (lf 1135020366734786638) (lf 61026049810447) (lf 61026049810447)) (node (lf 123159866687700) (lf 7896071240443822080028) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980549845) (lf 1135030259722158176) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161240211) (lf 119859854393360) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 95668786282512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 1008919577503727694) (lf 1827035) (lf 1827035)) (node (lf 17249050845) (lf 118756382900232) (lf 17249050845) (lf 17249050845))) (node (node (lf 8043618171440365453450) (lf 95668786454574) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 1008923970718318608) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 1008923975818674262) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 111060070252556) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597579) (lf 3359055) (lf 7305739408983605051434) (lf 1597579)) (node (lf 127005338443943) (lf 1080971125167358006) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605361361107) (lf 1080980466318344216) (lf 133605361361107) (lf 133605361361107)) (node (lf 70926084153393) (lf 1080966173204283450) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1206980094170578948) (lf 3219847) (lf 120959567364166) (lf 1206980094170578948)) (node (lf 62125695688721) (lf 1080981569252753494) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003407855819) (lf 981870488727535644) (lf 138003407855819) (lf 138003407855819)) (node (lf 1112522164304265398) (lf 12819152934) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117108525670533) (lf 107214597963800) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 113261241024528) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005191840) (lf 131952670605424) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056431) (lf 1098953083654111240) (lf 2056431) (lf 2056431))) (node (node (lf 14832345243) (lf 107214062059566) (lf 14832345243) (lf 14832345243)) (node (lf 5302181895) (lf 954848888546885656) (lf 5302181895) (lf 5302181895)) (node (lf 1925227) (lf 8264961095818015064110) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 91269397528596) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 11945787440) (lf 1006706695)) (node (lf 127555698237606) (lf 1080971125435793466) (lf 127555698237606) (lf 127555698237606)) (node (lf 134704738771155) (lf 819747501627588636) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852679219) (lf 8265123235300205346880) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723147) (lf 107212852977692) (lf 15571026024) (lf 5301723147)) (node (lf 16308986035) (lf 1135030262339436640) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057749) (lf 131952939434096) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 14094426194) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 92369916755996) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 1080959575597105168) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 954863188104085558) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 8707754990291166740488) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 117660831809622) (lf 1319067) (lf 1319067)) (node (lf 22012559368) (lf 138549740404760) (lf 22012559368) (lf 22012559368)) (node (lf 15772246187) (lf 7822347324439237607470) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 1044953870738718740) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271623) (lf 3490145) (lf 16375513136) (lf 13745036271623)) (node (lf 8633913991695816810658) (lf 105564055994432) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 119311441748167) (lf 981879287236476956) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867123) (lf 963886876543598676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035244966473436872712) (lf 11544059920) (lf 1098997069891141706) (lf 10035244966473436872712)) (node (lf 65424767508531) (lf 119852807421968) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101305045) (lf 1008906383364194358) (lf 15101305045) (lf 15101305045)) (node (lf 68727732019293) (lf 1099005860212703295) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1946378251) (lf 963859940924637212) (lf 1946378251) (lf 1946378251)) (node (lf 2072749) (lf 954868679756480528) (lf 2072749) (lf 2072749)) (node (lf 16443580645) (lf 1008911881190768704) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 1044912086343516172) (lf 3293449) (lf 3293449))) (node (node (lf 6509830173) (lf 837765199141748782) (lf 6509830173) (lf 6509830173)) (node (lf 14832722061) (lf 927837185984806936) (lf 14832722061) (lf 14832722061)) (node (lf 16175177957) (lf 9298239972726016966702) (lf 16175177957) (lf 16175177957)) (node (lf 3506487) (lf 1044936275599491108) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 14496874534) (lf 77978150488493595035746308)) (node (lf 160535408844834) (lf 864791188308672547) (lf 160535408844834) (lf 160535408844834)) (node (lf 1728595) (lf 963875879145439256) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 7600923351756606799930) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 3228021) (lf 111063023042616) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 981901280086278228) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1794139) (lf 864776898415689756) (lf 1794139) (lf 1794139)) (node (lf 8121147507) (lf 74771018842120) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496403) (lf 131954482479120) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515577) (lf 113260972589072) (lf 1515577) (lf 1515577)) (node (lf 1585337444088922204) (lf 1080980470076670036) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056887) (lf 1098953083654012936) (lf 1056887) (lf 1056887))) (node (node (lf 51129505521685) (lf 105564391104576) (lf 51129505521685) (lf 51129505521685)) (node (lf 17248559265) (lf 1135026961187029008) (lf 17248559265) (lf 17248559265)) (node (lf 66528037642343) (lf 1008926174841929818) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490073) (lf 127552744914956) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3490127) (lf 108863060230186) (lf 1089541)) (node (lf 127005875364007) (lf 878307492936286266) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056162730178) (lf 117655797940248) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13577380161132323242032) (lf 8855365002464456196160) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 11610988683) (lf 3441021) (lf 115462277578826) (lf 11610988683)) (node (lf 1369155862660497424) (lf 1135024766928781398) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9224371956933029675210) (lf 9298167905236374257692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926621122617) (lf 11409285162) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1237015) (lf 105557613084696) (lf 1237015) (lf 1237015)) (node (lf 11584834533905444192282) (lf 123156845821968) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 876647) (lf 837765199745728558) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 8707691939896383438856) (lf 1958079) (lf 1958079))) (node (node (lf 10805813389) (lf 107214598930486) (lf 10805813389) (lf 10805813389)) (node (lf 56630687883271) (lf 85769960259608) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960523) (lf 7084387489496965791790) (lf 7449960523) (lf 7449960523)) (node (lf 3227941) (lf 1044916484390125588) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 118759604289584) (lf 4765048839)) (node (lf 127555698237576) (lf 927847087293972544) (lf 127555698237576) (lf 127555698237576)) (node (lf 134705007239381) (lf 981877088213221404) (lf 134705007239381) (lf 134705007239381)) (node (lf 7718199347) (lf 1008911877701107776) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 107215269134371) (lf 129757136912476) (lf 13892706443)) (node (lf 16443187379) (lf 1135039060579942512) (lf 16443187379) (lf 16443187379)) (node (lf 12839492374438441861204) (lf 837765199477293102) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599019) (lf 14765514844) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759301653) (lf 783715955829489692) (lf 31337759301653) (lf 31337759301653)) (node (lf 1532077) (lf 954863182198259728) (lf 1532077) (lf 1532077)) (node (lf 1925283) (lf 100067101835318) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 8560235080896750436360) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 123158389948512) (lf 1269911) (lf 1269911)) (node (lf 12175256455500754599946) (lf 105564659515416) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930661) (lf 8265096203806836424750) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522863) (lf 93461709930532) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1677860873) (lf 3309923) (lf 1098989367538040880) (lf 1677860873)) (node (lf 11611234445) (lf 1135014321366990912) (lf 11611234445) (lf 11611234445)) (node (lf 119311441649815) (lf 1135001674567352348) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867093) (lf 1008922872817385556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 107214061027344) (lf 9003074068540780544074) (lf 3422724115)) (node (lf 30239992635415) (lf 138546786795536) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 1080966176425508922) (lf 15101304989) (lf 15101304989)) (node (lf 14020102025499227619436) (lf 630578717843881992) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959644171) (lf 1008895937198424092) (lf 3959644171) (lf 3959644171)) (node (lf 1564735) (lf 1080969471201902608) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 954876382243618894) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 93467883945996) (lf 3293453) (lf 3293453))) (node (node (lf 4362346513) (lf 927837191689322542) (lf 4362346513) (lf 4362346513)) (node (lf 129757137682572) (lf 95665565057048) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980484325) (lf 7600923349557583544374) (lf 16980484325) (lf 16980484325)) (node (lf 3359035) (lf 13556596772) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1098997067475222566) (lf 1335429)) (node (lf 56628540203047) (lf 927848737836482614) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033618214931) (lf 1135012667535654936) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040911023) (lf 8855301948771138011194) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3252619) (lf 127555697705016) (lf 13624369291)) (node (lf 131403384938639) (lf 1080980466318344259) (lf 131403384938639) (lf 131403384938639)) (node (lf 67626072694859) (lf 927827293198991388) (lf 67626072694859) (lf 67626072694859)) (node (lf 7986798679) (lf 12818939916) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981046451145187346) (lf 107212852920344) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524816023577) (lf 123156577386512) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922144) (lf 1080981569588297814) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007727) (lf 8560054936911655288840) (lf 1007727) (lf 1007727))) (node (node (lf 10478164982626875818004) (lf 131952670539811) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 614467) (lf 131949449314320) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 1080987067414872160) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440925) (lf 8707754992490189996044) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 120957688315946) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 954870335869190202) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929206034056095482002) (lf 1080987063388209176) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194349) (lf 8043735284817523802176) (lf 16175194349) (lf 16175194349))) (node (node (lf 11611119757) (lf 3359103) (lf 129755928952906) (lf 11611119757)) (node (lf 63225878470707) (lf 1080983770423492698) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956382669815962) (lf 95669055717422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259515448) (lf 12819251250) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838675991) (lf 117658683621400) (lf 5838675991) (lf 5838675991)) (node (lf 12550824107) (lf 819750793317302288) (lf 12550824107) (lf 12550824107)) (node (lf 106994141370981130044981282) (lf 963865989312331822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 120955406614536) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 105564660326464) (lf 270363) (lf 270363)) (node (lf 1035945575865442498) (lf 100066832859160) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040960235) (lf 7600923345159537033262) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 111060607123476) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3277149) (lf 1098979471933243440) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 963877535526600768) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990910679573217428) (lf 1134999475544096796) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16443662515) (lf 1135012667536113728) (lf 16443662515) (lf 16443662515))) (node (node (lf 927837190347636870) (lf 138551552344099) (lf 134156257230956) (lf 927837190347636870)) (node (lf 1515669) (lf 11542921232) (lf 1515669) (lf 1515669)) (node (lf 15101305051) (lf 963865989043896366) (lf 15101305051) (lf 15101305051)) (node (lf 16846315707) (lf 15838576703) (lf 16846315707) (lf 16846315707))) (node (node (lf 84626873552489231146975240) (lf 837759151358033948) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980074669) (lf 1135007169977434128) (lf 16980074669) (lf 16980074669)) (node (lf 1876069) (lf 1008908582655885370) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 8560280116893024223240) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 131954482970736) (lf 1237135) (lf 1237135)) (node (lf 15772278987) (lf 119858310889496) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517284) (lf 8265105211006091182126) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326257) (lf 393252) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11275411588) (lf 3195245) (lf 129756868476976) (lf 11275411588)) (node (lf 1433647) (lf 963883583041880142) (lf 1433647) (lf 1433647)) (node (lf 135804116164759) (lf 8855220867485170778140) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724918087124272316500) (lf 1080981566367072342) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5570453523) (lf 107214866432016) (lf 1099005866923688040) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 864776894657298448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053717661) (lf 963875884648546368) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067245789) (lf 8707493781512778776584) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361547) (lf 1134996726765027356) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 1080977167783411728) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 113261241368654) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 118756651433996) (lf 3457297) (lf 3457297))) (node (node (lf 15100813469) (lf 981880387217866798) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339945998) (lf 927841584031383576) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368016167084) (lf 8855301946572114755638) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522875) (lf 15570108452) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 129756868476964) (lf 90117)) (node (lf 319523) (lf 1080959575597277230) (lf 319523) (lf 319523)) (node (lf 13893165199) (lf 1135007169977434136) (lf 13893165199) (lf 13893165199)) (node (lf 7449960495) (lf 954863184614424630) (lf 7449960495) (lf 7449960495))) (node (node (lf 5033271307) (lf 3375473) (lf 115460666966066) (lf 5033271307)) (node (lf 61026184060967) (lf 1080977171206242382) (lf 61026184060967) (lf 61026184060967)) (node (lf 9076798001593970114710) (lf 819740902141902876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662549) (lf 1135026961187274842) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013723795) (lf 116561319460880) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 85769960259600) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 1135012670488936512) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 74770012209160) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627467) (lf 13087637672) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 1080980466318344208) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 116559776251988) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 8560117989505461846028) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3260747) (lf 1044928579018031146) (lf 1597575)) (node (lf 10847144912192639614982) (lf 1008906383028650038) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410953392339) (lf 1135020364117164056) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856913457) (lf 9298113878533520130106) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944059559941) (lf 3506553) (lf 111063962566726) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 981902379597906006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139091) (lf 8855401011470265925660) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781975) (lf 1564708) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 13087637528) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719529) (lf 100067101294608) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101304993) (lf 1080987067146436704) (lf 15101304993) (lf 15101304993)) (node (lf 2105583) (lf 891787497708060680) (lf 2105583) (lf 2105583))) (node (node (lf 10537361557) (lf 95669054717987) (lf 10537361557) (lf 10537361557)) (node (lf 1630279) (lf 783712100156669976) (lf 1630279) (lf 1630279)) (node (lf 128108541542568) (lf 138550008840312) (lf 128108541542568) (lf 128108541542568)) (node (lf 3408159) (lf 9932406804) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 8560199070791429079082) (lf 10000375941)) (node (lf 128104447402121) (lf 1008913531397734458) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327672045589) (lf 138546787581976) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837160) (lf 8265105220901695832128) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3154255887) (lf 3506559) (lf 129756465823826) (lf 3154255887)) (node (lf 12282388627) (lf 1080987068958376032) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605909) (lf 116559776645204) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615731) (lf 13288333382) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159251) (lf 131954482479128) (lf 12282159251) (lf 12282159251)) (node (lf 16845856923) (lf 963865983540641808) (lf 16845856923) (lf 16845856923)) (node (lf 1876131) (lf 1135002775152721966) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 7748524298456525225992) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 116559776604244) (lf 188431) (lf 188431)) (node (lf 7047012361) (lf 123156577386520) (lf 7047012361) (lf 7047012361)) (node (lf 16040943787) (lf 8855301942174068244526) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 129752305074196) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 14764703792) (lf 13356032135)) (node (lf 129205167038635) (lf 1080969474624847936) (lf 129205167038635) (lf 129205167038635)) (node (lf 65426780905495) (lf 927836091707932700) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 8265123242996786741326) (lf 16309182643) (lf 16309182643))) (node (node (lf 82208726765350394861289480) (lf 107212852920336) (lf 8707908146763358076998) (lf 82208726765350394861289480)) (node (lf 1499191) (lf 113254932348944) (lf 1499191) (lf 1499191)) (node (lf 121510733455517) (lf 837769597523804214) (lf 121510733455517) (lf 121510733455517)) (node (lf 2072701) (lf 16376389748) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345582600) (lf 927848736091652124) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953428125) (lf 1080966172666970128) (lf 12953428125) (lf 12953428125)) (node (lf 7315693605) (lf 954868685662224448) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 81373255860236) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 138550009159804) (lf 2214830105) (lf 2214830105)) (node (lf 1810635) (lf 819750793317302296) (lf 1810635) (lf 1810635)) (node (lf 139104127639725) (lf 1008901982096457774) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326259) (lf 12348489764) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 11140464678) (lf 155655)) (node (lf 1400995) (lf 1135002774548742190) (lf 1400995) (lf 1400995)) (node (lf 16175079631) (lf 102262634922008) (lf 16175079631) (lf 16175079631)) (node (lf 16175194347) (lf 1080963974181027894) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 3506545) (lf 129754318340146) (lf 5033517067)) (node (lf 61026049777679) (lf 1135020368882270286) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564376788) (lf 8043645193033766928412) (lf 14564376788) (lf 14564376788)) (node (lf 16443547861) (lf 1135039055815180400) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161436819) (lf 123156241842192) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 100066832859152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 1080977171541786702) (lf 1827031) (lf 1827031)) (node (lf 16980549869) (lf 990866690986508296) (lf 16980549869) (lf 16980549869))) (node (node (lf 1286173) (lf 100066833752118) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705503264) (lf 1080981565829988368) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15503777959) (lf 1080981569856733270) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 115458116829196) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3408207) (lf 7453313361573549899818) (lf 1335443)) (node (lf 100616656707719) (lf 107214598504502) (lf 100616656707719) (lf 100616656707719)) (node (lf 133604958691475) (lf 116556286296088) (lf 133604958691475) (lf 133604958691475)) (node (lf 13577380161132323242088) (lf 9298239979323086733370) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1206980094371930116) (lf 3375485) (lf 127556637229126) (lf 1206980094371930116)) (node (lf 62126769446929) (lf 1080981571400237142) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410684874907) (lf 9298140883638609985564) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440393833) (lf 11140849702) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14295474325) (lf 107214866432024) (lf 14295474325) (lf 14295474325)) (node (lf 32439015923739) (lf 116559775957008) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 1135039058768003184) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 97865662087176) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 100067101294627) (lf 88521223348365) (lf 88521223348365)) (node (lf 5839052807) (lf 981870486713761816) (lf 5839052807) (lf 5839052807)) (node (lf 8255283307) (lf 8855256906177794457646) (lf 8255283307) (lf 8255283307)) (node (lf 3522847) (lf 93468420816916) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 118759201587248) (lf 2617319431)) (node (lf 127554691580040) (lf 107214866939962) (lf 127554691580040) (lf 127554691580040)) (node (lf 119311307530389) (lf 864783497901375516) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986896979) (lf 8855419045659984740416) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723143) (lf 13087637539) (lf 15839461484) (lf 5301723143)) (node (lf 133602945163411) (lf 1135030264486920288) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555767837) (lf 11544100984) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255332443) (lf 14093639762) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429905047) (lf 107213659275292) (lf 14429905047) (lf 14429905047)) (node (lf 1581243) (lf 95665565057040) (lf 1581243) (lf 1581243)) (node (lf 1892515) (lf 963870387358842934) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 972888579313844232) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 119858311487578) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 95669054717976) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 8265069182209072152622) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 1062968269248233492) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1677795335) (lf 3514795) (lf 118760543928368) (lf 1677795335)) (node (lf 8633859947400709554314) (lf 105561169879104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804250415315) (lf 1008900885000749084) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306159701) (lf 8265123246295321624660) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1204243) (lf 11543273488) (lf 9003002010946742485066) (lf 1204243)) (node (lf 31339772698647) (lf 123151744958480) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103322218709) (lf 100066833399862) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889558125) (lf 5460866824533992112136) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 963877533110681628) (lf 3959660571) (lf 3959660571)) (node (lf 2072733) (lf 963875879145439248) (lf 2072733) (lf 2072733)) (node (lf 16443613413) (lf 1080969475228827712) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 91268860657676) (lf 3178765) (lf 3178765))) (node (node (lf 2214797329) (lf 864786796906020910) (lf 2214797329) (lf 2214797329)) (node (lf 1941725) (lf 954858784151683096) (lf 1941725) (lf 1941725)) (node (lf 16980517101) (lf 1135002771931463726) (lf 16980517101) (lf 16980517101)) (node (lf 3522871) (lf 1062950674377408548) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 120957419880486) (lf 1106053)) (node (lf 1315106069256880132) (lf 864791194952532022) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033618231379) (lf 1008911876090232856) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 7822284280641524072506) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 3277173) (lf 115461069619256) (lf 13624254603)) (node (lf 96218744414351) (lf 1008922877850550356) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 9298023790048298139676) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147495) (lf 74773166325768) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190509587) (lf 13087211536) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558553) (lf 116559507521552) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585320401457348640) (lf 116559507816532) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056879) (lf 972868788104249352) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 113260973285454) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 1080987063388209168) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121032805) (lf 1080983768879988826) (lf 8121032805) (lf 8121032805)) (node (lf 3522841) (lf 129751768203276) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3539279) (lf 111062083518506) (lf 872488965)) (node (lf 127005875298439) (lf 927843788759089210) (lf 127005875298439) (lf 127005875298439)) (node (lf 8043744303020015894674) (lf 1135024762163740696) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161132323209264) (lf 927847084408291392) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 95118293049477) (lf 3473789) (lf 14497169482) (lf 95118293049477)) (node (lf 1369155863667154960) (lf 1008926174237950042) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 8191345281055680184474) (lf 1080949680529866780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077753) (lf 516144) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910035) (lf 107215269134360) (lf 1677910035) (lf 1677910035)) (node (lf 11585104751532957909034) (lf 131952938975248) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942183) (lf 864786797510000686) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 111059801817096) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14832378013) (lf 102266125443130) (lf 14832378013) (lf 14832378013)) (node (lf 98531217821735768159698950) (lf 1134992876326060056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960491) (lf 7822257252446690033710) (lf 7449960491) (lf 7449960491)) (node (lf 3260709) (lf 97866467393556) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 990893079265738800) (lf 9597689991)) (node (lf 1400875) (lf 927848738507571264) (lf 1400875) (lf 1400875)) (node (lf 121510599237781) (lf 1008898685977493532) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896691) (lf 9298167925027583557696) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 105564055560256) (lf 134155183489116) (lf 11745222791)) (node (lf 1466517) (lf 138551552344184) (lf 1466517) (lf 1466517)) (node (lf 12839366271999406669852) (lf 864786797241565230) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599003) (lf 14764728412) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759301641) (lf 878297595318222876) (lf 31337759301641) (lf 31337759301641)) (node (lf 1532061) (lf 1008906378532012048) (lf 1532061) (lf 1532061)) (node (lf 1990851) (lf 1135007173199233078) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 990910674404868104) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 131952938975267) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 113261241024536) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 8855392014166615818286) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178801) (lf 828755793682972708) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9739988966106397196292) (lf 3342691) (lf 118761349333040) (lf 9739988966106397196292)) (node (lf 15906218155) (lf 954876381639639118) (lf 15906218155) (lf 15906218155)) (node (lf 135804250415255) (lf 7084333436405832597532) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306045013) (lf 9298167936022699835476) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5570207763) (lf 100066497314832) (lf 9003056058540317540434) (lf 5570207763)) (node (lf 65424633258023) (lf 92369445945360) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218653) (lf 102265856655418) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020102025499227619420) (lf 76974940848136) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107127819) (lf 1008913529384468508) (lf 6107127819) (lf 6107127819)) (node (lf 532543) (lf 105561169854480) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 981897980007891022) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 7305676342096147333132) (lf 3326221) (lf 3326221))) (node (node (lf 6509830161) (lf 927848737299611694) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 1135002771930857496) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 7822284278442500816950) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391803) (lf 14093533220) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3539273) (lf 8707908129171172032550) (lf 1597573)) (node (lf 56628540137479) (lf 954863187500105782) (lf 56628540137479) (lf 56628540137479)) (node (lf 102157552558725185994768402) (lf 954876376337989656) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040714415) (lf 864793391090106426) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3375481) (lf 129754720993336) (lf 13624500363)) (node (lf 855780147877691534) (lf 1080980471888609364) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033349713947) (lf 8043735265026314502172) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986798647) (lf 9396019212) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981044251920580612) (lf 13087604760) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1405158271937331224) (lf 131952670539792) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101305049) (lf 1135024765116842070) (lf 15101305049) (lf 15101305049)) (node (lf 974959) (lf 8707628889501600137224) (lf 974959) (lf 974959))) (node (node (lf 10478164982626875817996) (lf 131952670539843) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 680003) (lf 1135039055815114768) (lf 680003) (lf 680003)) (node (lf 132506789388457) (lf 123156846018656) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473693) (lf 8560199054298754662412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3293523) (lf 127554758180906) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 963872585778118714) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1744981) (lf 123153356161048) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 8265096213702441074752) (lf 16175194345) (lf 16175194345))) (node (node (lf 774704907278172292) (lf 3383707) (lf 134153975529546) (lf 774704907278172292)) (node (lf 11289920815357227327522) (lf 119859854639194) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1810525) (lf 100067102228534) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164280) (lf 11946156082) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3691175955) (lf 117660831105048) (lf 3691175955) (lf 3691175955)) (node (lf 12550824091) (lf 837765192095219728) (lf 12550824091) (lf 12550824091)) (node (lf 1892581) (lf 981880387821846574) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 127552476479496) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 107215270019136) (lf 270359) (lf 270359)) (node (lf 963883583311200390) (lf 102265856147480) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846266603) (lf 7822284274044454305838) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 115458653700116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3293533) (lf 13288128560) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 981890282822516800) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1098997070630109332) (lf 783720903631814684) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577880275) (lf 8855392031758801862734) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854093) (lf 2349006864) (lf 8117513257211776352326) (lf 26939175854093)) (node (lf 2007225) (lf 95660598820880) (lf 2007225) (lf 2007225)) (node (lf 139103322218715) (lf 1008901985317683246) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250203) (lf 15839256684) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330320810210796666888) (lf 878304192388087836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16980074653) (lf 864793387331960848) (lf 16980074653) (lf 16980074653)) (node (lf 7315726437) (lf 1080966176693944378) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 9003001974662858768392) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 11543707683) (lf 1564823) (lf 1564823)) (node (lf 15772377291) (lf 123156845821976) (lf 15772377291) (lf 15772377291)) (node (lf 1639378441600868452) (lf 8855401021365870575662) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162419) (lf 111055640854564) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1138699) (lf 3244397) (lf 134154915053616) (lf 1138699)) (node (lf 26941189349415) (lf 981897979403911246) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002144061571270) (lf 783712105122873372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781798484) (lf 8855446081551400173658) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10134659219) (lf 105564055535632) (lf 1099008065946943596) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 954848888546885648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 981890283158061120) (lf 16980353181) (lf 16980353181)) (node (lf 16980599029) (lf 666607514057605128) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 113257751363600) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 1135020367338766414) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 1044912086343614476) (lf 3490065) (lf 3490065))) (node (node (lf 15101075617) (lf 1008901984982138926) (lf 15101075617) (lf 15101075617)) (node (lf 12322920488879339913230) (lf 954863182198259736) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 864791192066850870) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 15838576676) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 134154915053604) (lf 155653)) (node (lf 352291) (lf 1080971124630487086) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 864793387331960856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 8855401025763917086774) (lf 7449927759) (lf 7449927759))) (node (node (lf 2885804043) (lf 3441009) (lf 14496972850) (lf 2885804043)) (node (lf 25841409253391) (lf 1080977173353726030) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709622509781) (lf 7600923335263932383260) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461525) (lf 1080987063925211232) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161207443) (lf 117658683621392) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 1134992876326060048) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 963883581229940814) (lf 778319) (lf 778319)) (node (lf 17249050869) (lf 801715503818375176) (lf 17249050869) (lf 17249050869))) (node (node (lf 14698111115) (lf 95668786282531) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238511067168) (lf 116556286296080) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040911015) (lf 1135023665873649748) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 8707691942095406694412) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3293515) (lf 1098971775351783466) (lf 1204363)) (node (lf 100617059377319) (lf 1008913531129298998) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605092925651) (lf 963886874261880856) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129722695729) (lf 981886981401952314) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1206973497100812292) (lf 3539321) (lf 115462009143366) (lf 1206973497100812292)) (node (lf 35737416622097) (lf 1008923975214694486) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510733439131) (lf 8265123215508996046876) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781943) (lf 778276) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 95668450738200) (lf 14295408787) (lf 14295408787)) (node (lf 12953526441) (lf 102266124582928) (lf 12953526441) (lf 12953526441)) (node (lf 17248821465) (lf 123156577583200) (lf 17248821465) (lf 17248821465)) (node (lf 2105535) (lf 990866690986606600) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230805) (lf 95669055676462) (lf 121506572230805) (lf 121506572230805)) (node (lf 5839118407) (lf 819740897712504856) (lf 5839118407) (lf 5839118407)) (node (lf 131957033582760) (lf 7084369475098456277038) (lf 131957033582760) (lf 131957033582760)) (node (lf 3440927) (lf 1044916484390027284) (lf 3440927) (lf 3440927)))) (node (node (node (lf 81373256810629) (lf 3424599) (lf 1098997067743658026) (lf 81373256810629)) (node (lf 128105521160329) (lf 1080966176089964602) (lf 128105521160329) (lf 128105521160329)) (node (lf 12544308438262509879316) (lf 94569275555868) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1990771) (lf 8855401031261475225664) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 3539327) (lf 134154512400466) (lf 5301739535)) (node (lf 16308953267) (lf 123156242038880) (lf 16308953267) (lf 16308953267)) (node (lf 51133398294557) (lf 117659288272982) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615723) (lf 13557555274) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642899) (lf 13087211544) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 981880382318559248) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 837769597792239670) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 972886380290555912) (lf 8657969249) (lf 8657969249))) (node (node (lf 778263) (lf 116559775957059) (lf 778263) (lf 778263)) (node (lf 22012280840) (lf 131952670539800) (lf 22012280840) (lf 22012280840)) (node (lf 16846250187) (lf 864786794020339758) (lf 16846250187) (lf 16846250187)) (node (lf 3195179) (lf 134150351650836) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 15570108464) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 1080971125838446656) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248672278) (lf 954857689472204828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9224480056519836713138) (lf 9298239990318203011150) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 11275624464) (lf 9003074066341757288518) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 116553869885456) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 864791195288076342) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084845) (lf 134154915053631) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 954852741669879836) (lf 1269787) (lf 1269787)) (node (lf 16980123821) (lf 1135009369000722448) (lf 16980123821) (lf 16980123821)) (node (lf 7852564517) (lf 963875884916981824) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 828739301008506892) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 138551552737404) (lf 2214830097) (lf 2214830097)) (node (lf 1941707) (lf 837765192095219736) (lf 1941707) (lf 1941707)) (node (lf 15906726061) (lf 9298167915131978907694) (lf 15906726061) (lf 15906726061)) (node (lf 3359031) (lf 945857082320945188) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 118758396264486) (lf 155659)) (node (lf 1466531) (lf 1135014320159031342) (lf 1466531) (lf 1466531)) (node (lf 1974497) (lf 927847081589604376) (lf 1974497) (lf 1974497)) (node (lf 16175194343) (lf 9298239977124063477814) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 3539313) (lf 8707809056576439468082) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 963886879429279828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15034163414) (lf 8265006121918684200988) (lf 15034163414) (lf 15034163414)) (node (lf 1135041812513980628) (lf 1564767) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7748434236364146507923) (lf 123158389325840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 102265856147472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 113260972933198) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 1044909887320260616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15944730714125) (lf 105564391079971) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268019740704) (lf 117655797940240) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870068535266164902) (lf 117659287879766) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424537) (lf 14496661516) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3440975) (lf 8560118005998136262698) (lf 1597587)) (node (lf 127005875314855) (lf 1135014320695902262) (lf 127005875314855) (lf 127005875314855)) (node (lf 133605361377491) (lf 1135023662652096536) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991999184944) (lf 7822347334334842257472) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 95118293049483) (lf 3391869) (lf 129755660517446) (lf 95118293049483)) (node (lf 1369129474381430800) (lf 117660831383638) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 138003407855771) (lf 8855446047466539712540) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528440393785) (lf 1098969576328650790) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14295408773) (lf 105557411520536) (lf 14295408773) (lf 14295408773)) (node (lf 67623924949035) (lf 117659287601168) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 138549740404856) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 101164197019656) (lf 2023615) (lf 2023615))) (node (node (lf 10805813397) (lf 100067102187574) (lf 10805813397) (lf 10805813397)) (node (lf 56630687948871) (lf 1008892084880637976) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 819750797746552878) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 9932505108) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 12348489776) (lf 4764803079)) (node (lf 1044936279962468488) (lf 1135009371618508858) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134705007206611) (lf 954855490448949276) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896947) (lf 9298140903429819285568) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 95668450910254) (lf 16376332404) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 131954482544752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 138550009200764) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 1769567) (lf 8255135803) (lf 8255135803))) (node (node (lf 963870385950048390) (lf 94568940011548) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953542829) (lf 1135002771930857488) (lf 12953542829) (lf 12953542829)) (node (lf 1990891) (lf 1008906383632629814) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 8560199052099731406856) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 119859855065178) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 100067101294616) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 927837188803641390) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 828753594659684388) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271621) (lf 3539297) (lf 990900775847247920) (lf 13745036271621)) (node (lf 8633913990596238000266) (lf 107215269593152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311441748119) (lf 1080958479038808092) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329415253) (lf 9298140914424935563348) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1543675923) (lf 13087637520) (lf 8707908148962381332554) (lf 1543675923)) (node (lf 65424767508519) (lf 131948911722512) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709890928797) (lf 864793394311331898) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329366109) (lf 630578717038575624) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 981874339434151964) (lf 6107144219) (lf 6107144219)) (node (lf 16979959965) (lf 981890277923356688) (lf 16979959965) (lf 16979959965)) (node (lf 134156258181349) (lf 105564659974208) (lf 134156258181349) (lf 134156258181349)) (node (lf 3244301) (lf 8560036924712169029644) (lf 3244301) (lf 3244301))) (node (node (lf 4362346521) (lf 864786790463569966) (lf 4362346521) (lf 4362346521)) (node (lf 1810573) (lf 1008901980485435416) (lf 1810573) (lf 1810573)) (node (lf 139104396091565) (lf 7084387493895012302902) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211577) (lf 1098979471933243428) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 129753513033766) (lf 1138821)) (node (lf 1315106069256880132) (lf 878307492667850806) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63228026200147) (lf 1080969471201902616) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040943791) (lf 8043645209526441345082) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3309941) (lf 14497022008) (lf 11476787339)) (node (lf 131403384971431) (lf 1080980466318344227) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626206978123) (lf 7822347314543632957468) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147479) (lf 12818907144) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944596496389) (lf 138549404860432) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524816023607) (lf 117659019165712) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450695200) (lf 1135023665605214292) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056831) (lf 8707610875103090622472) (lf 1056831) (lf 1056831))) (node (node (lf 10477894764999764770828) (lf 117659019796566) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1597507) (lf 123153356161040) (lf 1597507) (lf 1597507)) (node (lf 8121098345) (lf 119858311135322) (lf 8121098345) (lf 8121098345)) (node (lf 3375389) (lf 134149814779916) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3162451) (lf 115460130095146) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 927848738104918074) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8929188018558074372242) (lf 1008926169741606936) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380161132188991536) (lf 9298086860234290741312) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10537246853) (lf 3506557) (lf 120959835799626) (lf 10537246853)) (node (lf 1466419) (lf 1008926176385433690) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 9298239962830412316700) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259515496) (lf 1564720) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910023) (lf 113262784528408) (lf 1677910023) (lf 1677910023)) (node (lf 11585104751532957909018) (lf 11543707664) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942187) (lf 927837192293302318) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 115457848393736) (lf 2105473) (lf 2105473))) (node (node (lf 10537312397) (lf 107214867365946) (lf 10537312397) (lf 10537312397)) (node (lf 127008023109831) (lf 11544100888) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 8855274920576303972398) (lf 8255266891) (lf 8255266891)) (node (lf 3309861) (lf 101165002326036) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3178845) (lf 1044936275599491120) (lf 10134560903)) (node (lf 10994520702000933650442) (lf 954870336271843392) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 134704738771093) (lf 1080956280015552540) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332147) (lf 1080969471739166784) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 117658683621443) (lf 129757942218856) (lf 13892706439)) (node (lf 2007219) (lf 85763786211344) (lf 2007219) (lf 2007219)) (node (lf 12839492374438441861148) (lf 927837192024866862) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980598971) (lf 15570821224) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143619751945) (lf 819744752848519196) (lf 18143619751945) (lf 18143619751945)) (node (lf 2072763) (lf 1080963973643681808) (lf 2072763) (lf 2072763)) (node (lf 1990819) (lf 864793394579767354) (lf 1990819) (lf 1990819)) (node (lf 17248821441) (lf 1044953869933412360) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564827) (lf 131952939393136) (lf 1564827) (lf 1564827)) (node (lf 12175328519691862294538) (lf 116559775957016) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639371844329750628) (lf 954858786567913518) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3211569) (lf 11408850980) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9195012228) (lf 3211625) (lf 120960775323696) (lf 9195012228)) (node (lf 15906218125) (lf 954876383787122766) (lf 15906218125) (lf 15906218125)) (node (lf 135804116164807) (lf 7822203199355556839452) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250681444) (lf 1080980466855444564) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570224147) (lf 107214597963792) (lf 1044956074325377116) (lf 5570224147)) (node (lf 65424633159703) (lf 94568469200912) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353237) (lf 927847087629516864) (lf 16980353237) (lf 16980353237)) (node (lf 14020102025499227553884) (lf 972854494452875272) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6107389979) (lf 1080953531236483100) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 1135012667535654928) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 1008919577772163150) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 8560054939110678544396) (lf 3375377) (lf 3375377))) (node (node (lf 6510092321) (lf 954870335063883822) (lf 6510092321) (lf 6510092321)) (node (lf 61028197556295) (lf 837769590141796376) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906676909) (lf 7896071254737473241142) (lf 15906676909) (lf 15906676909)) (node (lf 3440955) (lf 1769508) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 11408900138) (lf 1138823)) (node (lf 10846928735012479320070) (lf 954870335600754742) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 102158438002440724053245970) (lf 963883575726948376) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8855513644349823500462) (lf 9298023806540972556346) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 134152767569976) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 116561319755860) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 67626072629275) (lf 8265096193911231774748) (lf 67626072629275) (lf 67626072629275)) (node (lf 7986667575) (lf 105013292859412) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046450943836164) (lf 11543011352) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405189058732695576) (lf 11275272208) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 141302345474265) (lf 1008926174573494362) (lf 141302345474265) (lf 141302345474265)) (node (lf 115457138689183988937637950) (lf 801715503818473480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164980977407000588) (lf 11275272227) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 138546787581968) (lf 1630403) (lf 1630403)) (node (lf 131957033582820) (lf 1135030262943416416) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490077) (lf 990910674673303564) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 129753781469226) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 981886984287633466) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045651) (lf 1135030259721961496) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175177961) (lf 8855392024062220468288) (lf 16175177961) (lf 16175177961))) (node (node (lf 1171471) (lf 3408255) (lf 14497235026) (lf 1171471)) (node (lf 11289920813158002606098) (lf 1135026963804553306) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555817045) (lf 102266125484090) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710259417144) (lf 12819300408) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691175943) (lf 119859854393368) (lf 3691175943) (lf 3691175943)) (node (lf 16845856947) (lf 864786790262095888) (lf 16845856947) (lf 16845856947)) (node (lf 1925349) (lf 1008901985586118702) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 129751499767816) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 113261241720910) (lf 270351) (lf 270351)) (node (lf 1035941177349128326) (lf 105564391079960) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726091) (lf 7896071250339426730030) (lf 15906726091) (lf 15906726091)) (node (lf 3227943) (lf 14496727060) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 13556596784) (lf 13355835527)) (node (lf 102816082665643) (lf 981891934036115520) (lf 102816082665643) (lf 102816082665643)) (node (lf 1098999269653364884) (lf 819749700650844188) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880243) (lf 954876378753957966) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854089) (lf 4496490512) (lf 8560235114981610897478) (lf 26939175854089)) (node (lf 16443187349) (lf 100059182202896) (lf 16443187349) (lf 16443187349)) (node (lf 123709890977949) (lf 1080959579355742254) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250171) (lf 15838576735) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598996) (lf 864780749122306076) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1581229) (lf 927843783054671888) (lf 1581229) (lf 1581229)) (node (lf 7852597349) (lf 102266125090874) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 8707908112678497615880) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 11544060024) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 131952938975256) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 963865985822670894) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195187) (lf 14495907876) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006739467) (lf 3260781) (lf 1062977062656868400) (lf 1006739467)) (node (lf 26941189349391) (lf 981897981551394894) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191327264458147414166) (lf 7084369465202851627036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724936103172250566740) (lf 1008926171352268890) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10403094675) (lf 107215269134352) (lf 9003056064037875679324) (lf 10403094675)) (node (lf 135802102669491) (lf 981870486713761808) (lf 135802102669491) (lf 135802102669491)) (node (lf 9298167940976811344028) (lf 1008911880922333248) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599021) (lf 81372987424776) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698127515) (lf 11544100899) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 1135020364117164048) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 981901278542774356) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 97865930522636) (lf 3522833) (lf 3522833))) (node (node (lf 123158188531868) (lf 1008913530592428078) (lf 123158188531868) (lf 123158188531868)) (node (lf 13893198023) (lf 1008906378532012056) (lf 13893198023) (lf 13893198023)) (node (lf 7584211047) (lf 9298023804341949300790) (lf 7584211047) (lf 7584211047)) (node (lf 3375425) (lf 16375513124) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 1044956066809085988) (lf 286725)) (node (lf 417827) (lf 95668451344430) (lf 417827) (lf 417827)) (node (lf 1843407) (lf 927843783054671896) (lf 1843407) (lf 1843407)) (node (lf 7449927727) (lf 8855446061760190873654) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033287691) (lf 3457393) (lf 120958225186866) (lf 5033287691)) (node (lf 61026049810471) (lf 113262784872526) (lf 61026049810471) (lf 61026049810471)) (node (lf 123159866687700) (lf 7822284264148849655836) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980549861) (lf 9298240000213807661152) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 117660831105040) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 11544100880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 981897979739455566) (lf 1843423) (lf 1843423)) (node (lf 17249050861) (lf 9127100424) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698373275) (lf 95668787241006) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568816) (lf 1135023662652096528) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16577781959) (lf 981902378054402134) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 108861046964236) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3342667) (lf 101166478721066) (lf 1335435)) (node (lf 96218610196615) (lf 1080963977066709046) (lf 96218610196615) (lf 96218610196615)) (node (lf 118211795902611) (lf 1008922871206674456) (lf 118211795902611) (lf 118211795902611)) (node (lf 70926084186161) (lf 8855446063959214129210) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1206980094371930122) (lf 3187075) (lf 14497136710) (lf 1206980094371930122)) (node (lf 62126769446959) (lf 1008923977362178134) (lf 62126769446959) (lf 62126769446959)) (node (lf 138003542139035) (lf 8855419025868775440412) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577650871) (lf 14496030756) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312389) (lf 107214061027352) (lf 10537312389) (lf 10537312389)) (node (lf 105565532897448) (lf 105564659515408) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272225) (lf 1135030262674980960) (lf 15101272225) (lf 15101272225)) (node (lf 2056439) (lf 1044909887320358920) (lf 2056439) (lf 2056439))) (node (node (lf 10537361549) (lf 95669054890030) (lf 10537361549) (lf 10537361549)) (node (lf 6912860231) (lf 864776894657298456) (lf 6912860231) (lf 6912860231)) (node (lf 131957033566376) (lf 7822239238048180518958) (lf 131957033566376) (lf 131957033566376)) (node (lf 3473695) (lf 1062930883167944724) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3473751) (lf 8707908131370195288106) (lf 1105927)) (node (lf 101166412513416) (lf 1080966172667043898) (lf 101166412513416) (lf 101166412513416)) (node (lf 121510599237843) (lf 783718704608559132) (lf 121510599237843) (lf 121510599237843)) (node (lf 7852679251) (lf 963875881427320896) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239499) (lf 13086515224) (lf 14765719644) (lf 3154239499)) (node (lf 12550824083) (lf 123158389522528) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 123156846411872) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 13556768842) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 138551552344088) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 1008901980485435408) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 864791195556511798) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 8117459179931387346952) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 117659288232022) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 180326886850568) (lf 11275272216) (lf 180326886850568) (lf 180326886850568)) (node (lf 16846250155) (lf 9298023799943902789678) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 990910675210174484) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3473761) (lf 15838576688) (lf 1122313)) (node (lf 6862972516324592599178) (lf 105561169854499) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12618104422856248573974) (lf 963864888726962204) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007157) (lf 8855401042256591503444) (lf 2007157) (lf 2007157))) (node (node (lf 10035244966473436872716) (lf 11543011344) (lf 990910678834053194) (lf 10035244966473436872716)) (node (lf 31339772796951) (lf 117653515730960) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832853149) (lf 963870387090407478) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084829) (lf 1098999263142838335) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1946378259) (lf 954870333855924252) (lf 1946378259) (lf 1946378259)) (node (lf 1417373) (lf 927847081589604368) (lf 1417373) (lf 1417373)) (node (lf 15906709733) (lf 981890283426496576) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 9395535884) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 819750800632234030) (lf 4362346525) (lf 4362346525)) (node (lf 1663117) (lf 864786790262095896) (lf 1663117) (lf 1663117)) (node (lf 139104396091621) (lf 1080959576134516782) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424567) (lf 990893079265738788) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 101166210285606) (lf 548875)) (node (lf 160531180961796) (lf 837769597188259894) (lf 160531180961796) (lf 160531180961796)) (node (lf 16107962574) (lf 954868679756480536) (lf 16107962574) (lf 16107962574)) (node (lf 16175194319) (lf 1135007169977974838) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 3178869) (lf 108863999754296) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 963886881576763476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15034163412) (lf 8855301932278463594524) (lf 15034163412) (lf 15034163412)) (node (lf 2023543) (lf 860268901815189512) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 131952334995472) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 105564391079952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1008922876038611028) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 1062924286098178056) (lf 1056891) (lf 1056891))) (node (node (lf 51129237069845) (lf 105564391891008) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526433) (lf 1008926169741606928) (lf 12953526433) (lf 12953526433)) (node (lf 1908841) (lf 1135024765385277526) (lf 1908841) (lf 1908841)) (node (lf 3473689) (lf 120955675049996) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 8707691958588081111082) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 864793393975787578) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410953375891) (lf 1080981565829988376) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577312605488510992432) (lf 8265069192104676802624) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10537246859) (lf 3416479) (lf 134153707094086) (lf 10537246859)) (node (lf 1369155863667154990) (lf 1135024764781297750) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 138003407790235) (lf 1008892086491807772) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528440295481) (lf 12819185706) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 954848892909928580) (lf 105564055535640) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 67623924949019) (lf 119858310889488) (lf 67623924949019) (lf 67623924949019)) (node (lf 942181) (lf 819750801236213806) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 972878683709046792) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682645) (lf 100067101401142) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834057990151) (lf 1080949679992307736) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 9297978763947629002798) (lf 7315742763) (lf 7315742763)) (node (lf 3195173) (lf 118757188304916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 891813885987192880) (lf 2617434119)) (node (lf 1044936279962468488) (lf 1135014320964337722) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330785941) (lf 963862689703706652) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255332403) (lf 8855446067257749012544) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222795) (lf 107214597963811) (lf 127558113624156) (lf 11745222795)) (node (lf 1515699) (lf 1135039058432458864) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 819750800967778350) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 1827032) (lf 16980599027) (lf 16980599027))) (node (node (lf 13745439023113) (lf 107213927710748) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980123835) (lf 864791188308672528) (lf 16980123835) (lf 16980123835)) (node (lf 1925315) (lf 1080963977670688822) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 9002920909869565952008) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 123156846370912) (lf 1564833) (lf 1564833)) (node (lf 12175328519692063694914) (lf 102266124582936) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930667) (lf 7896161322331974303790) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506479) (lf 11140382756) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1140924421) (lf 3162467) (lf 118760812396592) (lf 1140924421)) (node (lf 8633913991695749628042) (lf 1135012670153392192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804250415303) (lf 94568469954588) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727597867109) (lf 8855446078252865290324) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1812111379) (lf 95668450738192) (lf 9003056054142271029322) (lf 1812111379)) (node (lf 65424767508503) (lf 8053260304) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980386013) (lf 1008908582387449914) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419804) (lf 6272523563778688778248) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644179) (lf 981891931620196380) (lf 3959644179) (lf 3959644179)) (node (lf 1135012671697289372) (lf 1008911876090232848) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1892455) (lf 1135012670757371968) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 6789167508031340363788) (lf 3260685) (lf 3260685))) (node (node (lf 6509830169) (lf 878307492130979886) (lf 6509830169) (lf 6509830169)) (node (lf 1941645) (lf 1080959575597105176) (lf 1941645) (lf 1941645)) (node (lf 16175177901) (lf 837769594302578742) (lf 16175177901) (lf 16175177901)) (node (lf 3277113) (lf 13288128548) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 134151559610406) (lf 1204357)) (node (lf 1368103) (lf 927841589735833654) (lf 1368103) (lf 1368103)) (node (lf 63228026216531) (lf 105561169854488) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911055) (lf 8265006138411358617658) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3342709) (lf 120958627840056) (lf 11476885643)) (node (lf 131403384971407) (lf 1080980469741125716) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398212635) (lf 8855364982673246896156) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147447) (lf 9127583752) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 138551552344080) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 119858042454032) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 1008923975550238806) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 93467615510536) (lf 1007735) (lf 1007735))) (node (node (lf 85837127537679366701088780) (lf 123156577935456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 581699) (lf 1135030259721961488) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 1135026964408533082) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 8560181039900245147660) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3227987) (lf 14496907306) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 954865386523361338) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8929206032956583854226) (lf 1135026961187029016) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507192107241) (lf 7896161332227578953792) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11610988677) (lf 3539325) (lf 127556905664586) (lf 11610988677)) (node (lf 32439284424723) (lf 1080983768276009050) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029609626) (lf 1134992876326813724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950943288) (lf 778288) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691192343) (lf 116561319460888) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 138550008840208) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876611) (lf 954858790057574446) (lf 876611) (lf 876611)) (node (lf 8658067577) (lf 14496628744) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117288054694580748428) (lf 105564659515427) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 95668786282520) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 837765196256067630) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 108861583835156) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3244381) (lf 1062950674377408560) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 963875884313002048) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1098999269854716114) (lf 92369446699036) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16443662547) (lf 9298239982621621616704) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 13087211555) (lf 134155988795496) (lf 13892968591)) (node (lf 16443138197) (lf 11274485776) (lf 16443138197) (lf 16443138197)) (node (lf 123709890978005) (lf 954858789789138990) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846315739) (lf 15570108511) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 878301993364799516) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550774941) (lf 100063611633680) (lf 12550774941) (lf 12550774941)) (node (lf 8929278100447367282850) (lf 954865387127341114) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157563658807279808) (lf 1098997065461956616) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1826971) (lf 131952938975299) (lf 1826971) (lf 1826971)) (node (lf 14698537163) (lf 117659287601176) (lf 14698537163) (lf 14698537163)) (node (lf 1639378441600868458) (lf 9298113871936450363438) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244337) (lf 101158828245028) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11275411590) (lf 3178861) (lf 127557845188656) (lf 11275411590)) (node (lf 129753983303820) (lf 963883580894396494) (lf 129753983303820) (lf 129753983303820)) (node (lf 118211661586583) (lf 8264925057125391384604) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936103172250681428) (lf 9298239993616737894484) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3422773267) (lf 102265520603152) (lf 1098999269853921372) (lf 3422773267)) (node (lf 93694038668630720082395158) (lf 783712100156669968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832803997) (lf 954868685393788992) (lf 14832803997) (lf 14832803997)) (node (lf 139105067245805) (lf 8559919828922833928200) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 107212853674012) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 1008919572671741968) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 1080977171810222158) (lf 7986798663) (lf 7986798663)) (node (lf 3440913) (lf 9395634188) (lf 3440913) (lf 3440913))) (node (node (lf 12953329821) (lf 963865988708352046) (lf 12953329821) (lf 12953329821)) (node (lf 12322920488879339946054) (lf 864791188308672536) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980484269) (lf 8265006136212335362102) (lf 16980484269) (lf 16980484269)) (node (lf 3506491) (lf 14764703780) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 909820588183650346) (lf 1204359)) (node (lf 10847144912193109418018) (lf 981884785264377910) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 102158438020455122562727954) (lf 1080977167783411736) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 927843785873408058) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3449251) (lf 8560280143281303289912) (lf 1155085)) (node (lf 1071961176664260750) (lf 1135023667417153620) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357961242) (lf 8855392004271011168284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880279) (lf 12819005460) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046451145187332) (lf 11544059928) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953526455) (lf 138549740404752) (lf 12953526455) (lf 12953526455)) (node (lf 123709890961569) (lf 1080983768611553370) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105595) (lf 828737101985349640) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875768844) (lf 11275272259) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1663171) (lf 92369445945368) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461608) (lf 131952939040880) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522845) (lf 8707908114877520871436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 134151828045866) (lf 9463472261)) (node (lf 101716168335497) (lf 981891933633462330) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132995624981) (lf 131949449314328) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248952557) (lf 954868682172563520) (lf 17248952557) (lf 17248952557))) (node (node (lf 1140973579) (lf 3441023) (lf 120960372670546) (lf 1140973579)) (node (lf 11289920815357025861650) (lf 1135026965952036954) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057755) (lf 105564660367424) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710125199416) (lf 12348809272) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838659591) (lf 123156241842200) (lf 5838659591) (lf 5838659591)) (node (lf 12550758555) (lf 927837185984806928) (lf 12550758555) (lf 12550758555)) (node (lf 1990885) (lf 1080959579624177710) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 134149546344456) (lf 8658034801) (lf 8658034801))) (node (node (lf 221207) (lf 113262785298510) (lf 221207) (lf 221207)) (node (lf 1035945575395639430) (lf 113260972589080) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 8043645202929371578414) (lf 15906726059) (lf 15906726059)) (node (lf 3260711) (lf 120956211920916) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 14093533232) (lf 11208417415)) (node (lf 96218878664843) (lf 1008911880586788928) (lf 96218878664843) (lf 96218878664843)) (node (lf 1098999269854716052) (lf 837764099160358940) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16846315731) (lf 9298113889528636407886) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175837705) (lf 13086425104) (lf 1098997069622706246) (lf 26939175837705)) (node (lf 2007189) (lf 102258473893904) (lf 2007189) (lf 2007189)) (node (lf 14832853205) (lf 95668786888750) (lf 14832853205) (lf 14832853205)) (node (lf 16846119099) (lf 16376127604) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428896601853558792) (lf 878307490923020316) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581213) (lf 954865381221548048) (lf 1581213) (lf 1581213)) (node (lf 7047258149) (lf 1135009372222488634) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 9003056017858387312648) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627507527822) (lf 11543707715) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 11543707672) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177963) (lf 8265123225404600696878) (lf 16175177963) (lf 16175177963)) (node (lf 3277107) (lf 828760191729549348) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1812045835) (lf 3342701) (lf 1099008059235991600) (lf 1812045835)) (node (lf 61026184060971) (lf 1008919577168183374) (lf 61026184060971) (lf 61026184060971)) (node (lf 9076798002144061571222) (lf 7822239228152575868956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576213) (lf 9298167939321234718810) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013707411) (lf 113260637044752) (lf 9003074078436385194076) (lf 12013707411)) (node (lf 101717107859607) (lf 1008892084880637968) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 1080969474960392256) (lf 794719) (lf 794719)) (node (lf 16980599005) (lf 8117233999950018412552) (lf 16980599005) (lf 16980599005))) (node (node (lf 12550627475) (lf 11544101027) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 981901273039798288) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 1008922876307046484) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 101164465455116) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 1080959575597105187) (lf 1335331) (lf 1335331)) (node (lf 16040714443) (lf 1080963973643681816) (lf 16040714443) (lf 16040714443)) (node (lf 7584211023) (lf 927841586850152502) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 1062958370958917668) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p37391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5229cc8a70a711d664538758906b229c41a471d91821c7245ec8c50e3922e645e871c90e7230c38e4871917e1c72437c8b90e3914e643785388f5721cc29c47a990e214e20e3c7a9038d1e9e3d381c68f4b1eac0e347a18f4a071a3b1c7a1038d00463b180108ebf1d7c00847598eb20042198c37506610cd61ba8334866f0dd419b449f8a02127a232c50308c9119e281846687ef14141fb43fb8a0a0fea1e8c39907a10f561cc83d4879f0e641e7441f8736107a901c4ff0a29144627f85108a2713fc28951f583ea47d2893c509224d0e4e0fd8392a38f08248e351cd841647328e4c3a12391145e0f98516a2f71d248bd51938cc6464a8bfc563042945ce0fc9172a2cb01648b2517786ea45da896c50922fd14361c0912c853b0e0414e42a387020a8a202c50d0809099e105826684d7082c1354269841609a2258c50909610f861cf83e086130dfc184430d86fe0c32187c37f061d10c61d0843086930df41a4423b841208ea11bc209046d08f6104823c84db082c1364439874210e2219c3a1086508d61048234877f0e741df44838a16120a240c50b090111fe285847e860f0dfc183430b86fe0c2a166c20d059909be105826e87830e741e043bd873a0ef21dcc39d07710eee1ce83ba886f0e8421b447b8a1611ea23ec50b08f914a628385288973142425c44b58a1212d2259c509096512de28484b6a373082c8dc51418a1645028a5c37f2295176e10485daa40305748ffc8650f1b227c3c6429f846a08ec2c2829e8f471e8c0e3484990d621223f3c89f0fcd47f63088642912b1e1444a51fb8bba179c2ab51f98e660a640ef51f781a6033c01751f589fe1d2428a51f38e92132c08b91d5231647ba8f8d0bd08823ef221ac3a1086947be0f391ed82d606628f5c441217d47a63a084cb23aa479e0f491e590da06643cfc8090f3d478e0fa91cea3c305d43668413093d477e7f98fa3087e3fda28cc4ff0a3147762c085a2a3b718343058556a3b31ad48ebc865113b227c44e51d589fe07a42658514977347545de83151771475618c831719c9474e39087270e1910d6331843499d733ac5e351d18742116a21ac10b0869473e27f87490a2a45f41c551cd873e17242ab51cb8b5e020429c825910e61f263fd87c899d734041898ceaa393040421b51c780ae08ea8e2c5890b0a1cca15ec2070579470e1548dc4a3830e840808434a37f0e8421a476990be1da28dec39d0afe0ef288dc2090b0208da3e5d11b0f9546ee061828ea373172404d826c85430e041504255840a020412a51b7853a46d630c86150aad46ce86483c3214d0e4e3aa8392a3630ffc1f051af8f861daa8d6c7390de546ae079803d0882450c8d4d13b02351e1642f87848f0f1fec3c351a78a8a151c37051a58a7a14fc37051058b1644128d1c60106f20aa4061828ca3431cf41c4451789fe1d1428b519f8ac2467601b8212a337158c2d782050102085412c91998f861eb28cbc08b04b11f6e45387daa32b46542b2856321b146567fd85611ff9464e085843885f30ddc17c517b86e645ea8c8c39d00ba035c1e042cb805e4424165830aa31f22ec3e5518d89fe145c0cb918b90c61e5e4578796a31318cc88d8828a30f1b443678556a30b170430e4239841208e2882c2092209460e1bd8392a30305b4250517f8dae10a425a517d900a21a64358868a2f707d41c651798086448c01751778d9a05d419a517586fa1b743058732a2e7141c2768528a2e314241be86df0e6545be0fd8392a2c314e48b085d88ecf1ebc4548766a2db1d2c386516b90f61ec28b4c84111761e228b3c6ed0bb145962a0853b0779458e29c916190ee229c437515f8c4a17528aec6ed088619ea108c201042108561008214a2b716b42ea51598b5e17528abc0bb034206ac0ef515580aa014c009914f22a70cfc0ef51518f7221da43dc89910f5453e0d880baa29b010403a47618ec2224c33d514b8d4e052c18551498f5a084a10ac03b0429451e00e801500e9451622080f30239450e2b28214a2831a9c0a5847ea27f07a40e385150f4222ec430513d823a44ee3d9878391021e0a40ec81d114e1daa89cc193015544de09c8695226b0584899c6bd22631e4443588a2a25f07340e582a10e560c32896c611054144ae1bb81370d2e0bec35e91298fca22ec44d51278da612d203cc091017501de03c801300ed176e2c0824105fe017c11d45d78bb614b42eb51258b5a1762891c0fd01f6077a890c381053d447e286861b0809204642f8810a23b1c7431988b9223722ec441480b914e20723adc75b1015001e00380010aea08823e1c8a70f8540ce00380030b5e096243ac5af0b5a40ca41cc76110711d763ae88748fbf1d843ef480d8eba203288cc407091d1eee3dd88a90fb9445e3b287c6a22b1764889c81d114e21da412c8a90f750a6e1c0829a8ecb1d9441251118f7622a43e2510f8e7e1ae2886cfa305b23f8a3dcc8a70f71442e433877991121de20a2c145029200ba884c147028600ba883c0c3054a03a2882c0630475440e3f888bb11550e2e1b9838a8427080410948f191e2299447e82a913dd23c64788a05054a24427b0c2a705562cea478c2a7055623c277dc05b00be077a776c2a705562d2a775ceed1dd600cc01b8f609dd73bb477d803b1dd53bb601a8039007a3bb2880c1f50711) (ReplayFast.packedGroup 6 0x79499f819501b6037c3d0878d02b14cfe3cc87950f1a1d8c06e8158a67b012c11153178c364c5a99dc29b03b20c3a99cc07102c14cde2e3826ca66b1b1c37a5333855218c2998c7910fd14c0e9818198a65f050c183532da37601d2995c3f9265320bc433417782ee048c0db5327801202a2992c4c903de482a991c14b0901482e901920b0de54c8606280c31b994c7e21c845ca41f1cec907531da3ee0a8298dc3a1073e12ca98cc72905414c5e06b82a0a62b070c07453138d3a0be2915d22b03294a5e94b882ca6231e94419530f82821a748d8530d8302077a985c06701d1389636486c71c494c261919183260f1c8439192f6a60b49a40cd53038f3a1fda935c16b0d9249ac0cd53018f1a1e8297fd2690de54bf602180baa5f7097c89052f986ea1fc43b1833502620ad418552f5844a0a7414d872b25e91d961fd83f90ae61d941ea52f7844a0a8497ac1d906194bce2119140a5e3162c03183bea5df097490bc0d7242d4bb612d804b25d700443e352e98c36103a973c06725cb085c971c58f049d4b8602091bb005d4b7e9059202a5bb1e34400838ca59307a408b92c923a94b6e3cb819aa5b3211443252d78716066c96ac79d10094b4e06280e6a5a3210443085188ebf04d409982bd0fbe1d7a967c253254905e60bb8179005d4b3609b8160a5971de43d34883910618c2964d1ff02c54b1e3b9887ea58b20a41fc52c38d3e1cca960c60907f14afe32e8732a57b182414652bb8eba1eba95cc13705f51ea640288690a311d963b287a8a56f016403a52b58b8e09ba959c75922914ac60b5819aa55f1cf41c552ad90ca4aae40b83c6a5530794303918ca54f1cec90152a582d61b2419b52a38b7e09a2950c73d07164a7e37a929d91261ffa94dc81910cd4a66112830d03b2143294bc84508cd4a5603880e8a52702f40e08634a45348a4318529183e601c4947c51923fe058205ac0b5025206da906c745241a145a946c067042e092a945c29b054218541365289a2161462943d18f0ee94a161c4922702c14a0e884830ca50303341fd527f8dbe12e293ec11702b949ee1d292798d3a050423346078d9205ac1ba84cd0e7607a427f886110c61fc43cb8893066e0cd40cc819b0dea1bcc8ab80810b5e192407885d510ee1f0c3ed853904b20af434d860710dd473e15591cea4ef1f6c29c82bd0d3617f443752378bfe48da93ac0c507f60f0c3195273854a030c938c38b2486039a936c601054e49b2937c25d224149b6923922d0c6149ae37a92698f3e22da933c1750d9a0cda250c175094149961378276a4c7094c13b52618b0208e292fd2430715497609c8160a4b705f425b52598bfe0fe292bc16d098e495636384a0a4a7158c8bf9251a2d6176291dc1e92475493e91f83f8a49b0f5c925c1870dbe12da924c11703311c4e39584808c6b0cdc12991208c5f18d4389862ea48f079c922c7470715490e3bd8804a4831d241c5523f87960fc291ec5f10d0a1c327d8c1931f6148ee28b9239a316066a91bc0c507f148d62b485a2a467221c31952318da612da917c5ff074a0fea916c807111948ae3cb878aa453487c28c52278f222012912c3a5078d488e0b686c70826127a910d203243f21a4445521da35603a290dc8290ee948663089120a42f186c89052158c120a3a909c0e9235618ca908c6c7093d483e901920d8dea482e4498862a413145c903d10b01d10e4e1bd83928f931f243d5520590de21828fcc0c301d147863b18860a39707dc8c151bb80a601540ef51b780221ea22cfc5670b3d46c60e38872a3571df444651a18d8e22a28cbc0c501d1463639d9181899a480a8b7c6110539459e19b915d8ff221b28abc6f30ac21bd28aac38123f1453e0219156a28708148e5513f873e46c2165c37f059544e627f913ea25f00748aa429f84120a7a895c381236d441e0f4918c8a2b1d0428a5101807244e2675c56122b92ee62b09166918b0c5c89548c38a024782460c379237522fe5dc8cea91770dcc8d048af840246aa456c5b7232d22a62809180914f073c897489f8ea245ba44cc03d228522262b2821290d700fc8a7485f8abe084a107c201041d0e361b9838c851b0de41464257840a095a12dc20504b50966102825890a307c488342fb86ee0bea111c2030445087e101821e8443080c110421d84060872147c379051d0f4e1cc83d285ef0ddc17b433386ea0cca148c37905210afe10382be8577081c15d480986e644021c4c37307110e1e1b98386870b0dcc1c2441d873610721d9c397076510861cd842088370e6c20d44a18a0212821fcc50507f11e9640487a4900f202440347f990121fe23f5c8090fd51f4640487d08f2720243c9477d90121df20e3c86b038d1e76435879c906321ac41847fb90d621423bdc86b0ef51e4643587908fb31fec3ec47b78ff61eda3b9c7fb0ee51f8e3fd87e28023217c008485b90be216a3b8c85f0ee120ee42f883a910f2224443482f911220ba40cc88910311f3644487cc908b227c4224817913e205a449c8af1159213e457884e907f22bc41f47f3915e1fca437c8bb10dd1d8e45d8762909b22ec426484191762102414c8bb10511fc645d87f08fcb22ec3f248819102224a42cc88110b11fbe44087ee90af226442b4821913220823ebc8990fad1db644c876c8fdb22a43f647d59152)) (q (ReplayFast.packedGroup 6 0xe04a128da6a8a716bc928d25104254b5e0f392d6a7c70df41bd87b50f661e14440811d27c619ea96ac2bd057e0b94195819b25aa22eaa28c0f90ca2107aa27d3f710e5513640388a4a56f220443e47e3807e4ada141c2bf0fc61eaa140ce8f06e20a0414191b0a8971d0c1c65449820204baa23c53d288b153434654438b5e1762a20c493083d14ce10f853305794ed613893b49d933b24751543d8eb21dfaa10c7b904413b26764856528794fce03a8246a7ab159ca104ec985a64fcc76a8e991d3e3ad4a208ec904e23aba764ce8f1d6a00f49ea8ec904261ecc44087b50f0a1eb441a87c301e6080c13d88ad1d8a50f42208647228a19ec20f84c707d23b42a20ce8f06fe0e041bd93b51d5e09ec5908cb91a6634bc6a083151d7a091474a943f80e22f2a5f1c31506322f8aa06c24900ed4fce1088e990f5e1d741f78edb281a3a3c2ba859727e650f616a8edea8773abca12c27b1d694fce35982cf1d79457e01282cca2370844754d16b0ba93a3e7478ea927e6446ca128ea31d1e157c109943b284a1ec443d87b50ee23aa474c8e95284e015c0548eb522be0fac7688193229a3a7aa1dd4251d463a3c2af8eb504261ec443d83ef22bd50aea1587aca84b5094751803b07de3a62a12ce8f1d46157c1088eb50f6221ec8afcea31d1e157c76d915f0b5e16b4a125439807e01d2747ce8f1da950d674a80331d3150b602b914ca857202c1e9511b87863b0274ec2a905562f9a747cea31d523a3c2b285630b023b7ca158eda9d1f0dfc75483812236090ca168e8f286a084a747c03d1d3a3a3aa1acea906fe0e0488d8243286a3a52a1bc657237d50d6754942d286a1ed43b4943706fe0e0474e87b110f6160411e80471dbe3ad474f942b0ad2055c76d807301be167474c861f07ce17542d68ec4a86f0dfc1c0911b04823af2a1ad42d286e3a741099435286f3aa41bf83812236090c74a542d86fe3aa41c0911b04863a54a168ea30aca00dc1098ea3285a50d63d8887b0f6a1dc401b85651d6a50d474c80df284e0292a1ac3ef07ce0fb476d8ec51da250ce3769124a85f50bc1528ad928630c4c591542f86fe0e045e583131a5d50b616f8edea85715a4a10542988a24f3aa13c0810106509675794071d89508e2b3859ca84318f42ce541f862e0c646a3541d86fa0dfc1c093ef84d24fbc133541b9daa157c751541999720a9465f5417905e211aa0ac13926ae504e898815ca6670aa499987cb1181504615582a91b75503e11e805704a14aee95d8596a81b189475a540b81020292a04c5450479501e1be8381280b172404d826ea80700dc42f5401a74633aa9ffc7ad04214ff62db83d29d3b00dc01a8e9ca7f703cc9fcc64708394fde28280cd038d4fd656e831515c14ec607893b0a7e70dfc1c093f18b16018c11e53ef8a8a007411e53ed8ac6084c8b59124a7d74b540cc53e981064f729f3c059077d4f9604585b707a94f8e0c586e306dd4f8618b8c90a7bf1fa43c8815ca7bb1ed43b880a88ceb1ecc4408674a7b7369418b8be6a7b30da41b58c60a7af195c34653d586fa0dfc9e9c10b0cc60b329e8c453279f146c24753cd813e498a9e5cdfd062e30622e9c87b0ba54f26107876d01494f1e8bf87b110f6158c2ea53c59caa0c5c6fc53b586fa0e049da53c39ada351c18b8bd0a78335b41898d50a77f0df41c092a2a77b192407893bd057a1f843ed8785111e046c18c8678a77b0c5418993bb8236225433c53b98ab6457a9dbc08101511db63b687b0a76b024413353b3832604729d8c11b2276217a9d7c62504221ec43d7887b0eba17542988596a75b00f408d913b04254eae234857f077d4ea632880f908394e9e10993a58cf24e8e44087b2a667180499953a186ea1b24437539f8fca1ff2938c74703e20aac938539d8416082414e52bf8cc24afa9cdc6c90de94bee01791f725f54e6601e820ea72f448415082610452155a9cac6950d694e4e30082a90c654b0606692c0a7231c843958642a65707cc062932b0a314e3e3b38212a71b061c36f84b4a4171cec9055243a4860e329c5c16b0d920cd29c4c6a5061d4e1e39d84bf24054e160fc8528a70713a429453818e924dfa0c6c1e510c2219c3b18779031a0392969c1f325a54dfe0f98518a6fb1a740a082faa6f713340cd537982721a5423253778fe622e268ac4cd1a294dd63cb886324054dce0f787eaa6e32194433889d110e4dc435e515da2ba480a9b8c71b0c551fae28c93670fd621b29b7d109005e0b0c185536d8892120a8bcc091041645e235bc697062e1ada739c4c7098a39ca9b5c1e902da130491cd23924054d5618b9354a2cf05ac0f4918d0d92459a9b4cd4f26cf0c5c09b869705f54d962ca8d22a6c72f6c6cc8d4d0b2a231217bc7e705ed4d869b08d97098231c29b0c4bf099a31a29afc3750d9217fc437535d8296120a5d9c4bf17654d6e363920ea6b307bc0b053578d2a1ae26a5c1370272352a9aac13726a10416084810503bd4d4e211847aa6a31d04947c1ef251d4d3e26383d4a59b01c4966417789ee02d40bb802ea6270504989534d866e4d2e3f987fea48316fc135488383ea49022d3c86f110516962d2853b0b4d4d2688580e6a68f034c11782a0a5974b2c073528983e64a240745345807e02ea9a1c42308fd4d0627f813923c2146299fc16b06ea) (q (ReplayFast.packedGroup 6 0x19c0b04fff8c36163c1258f0f044e52f47ff554b83da54baaa4c319197d551e27494a6aa8b07d4a395543a4021462aa0c3a508cd54fe5e882ab15b14da610b822526d154f6277870caa7707d4a9755399976332c18b8bb4aa6f18ac9168388aa6b2cac1558d62aa670f0c8565531a3ea45f4404552f8e921ea4404552d89d61c32798cf3101be3e12a95c51b081d54a66b6952785562cd2a92c6cd2409548e59a952185523502a8fcd4305522cdaa8ec02501755466a8c951b85520a9c59355199a660aac59055179ade0aac59b5473a8e61462a8ac2250619544e3b89114aa231144247550f90d21442055c6970d79029e0558003014d543602c91bcaa172c1c1558cbeaa13475c28c55078d2e18ac35e9505913a2212a81c8672a03221c31554ff99fe34a418c8bc4a9fb0c645ee54fb854a34faa1ed43d023953e602c83bca9ef192407882be9d3f1ee474f54f5880252f27ffc3c31ffd53ce2009164a9e3146c27e54ef9992165466554ed823a003405454eb81e2525aa74c89b0d71446e2b1911aa5f74e7497d5397a36a4e5a9a0c1ef268144fe2e0913e8597154c165512f84e244ba5d9c73717654d6e25f935aa76300f49d853338c024cca9bdc1e926f54c9639d9324a59b07ac966526d8e8e49b2939c1f124e524ee0f4893aa69307cc9a454e7807a084aa20c43f28814f661b093d8a7ef0de49fb4e73898239ca05ac4f7016948f627a923ca39f07cc8e75223898a488a28ac4ff0a29537612194dca9cb1d4c8c154b7828e52da9aec6a726b94abe0f392aea31b07a48c648ad840a22b244fc37b113d2266100889890131d2440454e3864a0dbaa70c08129bf16bc12c53238d4e4c8aa6ec56923b9536e2bd857d0e655366100875929af1eb410754d5899a4832a66c4e32999534e34b82f8a9a302440469120a99f480c99483faa99b108ca65c17d0969532639587290cca476aa63c5490a821672a62c0610775530e0e881cb036d53061228076a97f13dc2738436a97b160c1de54bb8e621cac2858149090252e602e81dea96f08ac18654b581e23272a59c575044152c685690af0dda42a29c7d38f00e552be0f6815ca6bb4d740a58449090124ee2609202927324e449d8556a95b079c0f881ed15a9215e42b88369f8f132c7e352758bfe031440288030ef620c4443927501d152ae3098556a6930aa406193490a2d52a606285ff07f5529e0fd87550a5151f66eb85ad07e651f42ea54a5812209b2986c7230e521c32284c509261918d60b281d30c69528e6bf86711b3552860f48198a93f07a40cd549d83ce4ac2064c0c501921dac052549b862a0c4c61d54998e824d5aa4bc64905794b463a081ef25a24de2a20c0f32881525641a841ca92706d4048827125f944f60c98c9d807a44f41094c9b99363272a48c74126d5523e1008899233222b2408c8110f69521e89d9486a91b06d497e4679888219e2a45d121047952269d18212a90f00f408d4e81812209aa65accb51d021304743548581f20afaa41c80b1bad52060c586e309f951fe2df826ca8fb187c207547b8f120582988d31107f14a26980815a892f03149444495892e12548d854798b7e17e2a3bc55f042951d6249945090e31ad444e8870a8e7475c35e5471908a1e82a37c5070a161232a36c04b0eb151ae2d68493079d51862a684388197026c2e483e0819303240658758987b0aaca304895912a19ea61bc30b061a0b1461ac22d0aad2eae5d58c3d186a133461b4c3d8982131c61e52bd819a4af2a34c5eb081d519e90f9202a8cb17ac32154638fe60cdaa30c7470bfe07c4919838ca8bf1d1428b921fa43e18caa2ec1bb0a3148ce9198802a8b709ec1104433820210ca8c9c3a12325516602c83ba89e71d342799384a8af1a5409c874306320e34400878d108a22740b0945588ce32861e186bc9937328425f8c9aa87708241244bb389fe1324338851523ae1ae25d5cbab17662eb2a12c05104411e0e3c1876e90770ce48dc47e190761f829f1c7b722fd4cf636984b0a5ab14cc15f527784ee0d44137511581060292768c17d09713a7e2ba804b0441375e04183d38b5a0f4a675c57526790a0614082128dd71a9c9ae43e9810616b488a83d286e300ec01b8ef28657088415887d70f790a0641287ae843f1d0c1c4944d0d71080e1f4843b1d463b247478eb91d323a7c10f82e505e20bcc75e8dd727c63b6c768803d1d923ae40788e99276a3abc10987b50f0a047408d81e30f621f5c3d988810f5a1f6c2d78e8d1d1e080c1b8838106f6192415f867b19d60cac19686eb25aa066c75a828113da1e5493b82aea7c703c413a82db1dbe19249f14dd78aca3b4210fc03d01e23a3c6eb821e87d33a8c7648e8f1d723a6474f93b5007a03c475783e9284a087a6d9c5650c92084c15e85338fb61eb210fc5330f5a084c297852b057a1eec10f45338f721f6c29943e99d4636cc74c8ec91d723a3c1728ebd28760fa4768c2db1dbd0fa674793b51d5e080c2218ed111321eb43e188ad07d23b12a1dce8f1d32375e9da943a9b673a64a2b8ec91d723a3c74c945505ca3af49da8eaf01e2080c1be838106f636cc6dd82db05723b7ca2c827506ce0da444c8edb18ea375c3d681e70dda1f6c96a5459870234daa2bd3b51d5e509474753e3807a15949f18212a8ab4ed47578e8f06fe) (ReplayFast.packedGroup 6 0x456c78d82951e293d767ae86250c4e1c8c04f853d0a761ca41f683e72b82187420395232b92460c0e481f7096e572c154939eab9734f462d94911a755726188832329aa1a5caa982a9287e571e5e593551a7957161d294a89ebb14f429d85fb2b8218742038f5d0b1e548c39f862b111621a4ae18ad92abe2cc2ae1c2a926fe34f27aec25106220c8ca6a95230d2e1cfc2ca8f5d287e554aae0c61b2b7f103cadec325072556eea8c82252b4e54fc18b95288ba7174c3d850338b5e175443b887f0f861edc8198212ab730a5481e556ba65a55aaadbc1f30a3256be88580e4a84b15e4a12556ba47656bc6b58b33054a34fcab58251048e163c10b82251b3e353c3a195b5918a2f72ab5cb330c3635ac0f88bdd06222ccc6bb80c5013e01c407287770f1a4b34ab555abab56092aad7d519247656d412882470b1e085cad755b5a4760c84ad9d5292a7e165439f83112b63569c34b86bd114622943c88807259a2c9c0f68388ab5754a410b95aaab5f0894a94873f2b5156b6a9495ab8b2a1cfc19095a9aa7e2314ad3cd4705562c8aad2c7d50f5e084aad1c1e71175568642787feab3f32fcaa58bb4ab3b0884a05c7b927fd1db601d876d2815566e01d80a70edb1db410952d582da4c1499a41b98c924b520cec19d0372067a91dd23b0dcd56661a583611ab63684acbc607231945ce1d18480837712148b941638d7e228c3c8815f82c606ec0af559585b60e4aac8c1bf033148eea8587232b220e4c8c181f71fa609e4a85834b06c233246228b07198e32f466684cd231a05ac3648861247648343f8919b25495646ac8950b063e0d2c1b08cc91fa6186c2fd9593988a2c1c6608ccd197a2ed46658cbb03ca1414062873906ea05ac3649566ab230d7ca85558f890a529aac6c7e729a5562e266918d2316067a7e9cfd31991542ea858cc8ab130ef4069829aab0f451c207861b04d5561619c836eab07123c24684470905560619c82e0aaff1d0c942557d80be08ea942c1ed250955ee02894b2aaaf023caab532da28e00fcaab91470e621cbc01f886b265955e602a8482aaef1d04a39557589ca1c32ab9c187069155c60318238aabb40043129002aab751341c451338d2e44cc9664fe98e8607b47f4555183da54b61c4944d0d7952ee19285a4a5571ca4391952c9c0b04e409b8e04a323074caa8829aa2a701c479c43c1a556454c30d87310e5e0f048c8801d297554f639487232a794aae30d92aaa2a7186c398872f08e252f400e80d322a51b9e373955b2ab955be1a583611ab63684ab6c4cd0c0e480aaaec9d313ae367c7f194fd1ad60e4c1a5836106be36645998d5b1b4231b43a0860726fd556e373955d2ab60c946b58d9f00ce2f743a1831103da0e24400878d02c204dcab5c3211a9d55a61a5836106be0c7c6ad8da118da353c1ba816b0d921cdcab3c697026e46c2ab2d54b17b95576373955d2ac70c9466455618e82557e0f78518aabb1b9c6b5955b06220c846cf8d4f17ba1d0c34b81ed071220043f3889d26ce085c125858f0d79556e3738cc8aaaf069c05d555395b22cc40f79472a87f0aa4a1f554da742226aa5dc06122a74a2c8a9829aa55752f41dc801d01a652ec945833f05353fae88882209fa72c1c1548cb89e17100403183bc9e0312141dc46e78a7a1c8c39586e71e020d2c1b0835f0726460c0f081cb039a3fac9558f0b00ce090c1868fd3228e4a2ca9194d5062e552656c82a91795535669782a916453f4e7e6840f0c36548c1348fd304f62f2c69e93551a5d3c2e2fd8ffb0c4e3f8c7858bcf17c22e845ed8bdf06ea1b2427f918d099a482c43086ad10dd3c2e313872b081e186c1ff84011fea123c2468483088e108c1f8809f273e0aa47858d42a73f2bd4598936b165d3c2e15480711a7a316c2668f0aa557094412480570a761cac207861b1fff15b411e82d506153c2656c8bcf17c22e847848bda9fd701dc5da8f071f4f01c45834f098d925352780c6e70e563c047d3858f1ffe3fac784824317be489430d8bd100ce0c545e98bcd061a04c40a58bd70d2a443294dd2ab10593c263738f011f4e3ffc7f58f09244b2f441538bca9e13091c1128f0917bd3ffe7d3858f1fd63ffc03382430e5654a418c83171a8e0c34098814b1aca1a548868d610c365462886c3a5244a119c42088149fff091c7878319062e351c11295189fdb0b4c8a54feb8ad2546484a861b1fd63fb4a958fe7261a1bb4a8b4fe9a6ce4e7c1c44fa79ff618947fc4f119b060c646b14f0f9ada0a9c1898d41044a3542784cbd11e0b0c545e64f018dce2ed466595491fd618942d28fe89d2755346604e91a5361462373c2db0dce0c942d2856c8dcf554caab824504820c84a9f8311221a17ec18882db05b20b3c7ff8f0f0c4e3e9c7888f051e0203c432486e7054e07b41c488010f1a058409b8135057a1eec10e46e79e223a4474985fb1ada351c34b93551e121af46b4851b11364c34785886f0dce35ba7d3c6271ffe0c440aa8fa705560e24400889d2a521af434b8b229f4f01c45934f0f9f4e3c3ca9f81552ab21d1ca9b55599ada351ca83c73f2a0d555e2d29552aaab00d4783555385b615b2450c8191141554619f80972515553e19f826caa9b0e946624fff8b2a18943148311199635b419082a71aa22f7c6a0813703da0e24400878d1ffe)))) (q (q (ReplayFast.packedGroup 6 0x367c207953d1b421cdc12b8067048a090c1c98d6b06e607c41fb8ead042a1ec443d85d50b5a16ac1fc882f0e3a1a5c34a8d4f1b163bbe0a5830c9d5b019c0628f6b01ca1dd441483f907f616b4a1291510ba90fde2fd8f930076084c3d687b9202a50941e383fb1052205212bcd9f0e6e031413c85590bf60dc410987b10fae21ec15781f104ae091c1888ead1e7a037c7c942579b3e163c10b82252b6a353a0cfd40b28490216373923b0002003c5998d77018a14f429d861d04f215642fd8085081e40cc0cf806704ae09241888bdd03d60fdc10a87b10fae21ec15785d71d5b17542d683f91066189e40388ba87ef07ac06285fb01ca1dd441483f9078316b488d425784f240cc28285fb052a089411f8d4f07260ddc6b58257042a1ec443d85d70baa1cf42d685ab07f220bc38e86971b3d095e11f8f6f1eea0c549d7419f8a76092c14a8f0b033e037c78b419f9dde3dcc1e18f74810b003c5998d770a7a14ec30e82790ab2103c12b94f9010a3e4c01d82130f5a1ee40cf408584f215642fd8295044a08fc6a783931ad60f0401d82130f5a1ebc042875d205e411c82083150ae6165a1e0cf85062a367a12bc5590a76092c14a8f0b1df2037c7ae8f1a833f42b41fb90d4801f1c8c007872b04ae163c1e08627033e019c12282430726460c0e5830d1d5a186ca9194d50d2e571c1548ad9062e554a756c723230607348a38f14833f0f0412b858f0e46003c1c185590bf61cac1b882130f5a1ec440587d71e9e0fcc30d840107fe548c0cf8dd71dea091c1c991831d5a085c0e5886107e2463cac18f571e920ab27abd43f1e953bd630d86270b1e3d5a0cfc61b2a460ffc20087230e563d6c1c991831d5a07840e581f710c60fc43cb84bb2b063db456c8af5033e3bd47cbc15721293db6a1f8ef49eb7189c7abc4072b913d3eadf800e9e93084c3da87710eda029406382908783095c2c78723001e14f42fd83c1048a090c1c99183039a561c207829b07fe548c756873f2a053c5629e853b0c3a0d2c94543c184ae163c391800f0ab217ec1b882130f5a1ec43dc87d71f260f0430d83ff2a461cfc315888b10d20c94756c73f0726460cae181e107e22cc4450c4bb0a250f061c1853d0a7618742078279072607ec15682410782037c7a494251e29095e007853d0ab2095c8a388a10c4a3ab401d82150f5a1ed43e1880b0ee256fc1f9861b07fe375c13590430102538415480a49d5b18948a3853d0ab23ab41f9861b07fe09ac7cd8f75011616b4a158f569d5b53cc7cb853d0ab214ec398872f0c3a103c13c839303f608fc7b6919100a215e48dd822100ea1ee401891489143003c12b91470a7a15644508f9f0076084c3d687b910163ab41f9861b07fe09ac876808327fa40f2756d4f321c614f429d861d081e09e41c9823f284a406a450c00f0b2a15b4aca87ab881e186ca9143f7aaf640521d4c3250491095e007832504a104ee39f88c4801f546430d956b0a0a09e400782010ab214ec2fd94f90276189c31288a10ad2090ca9483a9042a1eb43db87b907ee0e9c12b87ab2a2e546430d953d081d1eae1cb85cf0f5619a436186911d5a21c21fbc6252a32186cab585fb081e54f4a8b83f72a6a13a4a5843f780ce19c41e390df102a54ac41483f707e10ea6a8c861b2ad609e47c383a9074e56747b548a18276189400795190c3655ac2ac8f570f5a1ee47a782492a3209e403388a104ae56b2450c3110ada199c31286272a520f1c45086be9e9f15643128f570f5a08fc7a74f57842a3e427a7c6251eae546413c87c329c23d3a7abd519052a56ec8164f4f8c4a56ec7c1413b801e019c2ac85fb0276163c12195290e7e18ac4428817078e502ca8c861b2ad609e412b90148a6f50843d6421d803e01d209dc53b001e546430d94f92ad609e42ac8f930076084c3d6813b0f720874871901b04af0ea41d38220843b1654a94413baa32186cab582790bf6089414a95a71f2600ec109903d0f5a02163e1803b04261ed43b883770a0a0804456808104aa4edc3b6825902d607940628537262204ec09e8758801f4cb42ac95ab06e2084c3da87710ed21eb43dc95290e7e15a4a8c861b2ad609e4100853b0bf6103ca9e95170b9e003c0428257048e56b410e8ef32b664454acd86711e9e133c1f18f5a84af2c9c39f858f2a32085c1128241052a3c2cad38f17118a0c54039804d205102162b4953d2a2e54a439f858f2a32186cab585fb018a0214123831104ae56cc33895a91eae228c28d8831249d56cea9a84e91e7e1bb479c55a98ce21afa12bc0712a7d021639f858f2a32085c11295a8801f1f0c28288ad04b2095c007808506ea1b241fc882f0e3a1a443498538a65b56aca8c861b0bf654a42ac837104261eb43dc87c3265a56e412390151e7a0876a8c82790096087417195b2a65b163c39f862b111620c444287e72ad6546413c8253115a4cb41fc80bd053556aead58250aad735841558b28a65b546410b82252b4e4d9ca9f4f9985563584ae28d6487ef0f2c1fb4f5d8eda037c79e4ef99f3e3be41e18f98800348ec373956b265a3d741c1809f0ab22f7459981eb00e2000469f80c3064a0e4c6cc8d9f273f1d04adb40019666027c2fd82790c360abc6bb87d30fb21f5406287c30f7221fc3d780e504261dd4000882907f60fe41d388ad0442) (q (ReplayFast.packedGroup 6 0x127627f87290bf62f4c5e68ad917ae0ddc0a0869703e6031428c932b10ca21841e5884510de1d8c232849d02ca104425c8bd8914f0c8c9848225114d4b9e9b9935525ce02aaaf4c91f1246155aaf3c9dd13c2155aaf2c9cf13a2155aaf1c2c506155786418922eabbf136425855938c22564ca8555dd976a331c6658f49197d1afe34e81410e521cac42287e70d7d48060f7811724024752aedc6952bb3210444d86bcabaf158c10955d5884a123aac9c6110c3617ec974839319920d841a5835f063e564a974c61125d14c4e0a284808d7f11949898411056a199235dc6bf0e221aeaae9c8ed11d2155aadfd5bf1b8d574659a82a51a815566aac8b30ab9f1b24ae6c6710de51eae3d58512ab97025413555c983a2120aae3c797294157160668f5782823d5aae1c6c702da57063799269a4d20662adfcdc50ce236eaaddc139250956e610b824886671b2419952dfa5be4e6aaa6c6972a9a02aa7abc3a50d3a3d5a1d4c48d0752123aadac13705071cec94742198d8a086414155b39e1653e412543a988461baa000c001081a0ea2a9ac78d10020e22a81c13902b50ea6a818b312a062b6400086110c1e0ea42cd95352a0617a4593874903ea17ec5948b21019a3d3c59a8519091e0c644328861212a2274414832107f654f459155ab83de2ecc33887172649540e1d495352b560004308859b0bd2540cab595ad8d0e15b2ad5c0010c2235041528d6caa0700041d4859b0c2254d4aac81f32ad2183c2fd950710ca218443688451052201cad582a5018635841fd807122220e8c9aa8d651a8e4c8c247868b2a0556ae69983191175569e190943eab3b35841528d34ab0f3594abdc07105f155ae6a182a51add55a65e582a517a155666b49553854a34f2a09d4130d7154f69aa83c3015554de34b93a0aa6b00041d4859b0c2214ec391872b064a460c12882490396015c11e830b05aa540aa8bd5071b46463463755078e821462a81c5e90ad947966c18d5d099605ac8f28512a9f7009400f80d88753000430883a92833506458354f385822c32a1fc2c1229550ae2068cda9e13052c18743a980020d84666840d06be31144c0897d0c3e331c8c6834b01ef181c65e400180020ea45ee4001875203dc00085cd176a0c941c9834b06c20d7c784542182821192a05cd9b062e35329d7d28d26a94da6033824aa3cf479c9015331844a0922996c1ef03d62c6294bc7411a511eae8c5949e875303dc3d58393064a03dc3d58393075217ec7e9861b1666367c6bb81eb0a0a0314ab4524f86963ab616682e08f5703dc1d487ab0e461cac6cc8b331b3e07bc038874126aa0c9428c8d4f230621840e581f70fe20c2c63682b506c236849c5834b1ab50ea600085fb07523ab27d3c5952a0d3ab62e68fa71d5a332a3d5d2e91fa50ea607b83a92b7a1eaa1d4c0f70002159c2e695bd07513ab62ca873f0c56221440b83c88753493c2fd8ead042e0ea2927c7230bf60c8c1249183044a0784814923b96620aa469e52258f22228c0554ead82762c8c6a681eb205103de07b8ead199146ce3bc80e4a323072425a4f57a52e0fea327c3190626382a2dac1391ead03de7568d6b0002159c2ac8b33054a34fc5ee861b1aee17ec89a80f685f304e4888916902c103de6b58d9f06321d0c062850503e20dcc4eb89d31a9e1a5c09b92cd0f121f94414886f0ec60be41fd83f90b6a0cbc07b864f074e0a0a8a4c4cd2a613ab6756950aa03707bc7ae4eadaa523ab4a8c80010e8e17342fd85950c56221444e91492b4e3e6618a80aa9e2b04dc18b8f1501553ab629d901b2a32186ca7c8ead000217c430d85cd0bf62c9ca9495170e7e16543158885111622744188f9923225564ad49323090a54d28c8c567062256ec124515190921e44232815f0822043c22e51498ace44d6112832104913ab600085cd0ace44d43a385fb1d5a45246cd8bdb0b2a07b4a9b5149a1be552c5ef4ead86223ab412451358bf635a45e881ef1eba16546b651118272410a80dd01b2a1543b609b94d2a1c70ad4a6950df8b2a07d47ae50478e824dca821c3a520831a5423350338e8a1462817c13702b940b60f1922b02b940a62ca8f5ca0373e6c000901b0ace092c1288d9f16660c445ee82251a9e4da43f487912599406e00085672b553ffe0e183fa9f3f46cc79b413b8b2a04ea7cdd5191f0b2ccc7bad4fb1ad53dce1e18fee9edf448c0a64f6d8d2e0c5c35e4f5d8e8a540c28c4f5b8e7a4a127abc749251d3d3e345856c9e9704dc9424f498632552a78dc697026e44d278ad13102c13c3e247848d26ba15b2756cead244a2f7c1128f049df3123c211848c9deb34cc18c8bca9d5b0c6478746e788c212322d5c27b284a444445643f78af20eca042c27b1159003e0b091310d710006373923b0002021430d800f0e461cac5998d3f054a35ac5ee807107ee0c941c991831b32072c2d582431b3e0c349aa8d4e8b57003c1fb861b0e462ccc69f82a51ad614ec39585ab0492460c02b81cb1ffd16ae15283ff864a35aa1fbc00f16661c8c30d8d3f054a35ac5ee807101860fcc2ac872b07ee0dc46cf82130f5a202c20083ff064a0e4c8c18d9903961d041f895b72b06375c7a543f797ba01c479e4257a6624d9a042c53d0a76187413c86e72476000400785590bf61cac5998d770a0a0314042858f0ad2) (ReplayFast.packedGroup 6 0x21bc9b394d302ce08628f2d4bd0905475e0cb840d23ad478609b86972825475e0cb83930f7a0c947e95169a2d24de28eac5eb261946160a595e2a1c75804190897e9eeb0c2c18481470471357e42293789ab345246324d57ab1a1e82661c72908461bac258858307ae461224dd5d50901065e3de81972ab227445d9849b12433d24593449d83de541c8eb91d489371ef40cb89d117661274aac81ef2832541c432889d09364f0449091d5054a351a24dc7bd176655640f787eb1eea183cace950710c21d042fd932b0796031427f80010e521cacb008cc3063234cc4dd837923b6578c09881d102961d8c6b292d10822126caf84cc38f7a2eccaac87eb1eea0004a9d872b2c0207bca838865113a1ca44dd91db2bc60b140a58d6525a2526420895f4976755a456c49d1aba235b224ec3110f7a065caac94190fd6000424e8b3311da23a459391db06422c8c09b869713a22cac09b81ef2a0e564c4328b2d0fce438cafd49d18e8207bc9008bb315ea0dac59b449d8f7a065caac874103de0c443f585fb1eea183cace80c52a0e2194430889d10520fec24e8921054a54f46a3492183de541c432878d259a34ba48ec7e7137226ec6a391db026e1afca698d6511970ad4afd449d8f7a0c84a0c41f798c20a9462d41978fd61c8c0cb8ccb13be276c59a8d9b03e60c948c181f718de0d2c1b08d5d1b46181ca8b43f98fee0cd20cbc7eb0f7a000439185fb0e56065c6cc8b311a7a273c4e88bdb198e183c0f5837923b635d428283252306072c0fb8c6b06960d846ac8d9d02d61cdc36495e31a9a04dc34b944e832f1fac3918741032e460c0f081f707f224744908ba106960d845e7956d17c10fe60cb8723230607dc0f0874109fe1fac3de872b07f22ccc5908af50c1e0de41a5836116522c9459b80cd02d61b2426692032272218409b92f916450fe60cb8723230607dc0e581e10fd6000424e831707f231744d589af06960d846a28cc31aa50fe63a083f90e5658041858d5706960b148ed83951196253c4da8cc38c0e541a24ec7eb0e821c8c8c181e103ee0fe40e580010e561274661894f129a476ca838865113a4754af18c5c99871fac3a08723230607840fb83f9039613fc3de80011986355c1a583611abe350c6a9837502d6030c09b91e12a0d355e395960106160d8416289e523b5330e3f587410e46460c0f081f707f2072c00084cd24062194430889d0fe2330c1a591d5135e355a8eac74125cd355e6a289ab0c0d330e395960106160ad49c5834b136a0b148ed449d8e46460c0fb849c87f3274c4eb956f18d9065e1af819707f20c9424ecc4506961fac24e89c186c2333224ec74103de1334901897d197a260430343f98e8213fc3f587bd00021ca43918bdd15b22f2c48f892317422ed430781f30186476c1918bd3093a10941fc8861231a480c5f084bb13810fe61bc85fb0e5620a494083f907461d8c0988482938319fc2f5870c832f0d7c3918197230607844e08bdf1b06366c6378117069647924e0c723032e460c0f089c117b635fc635811706960d846ac8d9d02d61b2439b94a3138b133cae049c1832e1fac3a089c1123a24845ea8ba123aa0d2c1b08bcf0c0e2f824e0c383138231949ec834b18e2317c338932493831d043919183039607843f5872b1382132c08b91d523d256444328863037e05ac18b878d0f2e056c0ce80df16462c94160830a938327044e2834b06c2355cacb8d84832f0c941888ccb188a331c3a081e9176a330c26591d5022e4b249008863037e04dc3cb819701be0c7c591560f8d2a4e82b06c54f0c39582e1de86eaac1319fc386560783de1a5c39f84cd2406219444e95f2ac0b16e42fc53258d924c92b01c68925555806104820d061156460f1920310ca218c3c68797107f56440ae4445a6f2111441f8842abff22ac37948b98a06488c363884f117157ce2ca86bcaa93133ca91d38b02d64c0aa8fd1771acd53562bd859c8fd71fac3de861f1fa656f4a8c47eb8f7a548c39f87230c3e3f4ca8c95490e5648ec0f7851910c21fc43f594d50646460c0e581f7061657cc15a951906c20d2ca8f938b2bd91fae0f7873f0a32219444e861f1fa6546418b869726aa019c3f58217064a4b8c35e54ab8c2e52aaaf9cc5b05522bd2af7c16b0f4957b669895b185522c92ac9c1f50e920c5428c86bf10c955ee0f5957aa5d31214af647bd8c224ba43de8b32a6af1cdc33886b88f7b18449748bdd0c224ba43de8d9e93b30c4418c83931ad51ef630d861125d235dc06280012b2609e42fd807113b2353c18b8697026e4b343c487e510520bec1fd94250f7a1f5cabf82ae93b318444ea89d9236a1cac9ab51ff8996045c2898fcba3fe056a7e4cfcb0c4a3f22898d131295d54a626b912ca5d34ba4a9f92e92a521cfc2ca80010c321854af795930e564d5c9e095b0abb7576c88852e9a5d256f4ac95547890a551a9abc3212be51afe44e86bf0cce4d5a89bc067226d57f610b88a30f224da40b043f98e5217ec0e0816502da0fe45ec83cb085a12e2af9c2252be557ee394872b084a1a0c33255f98b2a3e624e4c3a1073a272437589b0abef010c09755f58cce1992af9c2c5061157c625c8d66abdf574c15589b91376155aaf6c425029311fc23d8149077957ae1d0839d08f54f06a0f93c0a61308341d086630aad))) (q (ReplayFast.packedGroup 6 0xa94493563f8e861cfc5b85637921e0a9c47d56079d3a57d4b1b8b7115f22d3cb038b74ac7b0a946d5558d854e2ce2912c00101720c942c792252b1958ee39b8e56a44b3bb4188800106420da474e8f4b9e960aa41528e57244a37e2b1cc74100e24a440e195b6ab1b0c94ac68e9cac6f58d41539149160158d65a682a7173558ce13d948eac630fb4a535225a59a1cdc912562f86a236c27a5ceed2c5e370c6d5874300e23d2ab17c2ab0e7e44cc6d2558d9dda0c44000832106d257d4b168b7116aa5634b15562d854e1cfc57c8b4f16ea04ec055827b11361fc4952835116b557d659e8b49167257d4b15c6972a5918de31b8730ac4f58ac5c5cb8b1685393e7279626ac5758b415482a51c89393e72782ab2c5558b66de82ab1bb5589eb138b9297172dac1538b8aac530a945f651c3a3862bbab12cde3054a39428e1cc17054a2fc2727ce4f054a3782776d6251dda39541528de69ddb3bb48e15625ac4a2e6274ed6291d3a2b841538adaac570aa46e05629982a2bb41528beeac4f2d1c1538b6eac4b3bb45b956238202115a5c4cb971712438c5b754858c925212b04c7290e465822b10c3512b2209dc00e95c0974b2e9c18a8ba497eb301418a8bf4ac3f232c18a8928ac3b29b41898a2aaae70514ab952df899a4b7ab0dc2770b861cbab0cc30b047e0c3ab0bc48f21291cbe397861d0b0a0922748ce91078d585601e8fbcac271d0c1c456119bf2383464091491c0d583e1538be2ac1b1d043a18e4eabb31a54aec9378aa5b1d0ca9655f5854e07b40f38ba2a78b2ffc18a8c148c9f193c9e255518e865542af8c05f2829574e0fa95d2abdf393c7f48e06aba707a40f78ba6aba352dc9b755c78a06583aae0c5c304dd56762b494d4ab27160c1dc5591849609441909414ab1b079c0f68baf054e2e8aac5c0632979126e395848309360e84a554e4d9926130472642cba96e0b2a989d5eb2625561e24695738e56120c24d83a123b555be13b835704dd55b660981e3191955ae00e826ea7b319649ec536d891e1234395849b26da15b48ed553d841609daa9bc1e92b1554d628d8fbe8e63159ca6a472f8e621ca4397872329b6535429e861caa531fc419846858d0a4c32a92c5492c19505639887290e5e1c8ca0a55178b2a433aa2ec695074a0fec4168829108a2184a2e9540a9a7023c04681dea947004c00a80d8a8ab01741de4fff8d2a0e947ff8466a83f170c1355419812e077aa0ad1c50479504ea9b87fca6db4db424653d9a612116a9bdc025025d4dd618b8f8494b7082c1068a5b2ae628ba9b4c4df09614cee2c79368a6530c64871532586324802881d10327354b9e3c492cc927713fca92893aa2bb4e2c266915ca59313040b69138a3d3137c9c651e1899a4dd49bd449d864a12728ebc5c304d1475600e80d32515461602a814c9f0b1cdc0f181170ce2478224dc49b09053c2e18b83191bf1276608b91e8923b0c5c24e48cb92660c5c50a47eb91ea0c5c46f47bd84160824106933a8d7f160c785442d874a10b428c44458996045c0f580710a2647fc43181bf2b8d10b69949280832f10b4332400180021fac5ee840d032d08660f388bb289a4d5a000c19700021fac2068d9e8003065c000840d0fd61ef41af8f8483ef151c2a6861c8003065c3f587bd00021cac8eb844503ee0c4418c89d9283e580469989bb18c2183c1bc91db03c635849ec95e30a0a0334098814b0f423594422911083ef4b9c3de81f7043218e4b0142198f7a506400093250e6e24740f187370712200444e88450ffa4b24322860f0f7a17ec8c286bf054a239c4758b291646141406686971f324e8435c855d04311afe3f38d2f026e1afca6988cb1a71461696486830aaa154c000872b06420b148a595e3299204c4208928526f2461248ec1e30c1e34cc4dc89bb1ac22c9c1bc91db019a4f643078d610a0a26ec4dc91db23aa24746a381370f414f660b2816d2a52359a8eac321058a452cac3518580e22cb2871c1390d2a07b43a188bb250a2004422889d28a911168eb87bd00021ca439592e70c1e111487183110632507cb008d33137631846b091db06f203340f185050d020b14af1914b0cca04c46b2841106aa4de46aa95ef1095438e22291d725ce183c3de932b03ee045c87191850e864b2434091d5097620fe0f1883f07114b26306860b0f7a0004ae993d9054a26928c2c1e31a6635846a38379019a141409b815d0f121d8c0b583551aa9438e3de941906421cac871932b0002078c08b91850e864f64af1813125914f66306860b0f7a0004ae991db054a26a28c2c7290e5626ec8ed86812bc60b14098814b0cca05746b2841122d111160cb91d725ce1ef400087290bf61cac8c283110632507c69989b9137631846b18d6f06f2476c08b84cf0ce21cdcaf181d10296359434a88b9088a359c20884d9096946163de91d703ee504c3de91d725ce4614992932b022e4f628c2c72b0f7a438c0f18001264a4cac39b81170ce24804a0a89bb1aca46148ed54138f7a475ca0981f783ee2bd2a09c7bd23ae504a9ecc73703c64f62a09c1e328320c8499287372656045c9ecc671240247846a3532b9ac634dc1528b2aa64b55ac59b52e78fd61ef47c252c9aa6a52ba900c11703da133c45d883f900220143c6879d107d086634b813706f21cdc0f187e50ec6) (q (ReplayFast.packedGroup 6 0x38c2721c1eb1dda21a46fc8e431c9d460626792489c871cdc7214df98e6e46026ecc32106a207ac478872b06320a9463c8db5264a374c45d87fd0fe24e2c6fc82b5021e470a6dfc00106420d440f58eed0bf60aac39f82a9244a56a46d88dbf2822133c08b925a9b7f00042bd8eed0e7e07ac190835105560aa46d88dd90bf648f492d84bb098e36fc66184072c4e36e4886c0710b2a1a5409c910ca4b705aca918199056a1e548a595c72c4d48f6000832106a236c44788eed0af6043c6fc87f50fe221144558e430976131c6df8cc3080e589c8888db8a387452c18596270262140c99f4e438af600049cd85cd1c851cbe00083691d3a1cc49b98b551dda58fc000832106a21cbc5b88b0116922d8c18c88bb269609f2397c72f2c0e2be213ec16b0d920dd42fd872b27164a9415a827d22960c2cb1381310fcb140c34a91b08e5f00042bd8eed06420d44b1f8b550fca37648e182770b72101c39751c38af600041398e43880e586a6fcc72b064258049c592a5056a094c18482e104ee08b434586830b72155a6ecce4f099a4b7c90185cd10c209dc3f892ce8fcb3d845ad473180020d740008eed1d3a2e24398835106d207ac18b8dcb2b5248946ec8df91c324b9c3f287f126ce09ec9524dd99dda1cc400083691d3a2e240f58dcb244a1cdcad483510af60aa46d88e431bb209da881d10325491cc6000836926e60d4474e8b551dda58fc5c4857b1b962dc457c8b5b1c8609dc776963f062e1cc42ca90fe9c8704dc18b82530b8609bc952801d0fea50543c6889d02c24cec0554e2f839614a26fccdcb1b8537662fd83170b9a3e9a6e5c697062e54b42c78137062e55fc9468fe8971337e4ac6457b800202e42bd4b0389ba496a3c7cc132c522baa2bdc00106ba1e3c3078b030af6027c00085fb0e562e2405880b70bde1034b128dcb14c2304c52f8e2f1b8207ac062807101ca1ddc3ba8845105244449408e43074605148e14dcb96062e243c7857b00021034b1285ef016e02c4307860d0e560a944fd8bed13fa372c18c957b1bb20514ad991c3a6da4c4a5c4c00106d21e3c20680010f1e183c3068b030af62dbc5ca8aeb15fe242c4868b9706324c945c080b1016e17bc7a795b32ae62e2287fc137118a57f4055478f800202e43c750fba1f6146c87f478f80020da43c74f4ba8223d2c71e4b5583da078c57c478f800246cc2bd878f16a9438e91282a51bd11e3e04f835d11e23a7405880b7275e0c44190878e9e970a946e9478f9bf204dc0f58f4b00e24b342ca878f0ef20394061957f1b852d56000835d00022c0c8d9857b16aa393a7c2cf8516d12d56478872b16aa48f27c2cb83054e2d025aace9d06420c4416c82db26e658fc1f68b5508be117424284112c4e57642ca90e316e12d569b98f8516aa16545809325170546ce1ae8eec960700041ae8b029c2b1b1c70a4b038af6470c307945d2b0e07cc5818741013e146443387792366019c12851b383e603948d980c5018636e418c8be8991712fc6455587813e2c0c8e1860f28ba0c440f987410a32219c3bc91b300ce561a8d9c1f301ca46cc06280c317d154be0fa8518a8bb51742bd8001016202dc9d78251004650e2a2ec00101720c44ac380012ba6143c8e1860f0c1a15ec2fd872b287253e4011802100aa17bc9b684812a5e5172ac3c0012386143c2bd95910496008c010806300be17bc9b68f9ea6e758d45ba51b38e8214649a88867038646ca8e1c00106ba470a91ed23d26e517ce2f98556a75f50ec39595d126e5470e8e1857b00021cacac3937384a2092402b9414a387000405c91c29bf337e4155963ca38700042bd8b0306d23a749b983210622143c8e18df9055658429b9c3211d3a56348e1c741275e4dca581c00106ba470c000835d1dda18342bd872b16065904b078b0306420c44000835d1dda0da4307809f2b6956bead79202ab6b4c840f7807101ca1de4ada8867270156d672c95b51bf52c0e000835d1dda18342bd872b12262c0cb07c2510492015c91e823c960700041b4835d16e602e41888b0322922e72a39c7410d2a51cab03c2a715ed580e0858436abeb136c386545d96e62cf45b38b6f16d603343a0945c9bf359146fc55f1a8aa120a2bdc00106ba15ea756c3511d5956a6647958b855231ca912ce570552371a5aac1ed2c9657d4153962b16a915ee31d857a97171a5c18a952c8af70004912858f0e5623c47768e9d06d215ec91e958b1e9515ee000873111e215ec912858f0e5648f47768e9d00020da4b25909517161214b2580b92b512e2e7768e9d2c9600042458b8b2c061a54aa88b71167a0d9cb16558b86320c5cb22864e87ef01441fb457b8c764894395857b0002561e478923dac0202c405b95d08af74894b23848f0af63bb474e960f1c9e3a74776809f2c7248f22bdc48d0af6166c3079587048e451c01f94f900ea008c0109572ab0f183c104958b2be2561a91ec57b0b1e00047768e4f247a1672ac6cb4f2b1a2d5291ec7290e4602e491e9606ac8f489431d9646a7eb59249fa964b86320c5c5a7564996e62bbc1898b56ac8f3bb474e90952c1f193cb078317169e59161548da4ac8707ccabb55458e865512912c63b244956a67c2874303da584ca9688010d2e22745a895a916b1590653682a514113e165a78b7516d23e1457c49279266) (ReplayFast.packedGroup 6 0x7a491c56cb85aa452ab64c57f0771449e26d9126830306140c05305a60a1bcab63c2430b494a76379929d2c255b1694e838aad871b5c2ab83dd096d46a69cc803d01e246a210cc31504315b0632a865729955afe2bf93e6a5ff133c97f9180ad7b15a43464181830200ba9b4c3db26d144ce18b9132a53f4a7c1c456bb80825122b5cc1d309715ade2bf8482a4ff061c93f56b589ca12c2894cf6d225243b236bc6d70db6155a9bdc01526f55ace2be869f0aad5ac6a3b8ea4ad5f16ec2de84b0a44b045c91252d9879e4b64b5456ad8f6e500ab55c01f025d5a9e28285012d4d5aa628084ff09a31bb426843cf8a0a14042d683cead4f020c1e8485790ae134ab52c19309a55946280850301e6106a96cc80b10a9096e080802e82df072c23e40898f86022412d816f0eb10af632882bca39f16b41ea4467a0664b642335199899a473a81dc0cd2ca11f2610287c89aaf03bc07680f11aad3c360318f0c9df73bec11e4f73a06240ec1e18f169e333c1c7b98ff89e1b162c1de4ef79e1a3d3477b8f190aca00ec456919904255a8e3518480a66f0d0499b56a18c221434b4ad69505395a7e2a2853d0b454e9e2b293a6a60705ac98192a4ad3b197c32d8732ad371a7c399865f09055a6621e8ff2ad2f51dc3d887d7055d5a56067826cad2746f42bf945500c61432ad2d5a5055d5a462c0823aad1f19543298732ad1b08fc03b568b84824772b44c6c709861bbaaf9c121024e47da90ac0cd24294b7634a95f2a3571d1c42891ab27250e361c681c310021e3499c45f383e20c4c96e92cc8bc7178c2f9524383e2490a909c1f1018a1d1c2ff9212ad0f1a5435e5685a22a20746eb5243a48603a2820c13920814ce60f59338a44f489ca0856838e8a4dfa1efc3df08095a0638d8632a2f70c648bd567f88ee01841df4cddacee337458d82a519fd3e167a58f84ab270ee4ac9967d8b0e1ccab3dd4db0b3959e6b3385a4a0b316041235057a0a6415c3769058acef59dc15582a7161159de66982a9161d59d697882a10c36564ab39d39d005e47dc02b82a0ace3340458e82ab1a5159be10482a2acdb07c4b15566b873e0fc2b2bc1f1071543f62ca86012cae4e52879c1f10e8e49d41c547cb8c020a3c3e5949aa1df43bc87e849321e5526e39f949aaca318249609651051d436e20983a521b5497e2ff873f0b2a18cc442888b108a497a860d0cf087e4302b34c84924bf20c47ff40e383e2497c07154458ad651142fc5667848e59962c0859cacc7151c2ce56619656358cb2fc2ab1b0159762a39454acb7117c22c868308715906b209062acb314ec2a285f8acaf541431956558e521c7c32155738e7e55caac7c4eb2b1d1ea60fa87a8aca7043c8f7565190621f3a3b3c5990b36461a08fc0df0ece01ca08cc11f000a0462b27c2410b49519e2d693b8a1071d140f494669f6303cc07890829ef73ec47bd4e49991a394c2638e48995b39ec74384c71959593669384c718a52d560f58b54ac1b1cfcb0655e38d42578a876c31721d94a0630492809ddf1a9c77755718b1655c224ac5010929032603e80c8a6231414988475f826e1d7aabcc0592af1592e241848c9f9707bc7e54345812e0d140838188ac931ca439584832c8f074425a564588823e2ab01d6031f5959067d6844320d158f6167830ea443161411b47c98b6e1f2445646318e8a4884318522da45a5042815c5ad0b5e40aa41fc117107d58d665f8bb50632332ab16ccbb198e2ed49aa8ccaa3af0d548eb461d8b06100430e562ba45a4912b12c1f52c4958a667e81e718a558960f48c4aac4332fca9d8cc6a8af07b4a2b53af8d12123a916d22d275d4ff604593fcac3f064c77e47678ece083ab0ec55f0ac6435211cc5850471586e2259448ac233f642b29068ac1f42742209092ac0741a4220905eabfb191c33d55d99fe63e8c2208ffcab8f1bac24655b59e4241941e1905aab671a1c34091daab530c9c1678f0897f30c545fc4f979f2e3ef2ac8c6632c054f2604093c8aadb00f477e4bad975a55b2919c7472466491a782c16b25ad37c618b8df099074f047828bde974b2e94641556daba655b22bdc7430af60e32ac6c1ed0632561e34a952c974b0c645d25573a066165490f549b8b2a18ca704d49b1c120c645fe5529891e41828e1c8cb2385548e430816b2a51540614a8246a8bb05b426094a0a89b157c3b654118e8e0e32465d61f0632232a9d7c7470c611ea63d4917aa0f741dc359907aa4531d149144fc7822e3f1a9b6c1f50e9214648be8882a67f48b492252cf8e2e0cda61bc3212c0230da61ac3212c02052c77795e318694a361698044a4d3114c2474badaba607b40f38baca4b7123c213848ca4931b240b59224a47b1b1c0b684c7093d489693486f49907320c1898bb09c13526c7044def98160c4c6f751c3ac3a2512871c6ed2a01383e62183131c1d392e87182ab2449390e33884c9241515eea2686ba84fb000413e857b06a2182c31d86392c4209dc8a3826e9bb305b49a04dbf80a2088a661c5ef04ed284650886071bd91cc61528de48e5f01c40af427d84fa0d9c000427d80020d7400083691d3a1cbc39881eb1dda15ec000832106a236fc87187371bb256a46e18e1902d609f43fa87f70fe22114434879d115637e472791811c7a390c25d84c71c96330c20396272222))))) (q (q (q (ReplayFast.packedGroup 6 0x49ac011801b073a531c03a8f9ea4d712145368933221a29622bbc16b0d920dd439c85ff018a141426792b124d64c143ca85d10fe220a4437866d254a4964a5485770f915ceeb91840eae734cf452e5737a5625cd61a88a30ae674604499520d83e629944dd839f074217342fb83eb14e21334906935b2e4b1b04b92573189ba5c5ab97d22f14b15cb60f589329ea3124c7a856b5873e0e8436996b4ae57139cb8b57238c365c8ab94ca310d8e49fc52e572794ba5c5c4af572589622972b91c39d073e035c2025721874242fc2208fbeae3f02e41f8571d8aa615042a785492bc95c6e48c80230036238c03a80712e323ce421f8efcae330e8479a571782fa4c6ab8ac39d2e27433c79c83c321515c461ce839f0bf617fc2028a74ae1f5c3449b5709873a0e7c06180c52e115c361ce83a1026e04e4b85511f81ae447ab85ca1d0dd62a3ab84ca75223e27d2b83c6c724461cdc33895ff909a57fab82c65f0861189e2ca81ed06321aec31388a48c6b1b2431a570388123c329a5d2a52696568ab80c017002a06a40c456ff89ea1172b7ed317297a0a82254c73309525bdab7dc56b2dc15be6204950cadef5a7421b56f599b60a9467e54a38806528ab79c46908b94a6e94d9280ade31d142ca8e90addf13340f4920eaddb171c1a0826eadd716e42dd8732add304dc18b9358adcf452457956e5931e23941528986adc717d42f28556adc346d42ab85bf22415b7e38f8664adbb2c041528c78adb702c413b56d995ae2ef41558bc4adaf195c21b561dac3a3fec2ad8ff8a00340043599004aa4f35b4a938d9eadab0aac67b425984f616bca59800904b13e962df8fa4a9af1534a6b42bf8c920afab68c0ad26f55a06308827cacdf2c3c18a8b0a99d333f418a8ce8981f3dbc6074fa5a8fe09a404a82a09ed33da40c98fa4a55b4ab4819550783e6541ab15c0010c85544e583807117693c263538f08a9af098489547c58f8a1f54158549d87fa3c32a13c5470a7e1672a0dc3fd07794f0e11282a0a5ab0c5c7d352c386260a9c9165265898e4b52661c015007e4992621cb1f0556340a61dc27b29c1142e28592c297632f7c1b48bb09817151c29f85a29763310ca138c3b2836305c57782ab187e2f7ca4e8bb1099a302c8c688630f2e4f0c04f8cc2a93b0d9c5ef51e9884647a2a1ad2bf0599509e5779427081a30faa13c2ab284d50be155962aa84f305ca0dc35d17bd302e129825d22ce302aa0cc16b06614eee32380f32775504e19d82cca80f090c31b82a0a78752741a88c0aa69b193c61f425b8082096a96bc73f1002200c44e8887243f5a0435e46ef86ee04dc3d2466f8cde1744377519b8e7a05b426392d6a2bf03149385131a48e05ac9a64f6f86ba2f5276fcf0d26453b6e133809528313b5618f8eee9d930aa43008ec58e8a487cb414ec1ac1e3ed275ed5910dd50af607c82bc8a6703e429982bc9d73157c1084eaf8bfe3d5a751cf6f03bd3a6639384829d2b152c2a1859c9907320c9e14e8d8abe4262667c5450a7a16723aec20b2cdd16ce1c087510c221cca2cbc2c3060d0df63a1813922625a1a027d1db0c85001e027820305b2001c76d8ea30ac60df402782031d923ae475785af1d6a5b447478ebd05ca08443d682df0f861f6c76f8259001a525a027c37d009e001c04f82768a5b037c052437d9d463ad49da8e990a5a037c74a859707020df4a028ec5000e3b6c2d68e8f22fe4f1c3d686250f72202c76a94251bae3b041f9950c8b2f0e041be94051d8a001c76d93b51d3216b475a852d05524f1c751452da76a3a641c0837d280a3b140038edb1d4614ae8bf803b01c3544c3da404f9d6a013c75e80e11d1e0df41bf838106f634cc6a396d105ca09a41338eb90a9a457a070c37f285d013e1c08eb5000e3b6c027837d04d20dec2d48ea32a32446a027c0071d6a3abcb6882d91db63a8c8cd8202800f3ad474785971d5e5b440038e950096013c13a8e99286a14b4751404f9d6a3a3c0038e950096165cb688eaf009e3a8c01b82d90a5a080a027c37f07023ad42cb96d11a5e0dec0708d32800f3ad42cb96d106fe0e041bd8007009e32e46998d2f048a038675e83131795013e2cb96d11d5e09d474c8ea32daa00ec76288ad0f86535a003ced5000e09d474c8eb50b2e5b447578ea328ee1eb43e188ad07ca3b12003c00700ce038475a85972da20e041bd8d33284e001c74782171d46092401d83110a56013c5e5957f1a810386747821704060b6412440079d6a165cb688381000e3a6413a8cb8800f3ad47478ed50b2e5b4475780e11d8a22b43e287c3104a1eb4751800710bd165e13993be81c3509c75a8e8f1daa15d4746837d06fe0e041bd94071d5e5b4465c8cd1199e3a8ca0d803b10be1eb43d787c30eba09642d98cd319ba2c24b3b85ed01c2165c67083150e86504cb0956d5a80e3a8c01d94271d1e3ad429580512da63b02295ceaf1d1e5b4429556d387fa5432b68ce8f04f63aba641c383190557160f681f115d5522630495c48f071e0c08d4feb8aca5224afe453781e61104323841e8a5b0204295c5370a5a14ac7f582588a6f084c29b87ad0a621f0c12c45378a6e084ab67c7530c85230eab880d71e19213e26681e924151c4626188c28e1f01c40ad44658e221c3c2098465093e210e4278842ad9b0e0430c8732a473) (ReplayFast.packedGroup 6 0x57a44e681ef0d8e482aa67d717097e0d9c4e6545f95461bac510542f88a2248a9f5c84f241607bc48c53878bfe50ba9a4c73d24854ace1b98379093a27f28f8c3a525013aa655a927f148536fe3a382a70c6529c62ff860114db2a04b9189fc94cb03144814a61953a13b44bb4a5d89ee13d44bd4a5986ba0fa252ad3eb2cad294e3008a849463079c0b68198942b1b1c39e86f293df0e4c1f441d783ae1cca3eec2e50fba0af24ddc7b90f55209624e89f48fbb1f7441287aa92bf0aa4a1244218a061404210493b8046006c03a4933840200ec04192b29247006c01188fd80ea22a2478c03711a122a679b839f216615042a488a90b3a187c7fa803727aa432c2d688d18ac63aa410948a9873a3e7a450c6010bfe2a1c43cd72314111eae2bc8dbe8d970e84318d1f1219913ee3758aac89cb28b43758ab087d321e4538849d13de0de447e80c30f56299447883e9013e13949118a5d0a0213ec530973512be07940b6840701ce4b2c5298775126620a4b9744fb90f229c4272922314ba0fa404f849d0f5629944f788fd2692130450a895e89cb0fa404f87ab14ca23f424e89ef097613949a48a6087d321e453883e914c213bcb358879124629c2272c87909de29c21f4c7ab14ca23f424e89ef127612ec9a4887914e20fa42728a5c87d323f424e87ab11e229940f989ef0c0212ec31888a10a2e21e4a2f855b07d221848c788c10aea468c2d7884d14e223441ca84fb22c2257c36588a8927723f40f9849d13de1eac532860111e259ac2e69228914323f40f987ab14ca1d1424e89ef0c0223c406184bb0a2e517ca6788670ef20f0c07447ab893a27bc47e80c310f229c41bc839d07425cdc3d584fb09ca13bc4af8a5d14c207940b685010812294c450886110521d8c1fd8131074a2964241868f14da1d0449d8a3106b226ea3d5d38714aa21e453885eb11fa488cb35840d14ba027c53081f3097a28544af816d0f554e1e43c8a710bd623f427a92232cd6103452e809f14c207cc50a895f02da13043d5487990f25cd44af5263aa1e22d250ac0b9137521e6931938714da1cdcb949737093a27bc1bc88792e722984b9688bd02d62852b96c505080e294a9c3d2632e520e841cf8a3124fe29740b68a6d0e6e21e424e89ef06f25cdc28088bd142b4e1c3d289332e5a2962499c39d07421bac50a813712655ca61cf83a10d925ca2b9cd73714da1cdc43c849d13de0de41cf83a109fe07a4266920310c221a443993a12e515cde24e89ef0c021824532840914a55cb609c8932a70f12744f780c311f9498e0f1893292df25bc931897a924717dc4dd47d589b6488a24ec7d512464e1cb96835f12960c941c98973093a25dab96c35f12314e1e49187d5136a229c1af894a936b0d7c4ab49238faa5cb449149b1813e4ac2491c35d1245260e282893492474e1c0f297230aa615042a78549137e279428280c51306229c4d895bd2bca463443689b50dde248a4dac39f074205b40b589cd24fe26d2b99c93d24fe24aab96c3610fa95c961ce83a1026e04e4b8dca252bd71bac553538786ba23b27d3c7410a211fae4888595120217fc282839d074242ac1d289070dd623d434b83770b2a1cfc1cf83a10fd6237c7d38f6d2a2e226c43786c10dd212c448b834f12121b3447c50ab873a42aa9bbcad115162b4c4a3910d15614d6e1d0812b08b14cf65688a4f15162afc5698947145a17fc39f837502ea141406286cd03d6559a931d2631595127618b849ca4d7255c375896aa4c7130455f5223873e0e8499e520d86c217e24b7c96f098e133455a496f92e612fc4b748b39166133c2668a929167259c264897290a75c6c4b347d5ae460e7c1d08a530faa1ca43088a651376214c2588a5d2446257c90683f10b9a17dc53887390d8e131c45986f4a41b1f5439488532446257c47e861113764834530836914e2027c0f2973ea41b0e841cf84b114ba05b40f28a650e8a130490188630f2e483404f949ea41b0e7c90683f0a4470e841cf87d50e52214c2588a5d11fa26ec05c836d07e229c42e6922314c207cc9ad522390a61f54308839f14ca23f44dd80b907e217341b68a710e465c8c52993852e4a49ac52a485391fa1f54308872b2e76136452e84ef14e213c44af816d09d22954b9688532446296428d95ea90a7214c3cf973290f30e741d086970d2a28543758a588fab4ddc30f88fd2e46294c13c839f081a29840f992632e7a0fc404f89bb0172257c3ea8a71270e133443187972e6d1f561cf83a10dc61f5426097388fab07cc28988670ef24b4c86882af0bae1f5443c573d8bde26eab93c12b08b94e1e8c693872e4d498e1f592632e6b0d9c4dd5263a6ee26ec4af840d14c20fb41b48a7124c6459cb9a5377ae46294c47e8a6513765cec9bb85cd0bee0fac538973d2e4b23f4011801b2e4a257cb9880751266297403884c31e715c9653287392e46294c1cf83a1099e22cc37a93352e4922ce2ff88fd0046006c45a88b31062221ca54862b078601d479c5377ae76141c53289bb2e46294c2ff85050702154c2a7839f2e820fc426c84f109de148452e895f14e205b4363873906a209dc51886e104a60dd439983370d1e4ddaba0c9bb2e820da453857438d12115aba0c8fd137602e4b9d809f2e5a5cfeb918a5304f25cd44af8a6511fa0e542bb973d94aa)) (q (ReplayFast.packedGroup 6 0x153c2a4839d07421a5434b89390dd624a23f2c1f3240d1e06363884e885b13348f141998c1210b2035c467256629c42ca8870805301ac0cc8ac7005225cc0958acb0e6e0e8427b935b08ba199c301477f8ea6472a301cac708ce2504b92839d0742243424681eb00e21bac00783171449119e1ce83a10d2a1a5cb8d41998052008c00d80751152121430184671232238c4b58199080e258a233c023003601d44548485081a13b4233464b880e24d2301c023003601d445484850052103421d8a6108ce25da2b8c913150e030c43c4467ae62119c2b845938eea03922b8c367080e26fa27dc5952265119e011801b00ea531c17cc39d07420be41d883a508ce138c2b88071122213ec4894571873a0e844a2894309f71654a8b849321b9138e1ce83a11e8e124c7a1446792122ae449e910d15750ec62a985410a9e15241d08939155a241c5558aa300e216547a8951685f3154c2a0854f0a920e7c17c83a512722ab44838aab00e216547a642f9873a0e7c851419980e207ac17c8311063227ba0b8c40d15a100a603580291596245c2068407124612149bb402980d600a44a08ac7121a5c9409f817114e22b0c2048a810c1227f424e831900e255fa0b9c3192b4505c639b81e32e4a4acc1ce839f074205c455a84df263612c40b281d10e4e1b0424187e5154d05c639b81e32e4a4acc1ce83a10a021b1c0b681c72ace21cc51286952bd504fe06280c314d900a6491839f090a00a40b884e907e2101c20685cd14b2079c09f8173270e2b344a19329155505ce46f89132652241a0b8c09f090a10342038a59027e05c40b993291286457c46f41739226457c5664171920e457c555413f926a29e49948a868053062c014801b017615042a7813f081a17e209fc39f09d20fc2077c39f07425cca035c0ef0b2601ac4a9813f02e20fa40b9835d139905ce266873b03d2480c43187970742137c22e931b021e05940cc4171899a1cec0f4920310c61e5c1cf83a122920c6455d927f09be292cb29845c827f133439d81e9240621b440388631126218442683950d8e05b48d081710222045409f83e906e6452495791e10dea0c6446b81730192036cb42413f82da133439d8383093a0d7409f88ec85170e741d08a190dd629e20b9c1e9240621b427f839d074244e4377813909f628aa0b8c4cd0e7607a490188630f2e517209fc1e9240621b427f89a906f2030c89c86ef02722722077c59300d6133439d81e92406218c3cb8861109a254c21d813f127a1b1c0b691a1093e51744a2873b03d2478401c808301dd04fe1cf83a124fe137c495845d02d6043c0cc40ef918e133439d81e92406218c449818b072a03cc08d93eb0dea455c3bf87810cd216b441a85390eb221ec20e8693027e0ec4233915a80d7254c1d0806b02e22462035c953074201ac0b8897680d701ac3c688652ac101ae2c98953073a0e8403586eb01de05c4287896b02724d64033848d115103be18c83e906be0d744a7406b80d60c5c4da91c280d707bc39d83a101de117425d920310ca227403596e909ee255a077c10f0256057409b895680d707bc39d84ff072a0e843f3806b01de05cc09b869721da3db49b3815d0d72081c078855d0aea012c0878035228a11743bf84bb0f721f6c29c92032966138c4308603274105ce1d0895702e304ac27b845c81df192c33486b880d71f9c0f783a100d6057409b895702563eea035c1ef0e7613fc21d83950742043c01a845d0976480c430886d051603bc08e877f0fb605c4527817502e6138c467806b0eb1138e34b90ed057e1ae20b8c395073e0e8493f84e312b623244ab817128da4d9a145c84d097600d421d839f07424844527927f09c6256c935895727421af487686ef26ce0a2c2b880f10092088408e87850f81293e1ce83a114423db41e190a48b272ac452e839f0742164c0b6816b157e49fc5274593928e07bc5698741156212ec9018865113a1f9c3c6895308760e741d092c9021e04448e8942f08c21bac516831721da5ba47b68593147e19241e1867b214a5254447542f8a1e1232964c1ef0e8212ec8f34ab1928e139456981ef12a6143c1ce83a108ae1174087956110ca1e340ae83172b8e28b2272c39d074204e409b84e492a7199c4a9894715a62ac4ab08865113a28fc18c91f586be0fa2558c95315a6251c333897b285e1d040f784ff073a0e848fa849d141a0de4a4c88a3147e0c5c51686eb156204e4ab08861299e4b240618916a99f0de455f931b02ca245c0618762a93321a4ab04a3f8e820e741d08a3ea3eb1d040f7839d07420c64aad8a3f8d7252644b7c69709c9254e333873b299e50bc4a9849d12de28fc48c926b06321ae445188692a5d28fe1cf83a1229213349f583190d821b1c258893c92df0e7c1d08977099a4fac36086c709622aea4a9d4cf285e199c287839f0742254c258896f147e0fa4ae991f510c621b444988072cd6285455d566b9176285418c893c947f199c51f55e98b2a28a24a9c6670a1e1b044a9931b12de4faa935c39d07421a5434b926a92a71ca436087270e7613fc1ce839f074205940e881d309061014af484cd123225dc4a9896b12c607bc1bc81390d2a513aaf4c6c10cce4faaa27c609289d28fe1cf83a127d61b0436486c709620d2c51f54cf8cce13dca6783672e2e154c2a0854f0a92) (q (ReplayFast.packedGroup 6 0x5a0c3009204874f0e741d086eb005212244914395873a0e841ca86eb0c950e5609f8375051605c44bd83a7145a0e545659731157e0f34194840d267a245a1e6c501119e5c8c2058a0d15a219ac39f88bd0f26251c27283172672245a1cac28b145a05c44bd83a7027e233c0148a9f06ea13fc3a086b9157e05d425e8fa710c2213443784a1093e0e54545972307990e5620a85b1097a3e9c432889d11b20e541ce86090bfe18141fa8a0d15a2127418a89e5147e17bc339916121591ae614581712e5625ea335c6090c022a2c2058ad08a930c5440443cd879a28321d3c39f07421b043668ed1157d05c6014828b027e05ac1d38a9f02e22b2c4ec8946879b18243008a8b08122b420b8c13f05160e9c2a483cd0e7e05c22a4c39f07421b0436695df157d0f3614583a7079a101c54543cd85160e9c0b8828b074e245c282813f05160e9c46783750bfe05ac0f280c5236213944a343a783160dd409f8029073a0e7c1d086c90e6e0e9c25d88b3098e133c2068a9109c6240c54d931b0962101c0e881d30e4e29d4b8497110906141443995e1151d0e9e1d38029126e0e9c271813f0e6e1b240b583750052078cb8683cd13ea152453a866b0186240a335d139080e2a4a2a4c505289d0f36014970d03c604fcb91849d14ea05cc282880514ca071a1d3c13f0e6e1b240c585530a8200a4145868d065200b42a7801b074219c4379884f116222ac45b889d0fe2201c9c582b521a604bc77183a706de0decb8e84d90eaa1b841c983110d72580c34780010e650e9e01680290316006c097835d07d2568c18882e085175ad41ba813f00520be42a485010d9a05d414583cd081a0e9c271890315360794062873f0bfe5c3c8d843a785f2152414583750d9a0f3420684ef0dc613140c58029005a006c1d3812f022e3efa1e6c3cd0c9700a4011801b091623f21e6c2f906ea1524366828b081a531c27781750a021b8c09f802300360e741d086eb00ea0e9c335864b079a238a41fc13f0052240c54d8a1d09f71cfc27d466b8046006c03a837511da192e06281eb00e213cc514862b826e0c5c98092cc89e7165479d43cd873e17dcb8f43a7a98e140409f8029072a24dc4a18879118e237c39f85ff0e3a03142ca882f110e42ac43892590c560e9c339866b079a4582145c2f90c96101c09f802912c62404279840d091624d454284610e7e1654899828a8c97152417c813f0052192c53a84c509de103454294c72a2d192e20382f88ae31d0c18c883e89c704fc014839d0742138a2a4c13f0a922ae439f82f9073a0e842038909298e29f42ca90ab074a2a8c3758a21226624f22a4c40d05f113e639584828827104ca1044e38d2a1a5cb8544e18bfe182450243b1873a0e8434a869728bd0be6014848f124504fe491813f02df00a4247413f881a00a454e85530a8204fc3468ad302de2aecb988977099e1364016801b21a604bcb90416f827e2b4c2a9854100521a3454e8023098625140b790d32e4245348a9891282df008c00d851b11f904fe2038a8709de1f54a638acd1142008c00d839d074204fc03a8a2b0dd60be209fc9450046006c489807500e23ce448981eb018a04dc1bb87d5157600a454e84c512ee0d6c52581752622124cb8c4029827e2784014816f06ca0fa20b7c13f128a244c0f5816f150e5c8c50482a507622b1c2058acd248a01c420cc8050ef621421d8c13f02de15c41d8416f827e244c062816f07622b1a0b7c13f1226251401484e11576008c00d839d073e1d34275816f155a01d403883a509c63d021d8c373070604fc4a2802909c22aec1ce83a10e9254ec8e186eb09f22ab46ec8976875b0eb420c91b6827f0ec409f80290c96152447a890c923720d49d448f5aac2219444e839d07421bac3a088f5026e0c5c483810f0d2e1ae433396fe91eb01c447a490d80520ec409f839d0742192c375890d0a924d5420488f50e820e7c50c84f50bd60fc4062809f2b6d152601483b1027e0e741d0864b0dd6237c43c891b0a92163cb218361238515261d8813f073a0e8432586eb121a008c00d80751252219c3bc88df03e6152449c9723047a0e74ada824f064a249a49cc8df00521d2c1cf893509ea17ac06283f1013e254c0734929aac2541c46f490d92de253c1ce83a10c961bac1d8813f0706470c1ce83a10dd61d04a978865113a1aec333845d021e243449495f9128524360fa839d07421bac3a09543026204dc24195e90d1e551235dc6b90d761a5caf4490783de550a325c3b100520e8424684f52e850ec6206854f0a92192c01485410aa61d34275816f12722aac2ca893b00521d34275816f298e13841cf8907076201c47a6416f873a0e84242816f0a5104fe3258029154e25041ce83a10dd6289418b813709c22ad448681eb25ce243409f850125661d8c0ba83551485254eb4086428c97118401486890c9600a41d084f5091a115a325c46112a600a4275864a92a700a409c896b12a626a618c957e92d700a44b587890f22228c42090410d2a254c3a18319194125ae014868902720e844b5896f295e043cb7f496f92a600a24b5c31912a70d841f444e189c2488a27cc4f907421a24b93464ba446008c00d840d00ea531c17c864a929f13d401448d78e7e43f2467c39d07421a544b748c9873e0e8443793a10d8e3aa243cc5530a82) (ReplayFast.packedGroup 6 0x66c37a9157010253848a187c70d36004410d82fa82bb154c4f584cd032627ec20389f122be23ba0acc55313d6079c45d88010f1a0572064c55313d6079c45d87fd0fe24e2c0b588050f3a20043c688070e8e0dcc466820d03fe0824170854f021e27ec0ca840713e2249428285ff27421a3c18489e7056e04dc1798159038e3f3401b80c88c07154c4f589250632281a0b9c17306ce25420b9ca0106d2282c333855313d61d1c0f3817313f205b426386c70b62570c98288b5116e00e404f87fb100e46849578083055654f41a885cd13d2440c05291af115905ce2a989eb14020da450586670e8e150c2a5841513d21b240b986f3116e201cad18311130e1674a1d4173882a27a4364855313d6079c3a38373099a27ec20389f1140e14142ff817313ce1a5c18a886f0ffa22ea0b9c55313d60dcc10682091e1227dc34a886f0ffa05cc49245b1898e28522d0c09f2a79154e1ae89a48a9f07a4266886d254d10560c384148a93185415145418e86490a279c31f2395139e0f1938b099a1fdc43492a687f70e94414884107f61c6caa0402980524e02272c7410155138e2c08243238d138623492f0894345348a3805500a6453a24ec6390c7e5a3a233c4c5099e132c73f4415841a082c36f834887eb079c0f288fa87d3052c353958326450f3668883b1adaa2c4a1d0d4ad07090e7e3a28906873b0f0c84743958e921ea21adc271266d0be612185a0851718f4ada41c58a360fc20b8c405081d05be03a95b4827f136437040238c02008a077c225048d01ae4289287118100b63f687ae8053442c4284023842e0a3a00dc2f902de01ac0148023003600b449b892b01de0d6c277840d1232531c26280752e2900b60b784ef081a192c011801b00ea0e741d086eb02de1f5409f8029005a531c41f81c506b604bc0b8811705162ae448884c500e23bfa145c5951f810716035813f149223e403884f282e300b400d812f10a505be1ca816f159604fc1ce83a10c961034375894715a228b427d891682df0a2c03581c5082a133c2718171038a10341d8816f00d604fc1ce83a11572192c2ff86eb01de4b545104171827e05bc28287370d8e154c2a080290d1a0a2c33881c5098612841d89689115612740b883f510de1a5c1cf90f707d213821cfc13f0aa61504014868d051619c40e284c307620fac87d41c587620a2c09f86710e6e0e540b785050aa61504014868d00d60e741cf83a114864acc233927f156a130cb4483cd115623241fa81c507d643c21d8c395051601ac1cf83a1082a130c75484150516130c37484cf027e19c439b816f0a0a154c2a080290d1a01ac20694c709c60ec455c85ff0b2a3ba443844e3873e0e8493f973112b51056145813f0ce210542a9854100521a34011801b00ea434c28d88a889c304fc1cf83a1081a146ca6395e921dd1286772851b1dcd12761ce90a70a36438220ac28b027e19c439b839502de1414035839f0742290c959846724fe2ad436386f3116222ac44e88c926ae18244fe849d063225021f4c39d07421bac014848a879b43841f590e4872b143c17c416f851604fc1ca816f0ce22a2c1e68aca82df0e542a9854100521a340b790cc879b5c8c09f8a0d0812245c56883a78b2a3b221cac28b0aa61504014868d00d604fc1cf83a1081a101c54294c7151628d42ca867124fe43e453e851b21dd0a2e035813f00520e7c1d084e314722a7c93f8737152214043638395051629d4b91840913ea240c54d82a90c02165488e428b827e00a454f873707420e7c0358a3924fe2a44363828b00520e541d0839f00d628e493f8a910a02138c09f840d1536240c2ff8595223a0aac1548824851700a40358a3905160d4c4b3428b80520e841cf806b147249fc5488501027e2a7c39b8a93097e3e9c43086c709c60e54437884d0316468427e828a872b0dcc1bc8824851700a41d0839f00d628e493f8a91097e0e741fa90a8838b0e7c85a4171873e43ac28d90e880d701ac014839d0742192c20686eb02e220fc49b4171851601ac0b884f1073a0e8432586eb081a154c2a783292e621b84283813f072a1cdc36483750ce20e9c24e83e906f61d5420394c70fd61384a9287330d1e07141888392838b1aec451889b0f2221bc0e2933913050e9e364838311960e9c0f881ed11bd0e9e338873707124a7440084c3113a0ec49ab4171827e0e5439b81710052259c93583a707d2246418c81ed2ab64d5a1d3c029005a006c09781710052259c2a9854105161a3409f83a112320e9c4ab83171d820c944a543a782e2154c2a0802905161a344b386cb073a0e84375848a80d701ac0b8813f072a25cc01489670ce222cc36493ea80d70e5401483cd2e2e0e9c5498ab5098601aa1d3c3cd2e2e0e5409f802909422a4425f83a7143a10548fa44a1827e0e5439b86c90ce2132425043cd897604fc1ca87370d920dd401483a709ca138c5498a1d09fe0f32272c4bb09ce04fc1ca84e500d513862708a5313e5139625d86c90ce21cdc250d2630de5105618a953080d70e5409f86710e6e1b241ce8467156a14040ba841524aa01ac5618409150212841fa8603214d128639b86c906ea21bc45595ce80d719c439b806a882b19c439b86c92bfd104e20988430e210f361e68a752a1e2014439860913ea152424e43cdae4610244fa89031536)))) (q (q (ReplayFast.packedGroup 6 0x25a64878ac112de25a4567896d26da298a4b6c36513a925a626691e312ed243e4b4840d150625b4487896f92de180a487cacf12ea25cc55b8415148a1b240b5890f12ef25bc531490f921e25d40f280270c1214141bc820d04121cf41a488050ffa4fdc43781310d1e118c1878a2692e7243c4ba81e50d8e131c4b78a6323364a8404f85cd2a7a27524b7c35d13a925b6206836913a925ae01382792dc925a61b3840d13a9259e2b385f880c30184a5c496591ea06da4b1c179036d258604d85c904d5256e2038d0492af03540174955862a584a4a8c16d24225684ad1494f83e64822070c0df006e03848bf47c58f8a538220fc0f3083d252e6398c7d190a522464449478d8e12fc4378861254d164e062813900e20fec2c9494589ae121429481cb2685250e0f5807112834874a4d42f98b020be249ec5832cf9006e00d96e09277006cb7d493980365b8a2f1c01b0bc524de00d931c926b006ca6b425b8036096a495c01b2d851b5e00d86d69253006cb59404f8036013a0c0c01b0301249e00d967282f3006c0bc476780361d9a492c01b2be5248e00d92829233006cad94917803630da489c01b1869244600d95d0921b006ca55490980365322482c01b25f5240e00d93969203006c9b74177803605da47ec01b22f123e600d91b491eb006c97048ef803647ea476c01b23b5238e00d912a91bf006c8c348d9803644220a2c01b028900be00d802e8aaf006c2ab48d58b2a4e52467c65f094610e2466c6ed0bad1dce14a827700011dbe88086ed0ede1dcc440887f0cf614d45dc48cba2b6175c85d86ed216923261ac836d12b1231e01e88b98c924e9a45bc35d11f522ce1b089e283af0e9494d41d583aa075a3dec1e90f791ebe29f87ae91630aac87948a98e7a595a450c6011b7d222639f92dc90f30aac90942cb8aaa0b2a374c4250dd11b3634f86cc90e31d24a974853820e504a428c03b1111210e2af94e68b6707d4ae245078a0e16ca2cbc1430b2d0d6e048835a907f006c13c802723ed209618b90fe901304e48a847ed86ee559a3f5cf0b2bdd1f560f491e68f8f07ccad747bd8e764b7a3d7c54727b11d7e0f191fe840f081c3af47a980764f223cfc38317491d760f191808e230c64aa842cb8d420b2a37ac7432bf11ba62a3960a8d9b151c97446cba76a44ba35dc1e31bf11ae618b92cc8d370c4c7f446738e863e62335c12b036d192e1af89b88c07009c30182a50552298a301d637004d15de4e3886d1e121bbc4d64553945e05ac4ae454f8aa613342a7455392da12fc4b8454f898e2aca232c6c10d8e1b2452d44638ffa463c4028379018607c446082f5038d104e2628a3086931cf4b2b92af11c10ae6098830682b3027c0ac4149839a460a064c8870ef208242ff91970c66019c97140278192052401382b9081d0cb636481f506ee13fc0b5918d099a2184a9887f10ec60b9c19a42f3865a0bc417991b085730824105916e856f0314921421b91d226f44ea89b9129a278c3a381f124ea4aba0b9cef71ebd05be21b863082bb07c49c3414981ae186c3ae402781920824105939d262e45bc14d872b0f7a009c0a484f100421ca458181d9017a1c8c2fd855500564e140ae8437056e0d9c10d4149a73a1cac3de820b04120a6c0e681d309e20f941f381b72a7a0b641af8001123e26b482683131371009e064939d0e561ef41058209053607340e980bd0e521c8c8b793170aaa00ac0108543004e154400c817302920f8426c84b50a5246fc23483e507ce54f4a6a800102dd0526064939d04124c5c105916f053602f40e6872b0f7a05cc0ec81d30e5215540158021029212dc21b82b7057223fc48788f31d5e241215cc0c9273a082c104829b039a0524010931722de1ca40e994f5096e02f439587bd02e608341a485fb0572140c20981e508c6285c5398a3314f60ddc34e814102d6131436684652361118e2aa802b086e3d5c50f8a1b098a436a209c9611eae255215cc0c9273a082498b820b22de0a6c05e81cd0e561ef40b981490e52074c01081d90aaa00ac25b8437056e08341a485fb14ee2a344b48aa1098a104c15c83f10bee271a209c96903ca0324104820b22de2aa446a820d0536074c9ce8729069228ec98b8a77017a009c00c809f017615dc557927106ca295a0a4c0c9273a082498b820b22de0a6c05e81cd0e561ef40b985fb0a36052215cc2b908c625544ac896d12ca104c4bc446388c628f45078a37148a29341bb869d0e7222e2231c5430aa2153c2e685f908c6289c55b8acf08262a5a231c1e5270e118c1ae8a6e88c705ac1ba81e50a0a1b2439c939b116a22ac41881c710de118ca54454faa7a272c4f189ad1386104e34e8412857325a40f282b92a7a271a15ccaa90a8615442e685f9270e0d7452b42b78e5647920a4c3ed0aaa00ac2a583eb09b254f421b8149043726b44de8f57138d05ce391938302bb17ec01085430412006424294d500ea092c4ca89931eae262a064c9a501920da450540c9819217bc1b3895106a227a40b5817313f61334a9e809f02ba527a0b9c40d019105763cf854e82b31734a9e40c986d2282c1b389510c0605cc500835113d20324492815913ce0c844c341598aa627ac0f388bb0ffa1fc4952938b0d9205ac3ff8893100a1e7440087e70e8e23340ff82b7057204dc0ac811502ba) (q (ReplayFast.packedGroup 6 0x262e36981888f0700e43c1911483073d947f381931f4105fe0c1817f005d14b6019852c930f1804154949a930755848be917a92ff5ba41e18f6c92f724a498943dd87ba1b6cb5c840492f30ddc09b928892ef108c9b444db8e9a136c29449758e9a13bc29441418a0a0ddc0a0947124f522ce26788b2854720fc151497180be016c0ef41a18342077a4b7cfbf1f7610f47e2496d812e077a4b5c6c9109d244619089108cab0a54ae046538d1a25a432986550c7619043994969acc61a32301c563042101863018060927b180c49e49658c062592250c60309411276301849c92bb180cb7544a98c0612a24acc6032ded25463018ea2929b180c76d49498c0650d249fc6032d9924be301969a923f180cb3d49158c06534a487c6032d39242e301968e91ff180cac948fd8c063bea47dc60329b523de30192be91eb180c47e41058c060412479c60311e923a630191ba91cb180c8aa48e18c06453a469c60323891b2e30186ca9193180c8ba48b78c06448a399c6030e65077e30181de91671cdcae64005801a001405248838c06082437b87010bc247142ab47a786720b04a45474985b6117a325d46107c1180ea378ece8b4312fc628459380764e9a2bbcb0515fa12fc57f455380265aaa2a8c80b27c9153e6c284bf1af9119626484bd1b2d118e0f58592882b07b46e543498e764a42179c2db2d950ae634e94208437177c2f4855683ff07b43a18f1a82b3055c9dd40c983fe03240ac891481930ae41a4836b129a118c0ff82b90692086c17985550a8615442a580c9100a595c3a195e681930d841b5841501921dec20489d50e8e491c4018887004e180406182090c664cec074441583e207944ae4349857207fc4f142b983fe0bcc06483690572101c9b68ac885e7009c152821b05730d741b48a6e843722cc4dc41ff88c6009c10d82f3054a07fc15c89b883ff009c17982a506920aa40ff835d06a2180c469895d145e10349548a5e86930d9c32542f3819223a41ae84090c050ae6010820900320c949f9421b8192102420382f312160ae48f184cd04350bce17981f303e207941a4841485e70bcc56089d506ce0d744ba842d14c50bce01380c30e72153c17988690ef603a428c8071127d0bce4029245130e20149228027018618043e7828f23461fdc39c84ff004e030c1bc836706ba0d444ae8465145e154c4b7938b05e6284a2a7c0270c0215542a185510a965794ab995e688c725fc1b3894906d226841ae896b131e4abc4028869019246342038996882b07ac49743f58da655d21abc76b276d0cb60f980e6861f131c4a842f5a886444c9f242b9916e23a2064c30f004e0bd406182b905520324300832d12ba59b493885cd013e54f44a6432d86ce0cb21a4c97106c6273a187c0c9061e0d8c196c2b90042006403a861f12fe150c104854b0b3a092a187c35d12990bd6064821b92da2382064c0270572187c300821b019223fc47b88e902b2245439c89770c0605ac01380cd0a0a083410483f511f60e2c40287fd27ee463c9d08131051e1a3c17a830f11e505661b488e881930ae406481e5004e030c154815901d201c448f4159804e18042aa85430aa2152c3bd888b2936579a064c36906ba0ae410d818b02b228bc5378a510aa6263c39c86c903ca24bc2828027018618040648a130fda29a2064c505004e030c1548379041a0824784832114ae032409c87a682b30ae401382a901861804b36815924e1086e15c821b065a0d241a6835914de22c454443498572086c19689bd13c60d3c45889b8865b24541ac88e884370cb437182b906a2009c154818b0c3e0d2c10d42b9921e25a41ab82b90692118c20a8351148110562a7841506ba0d445174415804e0a943a491e3110649cc25d84cd0982201404f8831082a28cc52692c10bda48fa20ac41506b22af22a7c02712b2232420a834d12f225742a785a088c70d2415c8357121e118c4e7894d0aee009c26089b90b430a948f144638572118a2bbc9b3082a272a231c34b13650d2615c88f7065b0d4447442b9921e15dc15c832d121625dc4c1432d8aee0d74196857706ae25a423185a10bde0d222d0c1ff12ba234c9548a6e88c70da42bb4349804e1d242d09272865b15dc487832d06d22b22196c90f0aee0ae453f835712e20d7452f816b004e1824282834912f61cf43fe846327410ae62bb8357121e009c15c82a511ca0cb44c3c35d14bd23961ae895c865b15dc1ae802705720a942bb81ff11a60da4acb8a6e857315dc1ab890f004e23fc4858505019a25dc47282b906d2245215cc8fb11c205ac0f4802706f20834104918d065a2184479832105721d8a4bbc383116d15de1ab890f11d2009c1bc820d0412030c4a689bd139e07940b5850513ba247c3a09561268215da1abc35f12ee243c1ab890b13074db447d435786ae260c9b68ac906da273a4c1ca6f06da26e21abc027041a08241ab897b03e61cec9b68a5114263c240cc8a5692f7009c106820914be29fc511873d1e12595c5528973900a20c48f84357804e25cc52f8a7f0e7a141430496570ffa25ec5208357139d25ee9d08697158925ce9b6897292ef009c1af896d054a25ce1b389b892df009c1bc820d04123c2452b8a690d2a4814a83496d86ce23a24b4c90f12d225d44b6860306c627524b6c96d06be298a4b6d36d1581) (ReplayFast.packedGroup 6 0x81630092c2811308140444d5786ee355a08fc037023d3b96155966c80d70a940354ee3898a5c1a337c73f0cdd1f261cc87c8920358044804edf88924f5a76dd14b04624c22768c64922853b3e86390cd08863ef2553c0c9154d231e83490491fb2231c7d64ec1899a441a429c85305c12366185960111b12ae655c8209060d3aa613b833904dd3a8e21f90c49d0f0c646254339867209da689cd1319ee0c645e04e858e6e4a72374c48d0dd2123a73fc48d24b61baa73cc307061a08343504923ac02248a704c319062a300a510ce091441041e08381de9bff4454963915a99c70d44a0247c599da338c18a8cf284f709ec3e24df98e7a4a7a6eed5c1003a5052564c54d0b8e2b243994dd9828a11fa553c8ed154d025e04b826e9b97434c8f5896e919f233c22f4065828a11a403248ef820a256246fc7670e65179e2f3874b11de237c2854dbf856a4e2a6d6cbdb1b360c646b44a6394c61cca6c7c48d091e112c3754cb5995654c465a43438686360a6c4c1371eb535f636987329af70e546cd4d75872a2f6a093c1e324f904860908127005d34563a1873d1b4528ae09c816107f61e221c3c743070d0d0e5ef811718dd07563938a2a82ff0d0c0ea417982f205fa342c6851a29234e74788d29a2b58244764cd9a98a3362682cd3d1a9a3624a448d7499b355c49c483b8996b36745ed8d9b1afe4c946354cab9ad235b45e88d6f2b56358a653c4c31b2106060c084b2989b34546264ca1ac4a58a204ec1d1013a2362645c4350c612ee636f8bb8946728cc0ef4c89a576217a642c8b7025d314626584c918b13126485868c986f2fc42ab4c35925e5a8c2ab4bf18d4616325dcc4b70972111c8df4ba5806e4e3a57fcc5718920c5462544bd897a32aa569c3e909190afe3ef82be82ff05fc1b74ad18a76151c3464159806a0562567cd2726da340a566cf0d077253149c44acb9dbe3c22467c8cf08b52b262be86a8958f11a421c4ac5a6ba0fa49864ac388ba123a560d6a304792afe078913c957b2454a464abb862e2c2a55cc6a106152ade09b93df26cd2ad616c824686b715f42c0893f06b645ba2ddc5bb0dc12ace0ec85db05412ac60b587d4955f025caa74aad881a1232555d317081d2aa63a091d926fd1e9e17087a706dd294e4858a52954f172c2ab4aa58e7e1af2551c7410e6e3a1a550c5690df6247a54fc45b0c623dba38cc71920352a762c088fc9537242c487845a952f159ca1196590e0e1bf448f4a9385820dba548ccb5099a12fc65348c98d4e244236cc8c90db12a1e39681db090128ae2e58928929b049401747e1a1024274a4287e1275121ae3938a86894f28ac4a64203813e451c253948d0405129e01f9557228e21aa1a1c343094e5c02547c2db08b92a363a59464951713346454a8992ba17e2543c5cb0d412a169e9845c94bf123452f848e95071d2c3214a818be217843504a7f80f202441a98266946700745194a7d89661b8253dd14b25e129e648791be8e1301841df42198d2e086237fc6ff0e1129de3508732867b1c9c19e830a94eb016c11d4a01803a2802539c071163529c6b1e830c94df015c8ea4a6d87d6529a534cf871f220f0c7794a6596d22b941898b508db31b642ab4a0180262802531c50b0d46155a530cb53062a2dba52fc46b08b929769e58e5894b7123c7cf4a219bee28847284a5996de2d3c5b9904715c1295e23b81de8ccb07bc570414d8cca0414212814c945f149c28d8485145d294e487845c94a346e41f841978dae065a527c90f149b04148df47098e121cca525c4f507e1147e0d9851f03f9292671e8c2906263802522d09708864272521cfc11dfa0f0c7db46a18d4a1a842ab4a418b8a1cca435c86b11d250e251fcfcb2abd28f61f684588fd730e43f58e849477110c8684a399f4a0a7251bc5bf0aad28d690b840e946700940a649d984b62762517c1df091625440a6810508b928b6239848c867f0cfc04b947e94570cfc0ef4a2984f2009c1c087070bc217c44878556944f1bf438387328cc319843704a2580e22c2c58c90471639288e8a5848c94430c5c6094a1f812a036250ecdad06262fc250dcf8107863e0a50cc48d2de6123a44ac8950239285e86a8a13aa663cf2507c4690775283692d964a9417163446f4a099f56055c8134a078e9658aa502c2171d1e23dc182895d0aad280600f892691c3024447092fc91eb159cb3242f98c7a0be2470c09111c206ac02f88f493ef179c3a5849d0dee27da4fec57f27a927ee8a3924093f3451c9a249f791a6155a07fc0ff005d27d60b686c7260927ce46f870c93e31b5c4cb49ef979a2f2c5e9948917ad27aea43939893d30a9469749e7ab0a0b824f2c1810969098e13185ca93c71b5c25849e180721e143b894ec93bb3bbc24649d9a7a60b824e6c9cd00aa01d24ead3dd041d193e32793c52699273e71983131bfd2736186857d0b39272e2a887ac9393032c8e6938d225a50142ce81d30a19000e40587b7239e000c10949c78dda180c9d195fc938745ac466441b901620d48e7800d083526fe9c69404937b051423e49b9807644524dac5ad278d26ce6ee8e47235639e24d6d277190526961528cd8934350149c680ca8cd719ac1b749978b8a0f82256c4ad03a926566c78d7b1a8652246a949938dae12da4c7c5ad07321584323916322b5))) (q (ReplayFast.packedGroup 6 0x39dc72f815d170d470eae484b2a36f46dc7fb51bb921e4702687cd0f218d46deb4c8ffca17b3cd421e8f3e9a1f42f48664c4d989a343a658c17d0965329665884c3194905c61f281708e5b1c9c395872d14c542f621e90bca15f24f42ab498b803e262a36bcf3f215e0f0c86b44b98dae12e28dacf632c8a3e528d7cd33250235828d5c4cf18a546863a095090e821ad28c9d00b0f56416a8c3c06103be0254017496d812a25b28b5c5d722d6180a8c0c0172a390566359855d02b1458e18b8dec9c73321c71c84c71c812dfe57d8b7f098e2e1a1bfc40d06fd380e70183131c7d458618b83191be544563b3916c895311ac2544f4581be3ce2798cf3115b10d1e1a391149e6350c45934e819d0225841f84e9180e22ef21bfce910bde0dfc798824f1d220d7445f8eef091a3d12798c2471e620dfc45f8eef091a455e31e8f44a1d302dc4804f3186ba3a461238e909d33037c0388d0997b62f7c5d0949117b10dfe1bf8d09049e17bc748d1571d21342631e837f86fe093c8b0904d1a123dfc89580df1e59342630f83e721d2426a66fcb0f16325b9c58f437fa2c6337c1bf848d1dde123c204858f22c2187c12382772d3e34248268f3121d20f8c04d80cb1df247a4137850d2d26074c0ec8e99096943a68c08f2c9a132c3c2d9918699bf10248b1858f22c2027c13880b906fe091c8b78bad091a3bbc684918721d2337cb1c96f4a30f2c3c58e8b8b161546067f18f2f212145f65228fb4a2f32b6459a8b31123a2c8a8bacf1300e235d28b1c2471e8a455e2468eef22ad45861ae91610ea658ac826516186ba0dfc2468eef048e455a1bfc24706fd1e7e3cf8c7d27c22e9a8afcbf104351f863f090929e272c9c1ca8b30873b42641ce8f2c9a133c4c58c8d251786342467e874300e20ada8abd5132c593c4e1ca8d01161e3c4ca83409d83b202728aacb27166a0c6456c4f119e222f52289d10b0a2545460f28aeaa29f07cc0f48ad4a27b226c35a4e7d898e39f2897c5c9013627c453145a1899a16827a2c37f1e8a44b6b818f9e9e8b0dfc9c880f7212a3d14777830d1f3e1024a624f4586ba22fa789d10b065a4b4c0618cd4934b269467c437f881a0dfa4ddc90b2d79233e15a95488e1318447a8437f81ee0d7484a90f906fe47742ac8569119e165e8308f8d01be3cda1bfc0f706ba425487c88bf05c65a7c31d86410b2e15642b488cf04ee0d9c1a881fd06fe3fd48308f8d0422037c3d68f4513763c4a1bfceef06fe43f43849317012d233e30f8ff5219608443d8887b119d43a65de82a5176d233e1f383ed22b6175c87386ed21d1165e1ae88bf0b2e3bbc06486a114ee0c2416982d5119d44ae5878b192a962b5a467cc8b119e344a66fcd01054a337a891d287242944760969117816e0112877d32321dd43ce30889369387158c4e182129e5f16b447845d38ba6084a07bc0f707263cba18ec01f21e500b618e802d042544562e386e088f311e452650fd9e1a43f2889c57f08094426b378b1c8e1315fc38440f79d2203dc883ccc919961654a898f549d233a44797d6351e5d3a4630f898186be0d841a5897d92fa331c4c08c45199a565c65e4cc58186481a07bc5a52a26187c2c78cc7176a4cb407b8ccb07461d0474840f792fa331c4c08bb5160e4cb466595070e82219444e8f6d19764c8c66294732c6a0d7c1b0834b188a03dc66651039f9a077a7b2c54d07c60f6c7b250ff91f6155a87eceef077253142c3830ca1f7278c0c450f995ae2c7418c8b0ea1ef116c22f84df232543ce00e818912e143c63508308a1df55f4240467d916e57da33bc67d0a5e19da875c1ed28212536096894c95032a045134b8f898e2e3a797d5131e5d43963009228897b119c26484bc8f9315d43e450e18ef6465a86ec3951ad53e0e2a68f82a1b7165486450c5a6ca3492855c19313c1282e9868a0a83673e9410941a9836606a40ef41b18dae12d20d3c1b1034e077a852ccf7072a343a435c72b10d53a8e8d38732820f00bc081c103020d372e306858c92df372c4b784431d453fa62b5895d0dee17e27f3c6f90da6265c1f84fcd895a23ba7a1c5f704ee0d64a024d7d9e863f02520c74f1af917062e08a40986b064c993476f88861dba389c71318693d367a68cfe950f2a1c5314a7786fe29da63fcce304ed31d67d2820e975331fc6438ba9193e081463a4fcb9a06459c6764f3b84c23cea7dbd2172372447a549ca9305c13e9e85d83e321a53e9601d803d1ec535d66ba8bd09f430164a7a4d599afe35646c24f998a362b4a7c3c4e908bd10a621489e29f0714fc2fc4f81988a331c66687bd19793dbe62a8d2b1a461ef46784f658872115a7adc8f905413d5e22595789ea34d1c4824f4d8b2a34027a1d0d70886433a7a0c1e3022e133c9244aa38e862a8a79dc2310aad322e21d8c8a9e3722b488b93e49e17157cad24eff86ba0c9a548c50f15212386a0e88e0910717c4441415988820562551c3192b7507fe18c81fe8037032400d493b819224ea102c1ed0409235639f88d4926f4e7449b49358a7a24d21bec31906f9244e35389128f5f15343d749038192240a471c0c911c525de39f8aa28c271b6c4bb43dd8c260f7210dc0c904350cfe139833e91a7085c4694efb8b121cca77bc503261d29560f28a549dd3078c97f4933873224ca773c73f26e1) (q (ReplayFast.packedGroup 6 0x752564c5c315912a863828aa093ef08244fb497f8e8225fa4fac4c713e928161068a048ca715a43294c9b86ee3bda5dccedb1ddd061e0c38bb8897b326c25e8ca4892b1a5c24a4ca99b3a36442638c6a886710cc29f91c0922f39f46578cb7097e32a2350c6a1122d352605c95f6840b2f546a48d371ac608146c04df1863237c250eca1d1b89453e7448514a1bb366c3de8d5ca17b3a2428c50319a862cdc1548da09e8b3d147c749d580762752808d0dd1b313a0e69983951a7904a6b2c8f830035048e0948123005d39f673e84cd09823a0a804cc5b055231b27bdc00114723e6a21cc48108713dbe6a383951a99321eb308d811ae2358c2ff8c869dcb000414e8f9a9d6b2cc46cc82ab1ad13a260f7914e852f0a5cae54e2f844a3bba712c83f11f2448248bc09d122d248e9a3822f0e56248a6fcc2a916b51cb6390872c992f42f479c4c438d42245a53ec309060e1c847174933809a24ca4dec2ab2b1508d6882911f0469252e208830e8f93310c6954433886605f48f34645844e3a22317c227120917ce482823c84af04044de40ab84ae530412b807705b602aa2c6c44b2b8d0ed60d681a311d107de29287568157095c2c680ab04fa0d9c2fa82cf05b209d419283210bee019c2e6831107d640247d690630bf6019c06483b503ee24347bb840f032612148ed894b1dca17ca0fbc1f72bf6101c24640ab86ce17d41a882d904e609d42c683250642095c11f80ab0bee0c4406488f90536074c32282790e52328c2e683eb07ca12dc3178df90f9208443d687b514fa325c7c44df9a16a29f49ff87c88c5f09e4651862f0f9208443d68a7d1f72110c85d462fac82434c3179207176238945aa8df91caa386c648873902d6489210ec0170439328e8e38ffd0aba3fe264bd0ab1f7116361b3858c8c5f35f433890108b1b173412b80670bee02ac16c83eb07de09cc11f829d20120b3c1928321062203241da843b08ba10447b7848d2062101c29290631f5a231c75a8a5312721634347862f214a17ce63c8c811946522464b43b5891e0ed4203964120c6231c8e28ba90be63dea804c32506420c4422f9008a20711b42359102a14b064c7bb50319d3a3bb4b138b5522d24972808c5951c1a310420a8e56a0130ed48304f6f97e2476253ec7c30f7222b481894252011197e8539425202111ee32f847a876b3bb45bc8f850ce21cdc1da43c5902e0f121daceed1d3a2e245aa800f8d2e04dc00740ab84ae02ac06485f714fa3b9c7b78407076a48142474f6f881e53e42428ad094fb0f941f585e504ae01640558075008201dc11f85f70b9a3b9c237846908ba25bc2478525080e53e453e8f6f12de11741908325059e471446385f320c93dbe1ae8f8494fb151c33996fd127e09740e98a7c9dcf12342039458815702ac7d082568c3b064c83140ab8c3a29b416d825700b201d402083eb06ce01dc19085f70622117c773835120c202ac74e8eed17123e142ca84151cae4dd46474ee784e619ca30ec5f704ae103c2018077047e0a8402c80750082005c1b3832503fa1d5c16d840f08060fac22f80070c3a18c47c290608ceb192433a821099b315fca114b8d9e1a092a039c03700e5136e33993f084af095ca5d84da96f7123477c91c293c32d2c5ab8b7b29122e3226dc2570b4a09cc66c858f04ea0c441b482d906a20b6c1b3832107d63bac05590632c823eb47bb819313c21ed41078fd881573a747768b8916aa1a5c20a80ab2aee228c44d8e4f0f22101c966963f09b62dd45b88b5b0a0a4d7a66cc5670c6e5a2c14e4257a3ca3364ada825706ba337212bc27519b229a41398f731e3256d48f2824b042e0d7419087a91dda2e2474e82570d7133662fa91e50bee09cc2e683eb24264874188835d05b20d4416782db06ce3374b209061118e3b9c20383271e123362773d12b214a3dbc22e862f0b2a3b9c23486952a0e345a909ce4b23cb09cc13a82790bea0fac1f291e52b6a3c645348f73010200ec16c820f24261ea2938c45724c610e2725d1e104952de672593728ce7485c3394b3facea034c06b83ba8ce74794786853b2b11136e59f8b79054e2d9a055c0ab154a19ccb1d41cf8e9a136c36981cf11f549ae242931ea4c7588c22f52479e7e037c7ca4c5198a23132916c83f05353a2614a89049cfb39f4744522983d21462911cd2d1a4a133462b521da3ca55c2909c7ad0f6a1f0c3b892131ee222b47c4521381be02a4b0f8f38a42352b4b09520998522b941558c0ea40f3a2c72c82ab173948163418938a3ff417c834843d20c547ee7d993a91f7547dea4790b2a3eb0c7411d51eba0c610fc82f4e8f87ca447a06ac0d50479041e0d285528167085c747820b0526089c12f8106815b02b4059802ea3c34784ab851e9a5e245049f851e7a38210cc2a38992a3cb485c78688e32cba0a6a8f0c32127e1476e57c8c871601476621289389f9b20fc890462f8b2a18bca828aa4846b55c411a922100b6101264ac9770e761d14745495781a2255a081c1031291321ea56922c8bc70ed45f841af91a6178a0d2c1af034a077a52bc5650cea084a3e4cfcf1fe23f543e48ff88c3b1874395847514f118764ae861d14f23f3452b4afb993e321c57d815d192947563699704a3a34b5c87551c78aca157c86b45f38b2a1cdc6148e3d1c0217cc5c151c59c82) (ReplayFast.packedGroup 6 0x8146ba8f6f201a40847418d7b1e264d5414285411ad108164e89559040a4d545d942838bda02aa102cd2f1a8e00a4591417b82e632bc0bd8077047e4c5c192816f041a0c4420481879f3640420bdccaf02de05cc064840f07d6177c2f4863f0c7205ecb46848d091e1cb40c3845d14a630da0c3cf57229905ee106831100ee08fc192817b08be061c1a996a1046e32ac830953b2aa5061e22f8311196905ee03b823f043a08340338311019201048a690f300aa0164389899513de352c1418d0482df0fbc0c3836b05b6061c064817302de08748a385270a3625940be81d32d1a01dc657817b25160c9410685cd05b210347bd8f83244a49ac1024187880e0b6c0b9840d07ca061c03b8325228e5a34657838704f20b641aa947f1ef63eb48348fd920ba523c80e438782e610340b78077064a146c657820d0b9a3e6c16c92251f5a0e1c5d4861d1eed0e1e1888485059e27bc1c388c6830f10340b9816f195e0b6c20383e51f0601dc192821d0a365a3418885cd05b20e3c9128c87090a49ac0c394e2871f0f947c1851b1ef6492c9358437244259820b7c40714da0f941f5840d195e05cc0648077043a451c11f838f02de07e44b2817b1ef641821c7c17300ee08fc8a38caf12ea07341c7835525150e3e6578a6d081a09520b7c077047e3e0cb2c825502de15ac51b88e282df5964a7c8f8300ee08fc10e838f20c2117c7bd9661249605ba1c7d147043a01048a68927025e0154537872b08ae492c21c42559f36418206cc05301b105e62348bf082e70b6c1f782d9019226046578a39042e05cc31f863904aa0e3c190848f091a01140bc83eb07ca17ac2ef85e914be294c5bd855714c6469c1a995b51eb64a845218a691d32064c79c4179859e123419280c91432478403184e108e219cc90e851f02f204348c3438f84aa05cc31c863f1472260465782d906220fac1f285eb08123c34b10831f06be0e3c1a58a5f16f628cc7518eda84ab10340b94237964e2c8c59a841515b105ce51c8981195e0b640b9840f07d60f9411b8325184508de1f2840f062208d418f950b195241920b9ca39130232bc16c80c90a4e146c0b98321064a3bac203804519463c34ada8f9b180609e41138a691e3259844b1821308ba1eb43e18237045228a211bcf0d019205e4a71927f065213f412a8f7282e732bc51c81732a16101c8ed4173995e28e418f8361069659641f2823b046e007413c947f02e528e64c082d9147218fc31c840d091e12341f58a1914a6457a61bc469186d30cea898e931e45308e50c911f250d28e61258a38950338fc6f98e3d16d213ec6074a39995e28e42079317184528e66578a3900023c9a51cccaf019230cc1678a391e122a04a859659080e0ee4ada4c33995e0c9c51cc34b1472308e7e98f2698071b5c52184432e2505066018c330282308a4c0ccaf253a441c30f912d13020c44b1052a1974231ac62e904718dd4a7e5d08c6b18ba31bc0389354a25b44b4125529d881a441e16c929d064a441a94ec3eb08be41847679660a02335ec6ba8f6f202213ec7894f27aa2653bc79352899e1a3e7a943cf9b2b6905cea8994ef02e54a0e27d8d52a4ff149c4b88a2e9f973f2c62546778dda19dc95b9124a4fb1c84b6f527b9b0216546c1521d891a487450c4d598e3655da65accb5195647646ac50758e0e1bf483a42c7804a0b1ca3f4d7b9af635b21c3d27b070e515c8628d8aa4f735ac939cd6124be3592919c62505614896830851b2c8148864b7851b0c6129362368a4ca43b11bc37f434791ee0d1c3994a0b8e1a474c505521389ea0fd452542238aea088a1fac3f5132e1c32902cc8b05c147d649e83bea3cf418c867862521a1473e04191ce995332a47a651e5886a0b8275ecebd2295476e78695b4a3b3476426584c918e147666ce84cf18d5471e6cc85951b3547163968482a383426c84e86ed212d026608480989fd31c9c38f8fe881330264255864a8db74e348dc826d0db612c2862c59525ad1dbe2b0876e99530e548624c13a6c232a2332c601246516ce2d9866496df16cc60981eb16dd46ae26384cd1a3945460f191509df71c5c7424c138b6619946094e4d8e761462545ca8b1c9934d68cb80e91df634d26b3c6070d7534ee6b382a51a75467681e80811f2545a67ec855f20c9109e01284271bb1050e21a91bf02865862857c00127863e6a851c225262d3e767ce8b34a0eb1784531438180023e6c1c087329f3b54846cf4a29800228a2332c1f30cc93d6e5918b3515b2411c5984f5392ba42ba53ad21914ea0a7277dc0c3019a2ca277bcd4318b634c43de8d3c989315ac6244edba3ea28e273ec39721453986a568ba697f32fe46064df1887e424a6c8cf8516f22a1e3388eec88f71cb423d8a86996f13fc28185051cc1314662891ab1a4d08e63088238995f17bc0554afd91a608f2261c4c315f928ce11b9221234e3bea4fbc9f720e9025e1378097012a28ca50fc6e111a527de7a980df1f3913f61498a1e89670fac1f284b2897312e427e41af8cfe1bdc38081ae8bbb17744fb49cf9be2273a652c0c91eb5185e2b2919c8bc7185c2f14c958a1e3252520c37b148124d60648934852f170c14b420d864201da07fc20d01fd28de1058a36829b07640a649c98ad227221d6c39b075901960098064928f14044a341d58e56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc427d8d4c853f10341bf848d2296486414f8aaf0479318609592fc971f13345c74c5fa9aa444c2ce4c5da6f64bf2560d3f11581051e0a3830698b7427484b843d2125314e7438c5698a322fc1ce4c4f8ea24e12626cc8f137a2be22e5c3e70b9531160068db2986f08740974c23a81209ba232c465194e3672601d43900ae50325d4c21d2872123cafb805500a607e40d04ba18ace59642ce4af5888e4f3a14bc095052d2b1612680f695172a2c72446798c8e19e255dd33129aa4bda1eac2171ddd0a8e8bf87b50ee21eb4405803b0b5a020c1ea925301521244a404265804a005413282a2827f151c2a28975027e14a2557c59904a1027604e886b061925a61c9836106be0d2c4b44a6f8afe29a62b4859c947316948ee837e946f0104b0d4a33a2fe158c2d6808306361eb4929880b269d28a612180769433353c48e8bdc9413064c1a449efa27604624c0c193063525fe53191f492e70d7c1a446f98ad2114437c96bc8e07191c324908c872b33b41ca8cee8df31c0c37c890b21fd258e8ee807706fd174e2b185d28fdf529455781b68ab3101c0654543a1fa1baa18dc03b27d2085214bd337052e1cca163c75323f909560b783eb0ace251c4a2824900ae45342f8856b0bd20954163839308be0b841b783e524965644687966120c10b1e4a282550bd215ac2b3853f0a760fac20785f1128e092402b8973063608f490b914d249e0b1c170431b8a76159c2b58973128e092402b82e30706159c4a3856b0ab217341a580750062010422f90950692258c80082130f661fbc18d85431afa3f1c8e34973928e092402b8973229a2a4a4b9c94700ae08f490b914d13cd11e623c81de92d3258c1a4472588761c924b2ca091e2d1c968df8d0e8a8749ec864425582de159c4a383eb00ee0d7c2b585430a7e09540fc938507de1c8438f872507ca101c5819165043a451c4b281d1090249c48df90951a1e3c4212ac35f0bd214ec1f2840f212a320c4b493e71c5e09524b4d11f04a9258e86e8da2928f094407b46d785560e322a0c243262d0dee10b931686932e846228af5069231b41bd82ab12c631821bdcc450dae31ac0f78af5069225cc638873b2abe219c3bc807112d2125c63190a3253d0d2663786d715ea31ac4b98c710e7607bc27f834918ce1a5428c8861188a0dec18c831718c23174453834b18b6317c9d086090812318a1bdc73b03de14644a3886486932bd44b98c710dae31ac1bd86a718ba04dc18b834886f71b5c6358af506f63184038929f005231140a58c5b064254521bdc54106f61d4c39986c10dae31ac4b98c710e7607bc28c88610fe23114192891d29ca31740e594b722963bbc721833d056a23dc1168c6518be086c8bb96cf081231a48de83a92685225632480f1112925ce63786d718d60d847a48c6092d3316c80491f892c71b5c637929f1252229c62d49478f1a04e499c494580ee03da494c0c30c020aa44a148a1a82e47c236bcc6f0dae103463688a118c20aac57a48a183f61d548c18c6d15ea311427d832318b921c619092f68daf21c457a838d18c21b5c57a84fb0c02228462e48e186324742438caf510e2317427d86d690e30e3463088710186228662d88a7188921c64a186d7881a31b21c6c1eb00e21d0c18c838d248515062fd800118de1b5c636860f0c222bd46318c5b018a2e8403881eb232e1ddc3ba878d108a463c35c91111182317463382171dde0c442a08ed518c11b5e5d08af5000231bc2fd949b11161dec03881eb1286465c06186d68e2703148cb83fb0ee91b5e62d861b18c51aae3a0873b1b45179e2f38745252d179e691873f1a490a9e153933f114116d613994788a23159484e44959d2a333c2b3942312525ada238d40b17b510e62b48968871f314462641f583ea314c6938d17084646aa0fac1f5099a130468d84231a4107d66278c59084616820ccc3cb246d049e58e840d024e5b3c87c912a824f103458c8ad72ac221844148865113a1e349968077024e2c4c3a08199162a4e442fd860f0c222c44584928106f2033496083a303ea25fc585935d158a2b4c1d48b1f162e1b5c25f89470d56433a0fac3a30e822c54240932326a604c458581f5092a2c5a093c077071e10e4206912b00ee0e3c21c840d16321d0456b955f10c220a4432878d03322c549c896cf06be183c3088af316222c240939281026245ca21cc31121f20d7407b438f88760e1e206848e83eb1d042888865113a2c2c55d9355078613920ccc40d163a2c643a08387163e1d2c1b0864323fa2c3c3078b0903ea066458843878dc60e3cb678643070e2b5a1c7c61116120de42fd8b1f0a062c7439b8695087221cc23886c915e62c341a5838e887310e458e4471963a1a5439b850310e61b241a98b0c871f2c7434a8b0f0e7a184458483790c1e2c4430685fb0a064e4421c838f10e60c4488486c929e63dd221cc60f162217ecb34438f92e6568a1c3cb0f03da1d4458c8b1d21f221c4a3985b510ca21141e19040850b15fca0d428389ae108c4a285290e4e46420c3c27706dd05ee14988e082e709cc0b9861b23ad05ce204947882df001c657816f0c7a2a5a0b7c2db02de05cc1068311019205eca348283050a5a3403b8325262e12342f181870c72179a142c17302f605bca348283041a019c1888077228e08fc19293172482) (ReplayFast.packedGroup 6 0x5a9c42888269b930fbc74d48518f6e21447524dbb8f6e2172594cb291bad369e01b95d680a315cc282850300a2084c40883b29a6f1b2470a4cd791ee0b822dfc53d0a9a16fc564804e99131acc6444beb8ea2190a5a0c061077527d60f289f493cb37545a08beb13ca34dc6e986d719ae3dcc6dd4d37881a27966ea8beb168201c40f589e51b92374424787410a324d5466b88651b4e21148888cb51b9d27966ea89e51ba2102469b8b410e824dfc43688071f0a36ec8bd8bea93cb27942058dd293cb27946dd8cd71baa3dce1c98b410646369c27d8bea93cb2d046ea86d717d510be017842f13c93dbe28285ff2a9934de1ae8d369ed30c446898e2f17f13d6e2b192509eaf00048908f9a994b08a46524f5380ee3c9a79dc0df22010cd60b583349e3f3c7c82a83c3209d3c8e6b68bd11ad613ec6a34f178692079c0f28b269db7280403a4947849647841284007800e251a3f0c0070fc132160038c849753001c5d443b5800e0ed223cc00708f125b6003896c92ff001c4bf46f9800e1be276ac00720e93a8e00391f48cfb001c33e4a4d800e29321a3c007068d3a660038f529893001c6244097800e025a749c00722053a1e00391ba820f001c08341a5800e0692081c007020512a600384a89377001c4dd420b800e082a53cc00714f10c76003831c8353001c0d44a89800e2a22739c0071fd1069e00381a68b83001c2e048ef800e23ba513c007144d2b260038ac894c7001c53144a7800e129a37fc0070dfd2a860038aa09537001c54d4a53800e294a54ec00715392a5e0038a968bbb001c2ee4971800e25c2030c00700c124f6003893c893b001c24e495d800e25724acc00712b1254600389509293001c4a4450b800e142a497c007125d24560038914921f001c487490b800e242a47fc00711fd23f600388fc8a13001c28448fb800e23ea47bc00711ed0416003810491e7001c47948e9800e23a245bc007116d1cce003873283bf001c0ef4a4f800e293a736c2ab26d939ae420913c8ca74d0c2119646897b001c3294467897a39cc2338e6d099a39aa741c4cd03d246348c592b09cfb2f7c2ca8bdc94a352945284e6183b257c2724c00712da09ba721c1eb25293296b4a8ca49107001c4414e2587ae447a3f4d37d0fd221243c892790786497236cc7270db1380e0f1902e9ab355cc2ca8d589bff0054012862e8bdb032430885ec9be70c64b094d1b90021ff43f387f1259e0bea46fc32125311a0634086870aad18be317893687571d0409c92d120824d041d5815b00fe00e468d462b83d618aa2f6c5ed2722001c2f6874b11be190a6eec3d70809376622395908cef156c359867684b31f0c3dc82589b7f520c3d648aba73649244558d97821e1fc46df82e08f070aac957449f898e1b1c0b681e7100a1e743fd8a310336495424f80f30f05361e0f5922726712fee113922c97f32fe48b08bfb062a303a5fcce0318551d660508758939f273c5fc8c2096ab247c5aa8e60995f32bc13b44f589ea123a6c2c04108a630da6bec2db049135ce23494369a975a04b674d278e5a376268dc39b01e650f2093c1271635345e3c4925c8af301342bc945a974b037c6ff48958dda225249fc3f10812032a0cbc1970aad04fe652893f039a04fa582c1e7289522865bf8b05098a2e421fac3f507e10a5e4509110851f1804147400ba75a002c5d24021803a00820eec1dd052d109e00b8426835f08240d744298a8e10a20cbc555032d128600384a099571d346554283890a0a0a684c2951bb90f7e06883de96df2dbc2d9c50f0b6513f60f49150875f016c27e41db873239f20d5c043017606860d58007034105360ed814c875b0ebc1d6420b841644ba254c4a914f1019637b8fe6804300840324d058192389233ac5650ce910a629f8428956f0c5c55b41978a8e065a677c20b1e7532d61908cada1fa4c8a655c6d32be932a626689b1a31a1ef48b388630b9a094c3cb89b104ed329e0b7864292eb0ddc39b86970e39251e134826d156625b248fc1e303ca079c57048f592ea0734653874d128e32a447a93bf263217c448f4ca9a77e4a8c36a88fb2845251e0b7894692eb25d4653c25528f1321e654905498e311bc59f4c6facce0942636c5a518d74164a1141498e9e05222c3c47f08fa161c1de4c69869247646c284cd1afd319e01880bb1dd53196192824e98c750341274c6187e6103a597c3fd29f12ca69f18826957b0f8c88f49538ea2254a557cd6f1a8600a459b469f9ed2401a0cbc69f032d2a460e981cd036d048e091848e945f452c5028eee846f0c9419082368fc3195c526429f828a47120ceca911959023e16c800718c2023c1b081b505a6010c1f384530192112c00e818108aa10ec04f810f069206742468d0903fa11848a58abd190604c4816816b0fc106760da8349000e3184047836100860f9c22980c9089600740c0809f021e121420684070a4e2af40988aaf17a62f7456c88b117a1023e0038c61011e02340da82d300860f9c22980c9089600740c080910942115404f810f06920a7c517914b091a101c2938abd02622abc5f08bd315b22f645eb80c5098e0fec3ca819c955f078c5578799032a05b46b98d8708c62cba557c78d108a056c0388b29166a410c5964a2f8692318c5178aaf1a11318e64a953726d6365a557cd991b36)) (q (ReplayFast.packedGroup 6 0x22f40c183670b320324341835106ba155c206884f287123e688d90d091b339441528b94909f007c0fe848d11d2184c0c44717870e114431e83f1117a0e1c0c1863d04ee16642b486832399060e20694dd298227741c386890406060ca608717104f1dfc6414717a98222f410181830b1e199c641834b22f20d242388061109e25ac38b8aa91ab9060e45e863d0b320e1c22a844908a25374a6080670192413484b968107e219042048109139216a41ed916f040a1dfc1a48c1303061b8c7d28826917b53042b489628a6714cc3014873998a541a437d04920be402c3ee905a90a326ec3a8848e8df3567466794270df120e64de960685fb0bf41828246904f0d240c18f5b2135208e29381fc903f00dc7ad481da2165a0a200c4010771204e06488ec804f09e401388f88c570924128805715f900ce019862a901f00cc4ba480d806625e23f6c0332361169e01985a68ddf00cc37747a58066355a3d1c0330fd90636019818c8f4300cc9d0478180664b2a3b6c03325f11d8e01987a08e3f00cc3d141c78066071a38ec0330ec51c1601987a48d5700cc38e4653806622f22c3c03310e515d6019886e8ae71c1437d87328ab70e346b445059fb200f47d6450381fe2362280c48f1d9d13fe1da914c89bb01548a6441b812a51fa1fbd1eb1f590bee6ca8d9b0f02368a17ccad912420be443282fb06c22cda17dd18d12e50be64908697062e04dc3a0878d0fce22749ac82fb1eda019c10b858f18ca2c1a141c50f22f106862c383ba80431124a1b4003804216b400181a11fed09ee9d490868343187c47896f91e71000e2e680210b5a15fc30f840929f25b24786846108d20dfc0018ff30926068420d88770baa0b6c8ca41a1a3be0b748db40038b5a158c47885d51e6a21dc43f8493000504262b4890b0aad00862e680210afe18ec320861f081246f4a7c96c92d26007423787331e663fc447896ed10e903e659b807117c101866a98d9d166e368c5f086ab226500862bf83a30c7619042c780c9050a5b4c1fe949d003a0174b649693004211bc39985c113e2265c2cd938d07ce09bc13b951319824a6c65c4033834203e42b481090afe3b342ce806105f203e406481090afe06842b480330a0a140427f83e7081a10244f18e62821309ec76140f984f63b0c08483f700ce06842818ecd05f23afc76980f91d9611242348d7309c210d41268eab265e3aec1728ce681f33b5c1fb8ea50abe042475f84311dae0fdc75294030f5a20d407c82828863055c079843f275904261fb81a11d9a3b5c75282f905ba3b4c75080611d962144b56883c80c30be40d08657089211a46b980610862007c084923115a20efa1fbc27b00663a5c3f18ec2879f29ec26d432b8316046213dc1a1065609ec76e855b104e207c3db880d07ee3aaca6e8e971b4e3a92195c03306560fbc76e432b89ba3b1c1e7832a8ab700cc1f783e7196e3b7226ec3e700650cae1fb8eab00663b5c1e18e972d1a300a17cc3ed00650a0e0d08ea105ae3aea13dc3ef006506de78686ea80a30a0c390832a8067014476b81b71d3600cc17c8eab07ca3b7426e8e971d4a3adc06f83e51dba45fc2b187ad0f6a1db43ad877104f63ac226ed6d31d860fdc70a881285f300cc7558e9b036e014476b8ec72d4e207c1f8880d0c7a0fdc66c8ec280673a6c0db80511dae156c41c8eb7034215a476980331d8e207474b82f907e100ce2c081a10ad2168c0d083e51dba527476182431d2e3a940198dd51d9a1eb426e875b097a1b8c6e7455b8f66208c6ea8dc91db909ee2e4809b1d6e06842b48ed31d560fdc76182852da615fc1fe8013003e3a5c8e683e101be195cb609101139204bc7504051836e3a6c028827b1dba156c4118dc88ab73b4c41c8ecd09bb068422a84491d422144765432b8e3e194a13dc051087606dc7698e9b0342140427f827b10b2134c0c982df1d4109ee74d87b31ba9014649e8ec709ba3b7476681b71d363adc31280511d2e0f0c06f8ec307fa52740308eab009615d413d832b1d6209e44d0405189ba3b740db8ed31d36203c7618ea50ae6156c28285030076217c02887ad0f6a3aac3ad8771285a0ecc61a8ea0927b06dc26e923e90a310fcb28480f89ba06844288b2f101e1bec382893c90a306dc1f8480f83422b4459744dd9d360f9476396a7104e1edcb5844218ad61c042f086f712fd06de0db842089ab15a432088fb0b4506de6e98e9a82fb13740be81f9036d10861f58edc81f3194407c8420879f203c41083ce834313544288ee103423a6c76e8ea51b761eb48cf4dbb90160f9c65bc3cf1d8d068665b84d510a23b8474d8edd1da6068496c83e71d8d068674b8cb71da6135474d8ee1088610f47668ea11d96453451b805500a6068265bc4d507da3a6a26acdd11d8e135465b8ee11d4a0f8c7698dbb2d5137466e88cb69c2b1edc6ead17f1d49135626a8ed3196e374e6e883e31d8d37462828b291d490fde282850307ed20460648a37228e0ed412d44d59dc210f42218ecd1d9632dc77084bb013e13544288ec300c20fc226acea11d4a1bb401d84d51d2e45fc4088dce89ab140427f8a37031613546ddcdbb22fd373e2828503009a0ecc2988f5a996f214476e406188d20ff41dd8cb70132149c0304dc987ca5a9c763481d81065a9c40e852c90a3372477083e51d8e) (q (ReplayFast.packedGroup 6 0x3e8c07991df0639107e2b185650f5a1ec441a887b22b2175c2ea9039206a3eac29a80f3087e107c2638c9c8acb084ca7380371df9124e04883392d020acc05a859b0b32032430f949304e2124c371874b06d60b542eb81092302319c43b83e7106a15942d485d31fe6477c7fb8fe128ea3fc22b2c44908f5142e7fb8ff323be51d2249c56504e2524c04883392d020acc05a859b1dbe142c36d85c905b6180c7fb8f071f463f8c7f98ff102ae124c5ec4565a9260ce4b4082b30b36187c3d687b1106a21ec2eb86e31dbe142c2d485c90baa14bc2b18ff71f463fcca208ff08a1721442cd859901921a0c2ab43399fb202d479080370ac60acc83185990192187c47882130c8218ec2d487b102120ce2243c63d016a3cf40ab909b0482405486c8ffb2d02043c159859b0b3203245298557090e297c39985c10b8e42e425ad6332079121e31e80b51e7a16642428487215a15e43d5903d05c62b22228c7b30a6a1d8219cc87b119a41a2159c0b50c7a187c2c793cf0876114c2238451096a146c8ca83ed07c63bac10987ad0f6a1ec441a87710fae21ec19c850b0566419c7c990b901be26e2159c5d522b614d482e90b121763e2407988af01be164c20e958d0565142e7e1915b1f7112d67ec83e30c7a4f3c228919508a602d430f83ed1dd63c1c7fd8ff1174a3d9a256c0372ad90ce677e8f3506723cfa243c40b1e010f6e01e83da88cf119c2bb447b895229e44ac899308d612b2233cb8f172213045cb43db91321ed43c287ad106a3fac29b84c722890dc644c87b311021eb441a856501e6191c7f5841d265219e219cc0f30c8e0c76373841c84af07f40ef420b82160b820eac4830806398205ac5990c7a166c12282430306190431d81d5155a1034204950d04163bbc0338c830e2e413450094390169082e2478eef043a032430f877f29ca0d2c1b081cb129224bc170855724d216a43098c1311f23fda0eac21d228e18ec3208183048609142cd863d0b3203241ae820b0fc650e402a8aad1dde24bc2ab8ead17521214225812b09060f9c42786cb03a9082e122835d0c7619040c182430b3618f42cc836710462ab41a8836704ee08748a380c91dde06c417084dd1b0a204447990fb2da624bc8e641b18672252205ac63d048a1034320818304865a042cd8599016a08742468eef06962524170914d24d201640d883f0816b18f4122840d0c82060c12196810b36166412b840d00ce451c10e848f091a3bbc102829d262e1434493820b03a6073405a8a4b13cd095e033914d00b22804247858d040906c6b4080c9113e1dfca728361043a12340e481cb1dde24bc2ab924f0b8a49a451b9097096a304a081c1030c825a04091859b2d1618f42cc80c90c3e22f42d485570212335a081c6412d02166cb45863d0b3203242c7810307e2095c084890b0b8206c417dc6a7155906c61f885c904ee1a3c2d486670c3e1aa4206848f22f24ebc30981b1190611c43bf8aa905f60d2212bc63d02060fc432096810246166cb45859901920b8447b85570b82103452f410382463c3432096810b365a2c2cc80c90a3650a457a848d07d2095c39386d92b0639840e5810305c1095e28d848f09ee18f41f18f0d091a0fa4b4086412852048c2cd968b048603243998a630a1628b40ea83af04ae07f442981de84af16a48ca8eeb0c3e0e0c1ae958127de09e415795a50fb221fc2ea8ffa83633dfc84d93c71fc5048e02d81230362023c1c341b180b60e1c091805b0b365a2c121863d0b3203242c7845308aa445455684550896114c24281b104ae10242a191c100c1095e2298485089610242a18c8308e201848bc877f069213347a241b18192413483182570efe539460981c90361095e8318c830256244c3098c128247103402d859b2d1618f42cc80c924d2123c246844b08aa0d740918043017207f412b812505a624241a883710be6007418e829f07b6278a12bc0430456052c8a5891501fd048e247844b091a49a40648277024607f47f6812d024a0d44322823d280a278c18e41ab811e317202dc05b04ae166cb4582430c7a119c2cb81ab0192103484a8b3105064554a7284090396049465a82df1eca310a0d5c61f0355119e31e859b04865a2c12b846708f6089413b861f06a250140d5447b8c7a095c13b85990192049409683510c8218ec2f986450b7e55aa233cfed06ba42542cb93f486e3018c9f88dff1299095e31e861f07ce06ae8658ff51242446a02dc2430c7a1664064861f20c25a0432090cb1fea158c12b848700b60dc445e82130b521ec4084887b219a2334863405b84ae121c83096810c823a1c7fa863d219610342cd859901920f9c4f1805b08ce11eca688091015e08f40d5886b0ae6445223dc0c902424bf2233c5990b3603241f389e3081a02e41b481ab88ce431a02dc61f003a017c02d81ab017245ac88d86e30b5a119c873425788123c3483096810b32032423d8257003a007c02f805b1a9206aa12bc043264608f4a688257005d11ee121859b0c7a1664064861f0c8218ec2048f0d21963fd42b1837104261ec443d85d50b5211ec2ab44878c7a0f8c1f6840d0c3e121c49ed0cb117a24862d690b2917b3e3486593c71fe9048e0d181ad024625c44b6825f047a052c2464123834606b44b881228e2f320c102904c83071c5c8a38569070e) (ReplayFast.packedGroup 6 0xa1e188877f22aa0ce41cb814306d602bc1a99135057617349518493090e3bd4061828717a2355420c88b51ade1b2439b83790de21ab42c38609094d0a1e1bc91550622345418c8bcf17c2144c45486c9042e0a1c3fe8eef0aea1a545eb450b83e207ac5e8449386221dfc19c839702860dac89a849285770e5c19c814306d60c443bf80af06a644d415d824f042e142c5e88bcb1a2a144e5e891552cae4db43fe8dad231e102c90a8bd28a170dac188877f06a60ce41cb8143015e44d415d824f042e124c8aa83191a66030c20c87cf242a129e2048d60883310648aa4493a2aa2f7c6d18d6d1a8207ac39e838b0186201420cc77b1c850aee8aa913500ce0aec5ef8da31ada35040f5873d08320e2a15dc311272252dcb2a9135019241ec249914d18c6451c116826705c215b416288ed154e2fac5978dad15a60aec250d0630dda41a2249d07f0d6641f2243d0230d66409223ecbf50632458a17ccdef1c35050e1888826815f0c443bf8c8306720e5c18880af05ae0944165914c815f0ce41cb91350286199c188877f0c3e0dac124825104560bcc16a80af05f24e445f5830b16de1234a6184bb00ea00c46d682bb1fea432c90586c511a10be619c83970622092411682bd893a086a057c311072e0ce412880c9007e02bc48883ef2721050e17c82bd0286313c24582f3090d0af606486830d1623b20a1c2f90c160ce4b4087290e560e5c18882df090e0af423e94cb04a20bcc0a144878c220ce4394872306220e5c315447d86220e5c19c968104a23e8475e848920c10be6206847d06221dfc5b784bb0c1e184419c9681072e094403382f888fb0c443bf8dac857b0b8c29f86830cb2195c4898489209641dc7d79073057a1f7c3d988431fb9113ea168248887f0924a168250886310248ed441f97920c64681439780060ce61af83672c690cae1af88be85f345542898d34859708ac0a342c9943a2f8c9ed42b3827207ac038871284b74b6c38f41e1adea2c620d2ce3516fa0aac732410780a60154083412f8006092a091cabd081d04263b9827c813b115c487927080c3014c202405b98c6000e08482d9000500d617c8b22800704bc001863d006a0184084805b0b3616642c780c9048e019c8a3821d008243cc091809d08120fc4320863b081a27c43998b6f04b61a3c4e89559040a46847778a770596199c3928f652655027602080c9212a320c1f1809c8247000c084805b048e087402090f3229a014c26e812f0c7a00d4030896107e2069409184a6825f00d4001810900b618f413b836705b20d441698247228e087426e914d00820164097830721e609bca0283f10c82113c23e8ac880c30c943a98003081a042402d810f0b1e091c3bf918300ce13740f0836106ba0d2c169909506920c1c03084710e76393426687d510ca05ac3c68bcf1a8a5ba46ae40358212000c02d803509422ad201ac35d081a00d405c81fd0162042404f800300b6043c31e80c90c3e0acc10e84dd298223cc0b2909521960b2418ec2d3060d0b263cf8a210592175c39d8ec0859321fc3db86031fe90ace001863d056500d608484a100690aee07c8aae8567187c1f382b28213042416496810b361664001863d0192187c3208a9b0aae16a415d410985921034b408599000618f408486e30c3e432c8b58ff4821312f430f831d0c8204241f18f8d21963fd415190b2821304247fa431d87da432c7de8ff5218e433417ac03d13850b26001906085773fd488d90ca85673fd485990cb1e5e3cda084c0c90c3e3e3486590c700764f1c4e185a90212433212dc0350566000c02d859b0c7a1664064824500824f9c83c900d20a241ac17a85350b5216b42d7855720de40848a3825b003e43cca0283290592412c17287ab0f760aea12dc04101fe096c82587dd20e50bd630f907922363f72159c00300b6166c31e80c90c3e41e47ee911b0b5216b42d7906f2042026c55a804112f6349c02c825a8247148c0fe411d872e429a05acb3516460be45984003800618f408e8fc3081a3fec247848d087611840918449218603cc05a852f083a20f43db9398816b000c31e840d091e048c22490c3091a118421d811d1f863fec05a8f3d006e0acc868821308621eb484d883505a24ea484541238c7a000c833840d091e10ec08e8fc31ff602d479e8037056643440649115232a11741098ef90f5a1ed43dc87850c82121c1958baa823b18f40018ffb016a3cf401b840d02460dfc247848d05ba10ec2258461232a430c10987ad106a4ea4169908a800702d4001803582460b641bf4003806a03241598339081a5a042cd85990006190408185570b8e297c399410394a6123a001c1030c7a00d48ca80c90566445419c840d016a166c30f800307ce232c43b887f0f721edc2b28ff71e0e3e8c7fe8fd51fde3fc4376857905ea3f3c248968b1fc6055c5f083671755040e31e80c9056600d419c840d2d02166c2cc83f10c82123c529855714be170201ac339006a102408180b505b60dfa01ac3392d02166c249811d1dbe214422a8034823b5a0431e859901921d2c3b385cb021100d630f80b50566124c20f82d51fc200d42eb8877106a142c08e403585aa3f847d18ff301e60acc8ef8fd51fee103418e883d106e1e1c4108035098e4f9408ec3e71fe100d605a8f07006a047218ecff30ca2)))) (q (q (ReplayFast.packedGroup 6 0x94c049864f0f3e4fd45fc82ab14ba133c98182f881271224021804105b2004c00a8019129a19e40328251048e024c84a8013002a019412896792c2e159c2bc9277048e09dc149810906d20d742b4858f002e122c0bc851b07e207dc25484070906316c347839f15024704388920682f3004c63881790a3e14740bf81de82f30a141f840658b4a1b2c1ae858d079a22fc3629317212a52f459f83bd081e31c40bc85250a361ccc62d806515a11b2e882835d0d8b1694628467985b2004c00c8015129a1224020835d06fe19a416986792d2219f68828c508cf3452c1bf92f109160f747cf466980060942328c5671471184e9f88f9e832f15b40cb458d99ba094412385810479122616c84888a6709440018c6a891303740208251000612241238f9b044a176c10b858f2a4e172c46285d689130374020861304a2091c0018581284619443098393008612242469269091e112c2c683f107fa150a244c61307260004328804101ba094412385810006509c244874f0e420b8c00c8017002a004c1af894d05a631a48a5830b077e46fc0ec85328913000432880dd0082184c12382e304a2000c1c98019002a004c8c191cb0396073432c8733060a1a9c4a6836118d23a1c2448ea30a673fd484290cb081e14cc20283e3217d196639382d306151946009804101ba184c12382510b0208f40018393069628d400a86238af209b2309c32501b9183e59b8be11b424a0c6d1460ba0d23eb48338fd9113241746df8f768c070f6420245399f4a3d9c01c8fa2855b0ab429c45f38be6366c06e8311064a54ec6b645f381ba17cc001861f062209e400083250642329c5b787350c16180c5ed953b17a1182e6a6953b1a8d180e06e8415104a35a41578603208e3a7c3e94603a6aa3d246a345f381ba0c94a9385cb1d6a03741908b6f0bae176c20a8d6b2066411c9aa8865042e019c44e824b0b1e3db22edc5c51645175ea9f8bdc8ba7094406e45cb8e861cfc6b545c59a8e0aac6a744f98e7a5b1450a43b7828a00bc4ab83b709f210122dfcd8d17be2cd41598d788b47030c4a0459d84f250920c1c1830b49018602c80608b3709442ccc0030ad259e2083c453020d138e21d9641239247fa15fc6f7057d05460df815129410dc63828832855b1a4436186690e6e15d4a74420b8ac6426a104c2091fc6082c8268fb50a22427400f84e309ae160411e82791e5a03ac4f594e70f621f5c10b858f00e20ac4156874706e2424c0859081117223146d9420b8412082a219cdf1212d082e7da820b2c1d0e7e5728c29181e30f460d42098ad2160423e40fb86060b82049c58100be024c2ed80fb07ba08ec0a58aac81f71694049c2430bb63cb42ed8fe30126176c2c0859b006e03ec21d8269000607640e59427091e293428d8c5a81f7176c2c0859b0b32000c134909d021e04c410b80fb15ca2e0c1cf8b8107263e141128b5102762e1207dc2690896114c8498feb28464702049c209039607642ed805f01f616642c0859b04d2037c7bf807100860fb401780930b3a10ec62d867d08da10ca2cec20901f6017c021802f0b3a5b445ea459d841203ec02f8043005e166c058808e8b37176c84a45998bb641322c9ce25081d06b6a288fe48347068c0d681de89af00f4aaa405189ae01422bcc5450a7a11f22bbc2a52cad15ce8d388fa8acb10d477793d28a9f2f7456c8bcb1d922f6a297c8fb08f9144e77a8d4089cb1d0c39e8e8a822700e4089875889ab500444c41a188060682043c01f237d0126024808729b1130e64a8518894f159c128449396fe228426784c288cb11942a78d7e88fb168c001859c85f311f417c44878b5a207a220d2f1048d0f76001807707b910662b48a3887bb000c8ab43ab84e24a3219bc16b038e1fdc19b437786ee0dcc1ba8dec8673030c074921b25810cbe2b1831a857f1c0439942bba6122ae2134ca69000648d2110c00309a903765838339198e07cc15d861f19961cfc7e9826900025a0c43087f101ba0c7c1b0834b06be333465e8f8106920dd436492930c4205ac3b6868f0ae9037615d8b070672331cb418865113a1f9c436886103e6187c665873f1fa609e465d83770d2e54e45da84e5221e4d549b390ed026e188c2c8806901ba088448385750f4a1c143df832f057d0e5e08b834886732ed415d8ccb04d20e4c583831f09f632ea15dccc9081a331c5da82bb197604dc5838ccb2a721d0494842bb84d225cc13489c1031609a4371834b063e0e4c4be428786c23682134d50b2c6a567c2068cc6836f35e45e983191ac1050e777822d145d02be1b3836b06221dfc19c8397028602bc1a99135050e27448aa9569063235bc6aa86c90e6e26dc77a80c306f2142c0c581b712a636b4ab0886510d21e3442282bb1aca1a5409c829726824b4482085871ac205d420883a304fe34ec1ee848d04d201c49cf8a3f208a11041d542bb86720e5c0a183110efe44d414389d122aa55a40db89531b5a5584430882906320aec99183a3081246ba15dc14306220ce41cb877f06a644d414389d122aa55a40db89531b5a558443087f12caa0c646aa848f0622452c15a8319299a547a0dbc4090c7e0dac188877f06720e5c0a18353226a0a1c4e891552ad20c6477a827d1ac20a5c6b286a71dde452c0db8733045a28148d2842304aa10fc24783ef02f9) (q (ReplayFast.packedGroup 6 0x5584436880722f60a1e1b08d6a83f30d2407e86a71a9e367c18b83611ad62c14400878d0d722cca07ec2871b3203f406e832107263e6c6cf82871b3203f406e8321072635ac5ee831903da172c89a8e2f044a163c6c59137048d03f607e80dd07fe2f746a780dd082a367a07ecbdd03f20d241438d99072635ac6a780c906260dec6c081171f6a380c900937b0aa60194a24878b1b4200bc3cb80fd224e104c6c9437b850e36641c98d6b06260d241bd8d8b090a42521bdc2871b320e4c6b581e71b3e35ac3a1831316663e6c899957b0fd20dec6bb41f9850e36641c98f9b166635ac6a78bdd062607b41b58da10e7a07e40008d9f09963604276812b06a6356c1c4869b0ffa085c3f88ee50c6a094c3f791b924ce171c25b8d9289970a1c6cc83931ad62f7418981ed06d6368439e867100e2003a143cd9f050e0d241af87011ad50c5615a82c12716356a143cbdd0996145426684c11b42364c1438d6b062a5592143c515099a0a1a28ac18b13ae274c6cf914f10da201c2aa95991ad5132e6c084cb01ba1454188953107fd14566c08d9f09962f740f785150e261c5c6b589d713a60d7c1a583610692356c3038da08e2f0e0c7cd47139b3e03743898d6b114e2862389cd9f0e0353f4ab2431589be367c36983110706037418a8d4f1f361a248578355260e4bd420d870c8997132c264834906d6368237bc2db19551bc63788cfb1a3e2c5c20388b11a0d1bc60288cf9162a3464458895a8dcf568492b428d91824bb414646dd8ebe070c4a7469988123302302c6470ac2263c8ad860510ee15d441a869908390e563e283948db30b5454246cb917e0c9c84a44b18e4e12c22e2c0dd2b6913d623290f4875b0ff41f843a18e0a21b211bc02f044e24da003c3110d961694b2783250642171411b83ad000e3b9479183a110021e3444e84f5071a4b346a845c586d60eb618882370c1e142c79184e5071220043c6889d09ea4b342e283ad1a9d13d65ee8bdf0dea2f32003c0070a3613d2003c6cb152e0b6c986964f0af21b642938525000e0d0438646d9881e4c5c74046cba982000c06e95131e411b163858ba0887b0b6454742638dba098a1edc43d07b5004e00989228bbb004c5fd4583821e3b3a272c74709c910062c184008aab07b46f944ff88921772213c1d909fd00ae0158426885315542144051890a014233cc077186519d694c8aba829b072c0a6438fa4d6117a0fac1f5071d196e2f88ed48ca3184453a45e79d26293a2eec1d90fc111e632d847889ff072c526449589fe12542cfc041186d1256169816f008201dc033844b024a04ac2cf827306ba0da48a684dd17f62d5402b82cb281a163c0018495091a170c20381d68b873bb474e8b7917121cdc78a41d7a09a0b2432793f5139e030c153860103ae2504723459f82de01dc8a68057281a000c54b458d985e0aac608430785820c1a0d6c1ad1fbd12268608fc086b31124254424d99960d741ac96711a020d646948747178e07b41c58d0106b234a43a3824d1a4a101c58e92751a190d66244824d99960d742cf8d2d06b233cc2c68c57133e2674126861f25522c721acc59f0b1a143c911834d1a020d648f1459f86d2332a2c6c367199512262068d24882f0d9c06e435981ba0d64126840d049a2c7406e861f1a5a315c4cf899d1a4a4aa4244424d849a34a46808417163909366808d252446478c6948c571a0234b46928bc72446549c12685d1231a452443088630fe21e5c1a88cf323e64e2c8f7896b022a4ef2126cd2918ae34046968d25178e488c0f3824d0e32483a244c35119e509366808b1d1a52093420bc8b1080e34321d6c0712692070c6c3424d8bce1654692937f10da201c12681eb075a3d34b389244875b16541ae8cca849b09345e243ab8b4a01dc1ae80dd1e4d09362ca8bc682ff29cc5e24179882e0eb2090c5dd1891008e0618ec92d06163c01188608127030c0f887472cae0a9c3fe858f0047463c011824c803318043ba877b231e222c14792e50c65005e6598319175d005616c80410242010c0bc8277002a005c2e1950124ed005e020812104a2091c2c0866902f2006400a801306ba024c1128269129a0da40218065002e41340bf8bf923fe41841f881f7095105fe9e79060812701040908251008605e400a80928243010c0bc827704a60194020803100320054009810f129a04841ae836906a20b4c16f904d16aa0eac244817f1a2512265e48b1f083e01c47818f1d0cea3ca21d5cb9f18962bcc03883131de23c0c78e8f29188a27520bfc3ab099e2c346768bbb06261cf40388a551e063c7479481671b6505e60bc8567008205fc334967882ff05e4020865082f301940208019002a004c128904d129a04842fb95b507d6418c1c78393080e43f445f40938af249da032c2d9091201040328093008601042448013002a00644a682d90cf201941a88121021e0b4c16f835d06d2452c0bc80ef1f0a2de42458a87219905e65aa914b19ba0f343e4817902fe167c13b8253073e0eac28ecc4b18aa0aac57943ab899e4c0a1cfcb0d19da0aac678417f89163e7a0bcc53b0a8a08c4878409381262cfc33983ab2295024e032867905b2122402082d306ba452c2208cdc80cb19e416c801300320054090894d09120104021810f00ca0944b3c856706ba09dc1b4835116aa) (ReplayFast.packedGroup 6 0x380228ac38d193e0b841a88514837b2e0c1c68c9f03ca15941908e01026e06f40e345b58e862e0c1c68c9f03ca0e221c6cc2906be38f45c18e75071a0d9cb2f425b82d60cdc9e6825a8a970da473b4515856a4e2c71041bd9706030c4f280c51cb6485c1299317042e4bbc71081c1037a2a5454c8515193e152c71e832507260d9473795971ced152e0de81c11706030c4f280c51cb64bbc7109317042e485c12982e30706292468d96131ce9145628a836b06be39dc71e873d1a360e220f8c805170607c41b983830aca16d470085b9038e04e47338e2f287e1a9c7c2854b1c4116e606180c513ca428c72d45b590021f9cadc93668acb05ac1a88e208a9707c436488a90eda1ff228ac3631c7a13d661483191ce9119621d856512dd105e1149316850f11a414341858db6061425942bd80b23a8a15bc0772b6907ee0fd918283932c4c0388bc080c305bc00dc361082e072420482bd082e4f54a1d801b056e0d740e48a6d1f0658142fc94790b7a485c0308465039a1104a0693e7047a0e445174465857a006c20b81c906ba0adcb0285f90b7a0184a3c92171f064f54a1d83eb14da460c390821d229a503403a823d08ca074c0ec94a31256586424082d51916596c93d84f488cb51e490b8f830b9a11041e782d508be3b3c28a927b20c9118eab8910525e22ee48a04441921a05c220bc35d2cb210240e482bd06ba59643a9854b0c7a14ec2a394e50396006c306877f0a8a29b42e68349212a0d2c6218ca508e2092431580570d822b04b778994857b0d744a241c994da07244a285ef081d07261f293d507d607241ae85cd057a003c86d896883930d74536801b056e50ec20b89930392539420744178492015c8a6845f08ca431a15bc35d04a9006e253801b0ea631ba00dc4a7003617bc637401ba30607342538a6d056e15142a685b90bbe15e44ae801b02e22b1403183bf08ea47a215bc4a7241a18f4204928906fd05765e88ad902ba2f4a0ebc79f212902ae00183eb0e1603249ea965915a20d9c1f2857f0afa151c2a280ab0ad2163c16a85b5056e019c12190f111c60d441ae8417089207dc2b984b32386074c62f8b550b86075a20bd0950592193c9fa82a920c10ade055859883375afc22040ab800602ac362417f84ee3b920b6c3e7080903d60b68bc501ea3444007835d06ce33fc62a9325049905b631a8d2a81eb03d469186e71a5605b40bf899b1332565c1a58cf082ff05b43738d2b01ea348c67f94ff229105b6007836718a903d658d80f506c233fc5e2824d071a0da406e40f581ea0eac67f40f581ea34ac1c1873d02da315426386f1178a4ca4126416d8706101c6858b1b02fe53fc20b82b681eb13a40b6846318aa03d40cd446389d2105c0b640f581ba0da407a419b8e02337403b817f09d23c920b6c07702fe3c9207ac70119fe34ac39e843b06e62c6c0f2899908c6347c0b686c70e2627d4932819b0f2a213492b923d080e342c062860501ea096a389c4e91636027c2038d0b0e263464242807713ed1c4e230871288c713a458d8051080e346468584630e272cfc1d2906d01be01dc7a34463880e342c0288d191636118c5e2470186ba003a373c369199118d61b4800e8b631b9c95743d59c76309c18c8e7080d7101c03385710c6a2794300861f17f20c447a580c30e0216c41ea806a8e0338fc4a18c0e8c6b3da42b885b11c7e303c716910d1c6d16c615585b1185639a41598e5c8b630c64612925f183515c65c28ae506322da2049c2a901860794957880501261dec9854107820e4532279c4f3189914560078f9b06c20d7c1a5839320620d2477b923b0f7a56c2280ceb927323f02279c8392db913b67b08db5054a2d8a043c469010e4eaa265c43b0a01131621d94491a1d104ea1b91e487ff05ac36487ec8773189407e437b80ea0184207431592c2507c0304017802e323a143c3b90776151c043424f8afa4f520fcc3691905003e1278d6b2ac60a1c0fc800f0513123484a4287849e35ac1438da103f236646cf8741001e362c34a8bdd02720c5c6a78cc90696229c6ad8d3f06ea0d7c1a486bb099a05ac43091390fe21e8414492a4850f0a1c127cd9f17ba003c6c580fd28ad07e65ee800f1b1603f42038b33056635da007c00f17b906ee98a9350801f07e4007835f1ad5003e0078d991b3e03f44c1400f83f2093c3aa81bb06d62ccc6c08da11b3e19c439b81eb00e2003c2798d4e801f0c5c007424f81fa35ac1ff8d9e83f30d240fc8da1049e35ac1bd8d4f06260c549008d80862b45246cc831501fa4abc3ff8893100a1fec3ce84c70b6248f4a988a310cce10446cc810f090a116a1bdcd9f03f236841a480fd049e35ac957880510d21aec18c93251b32360424280512282252c6c9431580a2364a127c24f0726093c0fc8da106920c7c6a78d9f26ea551c6c0424faac607e46d08d990692367c35d88610fe2219444e87e70f1a1cec18a8d4f26ce3db4b7482170b1e019c1278cc8862b0c548a541f981fa367c1bd8d9903f23604ac78d6b07ff0e3459941f99b3e0d2407e811703f2353c18b83ff0f1a2004582828683f3367c1a483611ad615c42628d930296367c1a4837b1b321d340fc80fd0da61ccc2fd8b3319920c84717830d1a7e085c460918f0ffa0d846b5831916090dee1bd8d9e87ff0c5c701437b81fa))) (q (ReplayFast.packedGroup 6 0x5407f42578a8254320dece91161d006e02c914d0746019c84a84ed037a0fac12b845f0996006c5b78bf907aa15c487e840903e25bc47368e3e84af06f400d81bd0ad63e8402c80c9084213b412b868d189212743ab425784ae06f42b58fa100b2032421084ed0d06116212bc1bd13fa0d0a0dec4ed0fc612f420183fd08120fc40de833b0d161a0c537844d04ae45041a1d2f12819095e03b84451206095a19dc4df09ee01dc02c821d00ea4534170845b0f5e43dc23b834303fa077c19d97008687493c1ae8eef0486095e25c800e837b1f8c02c821d09da12f41fe83f10812100c8a68fa108fa0efc0de825705c218c4331847508ee10dc25284a3297e077c399839103f9095e25d8059097a1024201914d074629bc12b834305e611169f8940c8687425403b8067114e0d7c1ae9179001e11c41a481f32de22f7c1a18fc90db9095e25d9095043a019c12b864f088a11fa12bc14b2282578c21b84a5297e095a23fca2127ea0b2406182a9129d11165b7909500ee019c7178a2127ea5bc47368c17088a4f041b3879e837b01dc0de847f14de12e686590c90c4a418223fc0591f4212f423e83bf07fa42548a680c905c213d429f86630cba0b1423f86ff17f207441af84b889eb01dc0de909500b208748a690612196189486496c71dde493c5fc44bd80b212f2276c059080e12f68de8f0d281911f62c5857f2819116602c914d019227f400d83eb281a1164786858b08ea10242ab875712b910ce6bd8d591ad250448628d7a878f1234830438b90ee3f8448d8ff2869f3ddc7c886251f250a0e37d862a84cb0d4461141ad83d226c20c1c4ed1b6237e42768e1882eb0b841a593d2821b003c91d8f9d05060aa45e5891d1a5d025e53780331d2a0b6c2b49679012e02c423e857d007e4c4c2c089cd284e0b7c333858f04e22a841ae88e3097a28f483084111dda2e24b138b790d2e0ae439b8e6a812f169405582db0ad259e41b3847d0b02509c2bc8e95006642541ae8369097a0b541a890f104ee094c8a3864f135a4fd417c84171206103c4e780bd09d222c41f88a5d07961b241e3403584f2025a019c183000600cc01a840704d2160406486f90ad253542cc80ab0a4a14bc0868175035a09949c6899707e20d4c9a29678835b05d401a82690306000c2b494d5284e15e465241758ad2060c00180c90b32509c01a890304d21604471825d04a6034c05e810d02ea00cc292852f0d82101c1a7850f0df202ac1b38247229a0e2c5508271087215cc1f8843b09220f2c1e390970832134c42a885d106a1edc63a81ac88333ed40c98f7e878f193c4e7879f05f249640b5946310550e2e10e82cc852f10cc7da410d806a09a42c085690306000ca6a859929820b7455980070542445c0e9883f05a204320bac5690306000c01a82690afa5354438403584d216040c180c90af215a401a832105aa43c201ac033080e00cc0c180030aca10e4242834f006a163c1c58b551dda27849908175187e30846188eaf180105d699080711c861ddc3c68817078e26cc92e83a5139d00d61a78183000600d427a8f9b016e05d420c9627006609a42be80c90b1e24445c48565080e2de474e873726520c5caed829689eb0d3c0c180031f3605d42bc80ab24ed05d68a3817488330d3c0c180031f3600cc134848506d22b4201ac0330306000c1348035090a2a84568403580660e2c2038034871700cc0c1800301921be4134859909ea0dac1a985250ae632c41f3817c806b0d3c0c180030cce163c01a8b55052e15ec18c8c1f17d2235c60e429796ce36e47188929181900d61a781830006199c2c78b55052e1cfc01a8885111a227440386b50d2a49145b58dbd1252304214bc2970e8615ec1c583190d2a30ba1c5c6b5114a201c1c542979c8a370c14b8c14869f00ccade8182806b17fc20c40338306000c1a78035006646cc7ce403584d216640c1800314de1604064856929aa15e42de403380660d3c0c1800314de123c333858f006a16e4b13935d0b662e2434b91a08b7300d401987410b1e060c001848f069e199c9ca88a310d23e6c344836716f246342794035891a00cc3a0858f0306000c537848f26ba0d7401a800f0a9e3b248998d2e806716e41a78183000609a40198b771662105c1ae8e4e806709a42c08183000603242b494d50af2166453780330b7b16f415040338b1e060c0018a6f091e170c6f080c3091a30e4019935d2266381a2e1c18300060d3c2c78a6f091e1cfc154848d17da4d748998da88b73060c0018c60869f060c0ba85b90b32060c001826914de160416a886e82eb060c001856905b659e2019c2690afa060c0018a6f091e15a4a6a871512ee583439f8741069e29045c98e271cf605d42468c3926ba00cc70345bd83b2471424645b9848a41322dac5ff2312496226bc4d71f4516662b48edf0acb060c0018aa08a97308408b8c988a2b101c1f04183830615a416d8a3889eb11541b58ad088331cfc319438d8b3210621b9c40d06d2000c1b095dc84431bec11041f181ea06f600781bd06ba38f20dec4f51cea30a428a8e6706e60e3464f87430b6a2004402889d037a5a1c1b4858f03e239da28ac37317060e3464f8c291cea1d0c2da8801100a1ff43c6889d0fe2152c37181bd03e2159428a810f0e5d15962c78e750cce511c2b486b71226) (q (ReplayFast.packedGroup 6 0xedc21d83f709160b6c2a1835d052e4fd4327879f0556479c2678a5c876f1ed442d87ad106a0edca288fb31efa5a9484343b7a17e3eecb528f8a867b12248678ff91f823e4455f9088857f0744010802d0a36101c15f8277137e156215fc3cb006601dc15f9065067356f47cd42bf801e019c2ca8e7d1f3a2cd46a08d7903d60ce20e8c03305b6300a0d7c2db0d12122c1c9802d0a3600cc601836900ee10fc02d836b05e6320c007834908321132010c02d0a361494019821d0192112432b802108d65b5c0d785450a7a511c2e0847b009e1bdc4868c03035106be01980771afa087422496d70a4e00842358657005a1494019807701925a3402b942d00b60e4c601807502fa06bc2ab868703a20d642f391710352035c661836e83a313fc23580330e520bcc315861b11ca12ac0d441af845a08a41418ad0805b1494019821d019205bc2b5940d005a00842358edf12ba0afc2c28680805b146c016803302de300c24a817d2d5e503410b83930ad6040c03b80c9080e0f942598f0d13c607441168229238a06bc8269097083213ca0d7d3f50c9e273c16480c511620aa43e5833c805b00cc0b78c03072650342b584950206146c2928077080e0f94786802d090a06bc739847f11a6220c54486a926623e6c10d41af819217940d7856b0d060d4450f8556805b1254019816f180614e408185cd09161bac1f485f706ce0d441db84230f3e2fe49fa864f05f212248ef82ab0b2a18a42af802d1e823962211cfb5052e3dfc84b819315f50fa6081870b28890ede1fb906315f642947d643af8b8214521d4c3b707b2471219ecc171c660acc72342f78c4a2332110c3ed020608848b683732ca908863a580c91232088434380c912320bdc19e43a186fe3c3452d433d8206016c51c8a828443088465342f78006040c54180c902065a04342840d2a5106ee5b78d7b1e2635d48ba81bb0ab507d63a9848d02961a9c20481f50c7615e41b9873306ba001c87e914b067a0ea433041f580ee0c7c246846121fa150cb89836103e906eeab088670ef206ea156c103272108d61f2823484cb173c15641a9838a103a0c6c44f00ed050636c848e8267117c7678bf881b72dbc6d6851322aa21cc014405b80ee000c1249703028201dc0018c030492015c8a68103081a036c84a90611f1a02bc08486430e6a04cc02d827706a20fc4a02818d0f3e05367de8193218d04ce0019061212a02bc5b781032722320c1a48dad22aa3ef446f81932ad2144c1bc813281b7040c03b800318060504206848f1e9e1234124805700ea00c48a680670812036c02d827706a20fc449f83af280a108c481868308b9036e24780030492040c9c8814d0212281c0d48205190608a406d95832a2213dc0ec87a68353123c0818ad326ba036c0578a92829b3ddc7d6904d015e320c1a48ad30c39050603b80030492015c0819655081a03241638d4b0ea65b3c204862b1f4241843748f0f009d036eb0e8fb5212a3f8c247821308761ed484b90ab1efd016e03b80db2e06016a06dc40d16de12ec03b800302064e440338249180609dc02b8075229a00c41328179031a17b412e82930e6a0ddc0a695830352418484a848127ea28843cf82f901b610240998ca902d6070c0a0414d820605e439a827704ba063425d80032722595430f8131029a425406dc37716de02bc9fa8a210f3e0be48308f8d240605ac06d83a0829b04c413b82490526097413c82532c3a085c25d848f2a2210ec2b68903029a0ad41b382f714421e7c17c952321790bde5b78fb5209a3f8cad284ed05ed099603b80030206092402b914d180609dc10e9147081a13d414483e904c913d608184f52a222b4c756854d135913d67fa8f8d0206187c93b85a9278e432a17bc389250a20045fe91a905ed13b685e928f2a6221948d482f717ed00a66b68b351b3600a46a044b998a62e7a1e2c48b1dde2fe2175c3c510010a2e36488b284f717f48a1418d80064c1c8fe4179800647f2090c0c30ca61fb43e882eb1181040e2f7810307d605bc84a83e50bd6103403080af218e304c925836e82070a2c2f783ef092a14e431e816f00ee09241f583e50c7e18e40c6861f0bd217ac20681030ade08a44fd84b91fee42d48549039219e3e3c84b82010b6e022ca3b855f0f5a3224405883521a6048476f93e527fa0b5421d90bf02f209ea25cc4b91f7242442768f88897312e47b38f7f1ec63dc4057939918261eb42488550897312e47f18fa309db02bc50444b98972062c0c98c131f563f0424889cb28ed12e61a4831b015e3a3210dcfad1eee418c82e916913023f62081c63f0c721034081821a851717bc0b7866901ba0a2a15ec193088627bc44c428b831a0a2a01dc20f1d7200ec7c8418d82de1024786837f081201dca86816f1e1a318a0a8c73308de0af209ac03305c104ce90188630f2e21943c6807102a212e40ad80db0319004609981350021132e06d819304b512f63f3876289731f1c0e0949e894b1fcc95244a38e4211ac53c449d82de31b223fc67f1f0511f63de91671d0617349e64477a18e0fb47c6445b892259342d084c118b10d061a086e088b33f247d7444da13e414c31290a0888b4c5c93b44218a2640ec0db43d58e8e172c6b643bf8b2a0932131c26303110e462ae93a51d710d0e95a87328677020497594e081ff) (ReplayFast.packedGroup 6 0x40c1268ca1081e4c5c0988345072a2b3c6748ca915fd03fe0688103082e03fc11d82290b1616140b781030bea31bc02b85f701a206bc1a8835d0eae2bf42dd840f02e20f7c0e984b31dbe0afa07fc16f020617d4637805701a2151c11e82730ce60b1a068c1af08820344116816f04760b1451140d1888206bc081816f00ee288c16182c504761614119858b081e05c406883e901fe445a220c1af02de277220bc235081d0d360b7940f0469050e0b7824902864fc21a2c1030b4a05bc643424f83fa0d140ef41af80c205bc1a6824f0492085c0d781030b9a4254510864f27ea1d1499982c9058e09cc26d424f80c22dbc9ea85810b1e06bc081816f0b9a42541278a210c9e3b247ae82c90bfe4c5c4e7434d835e018436542bb8c3650520d7c5f5069a0aec0d7840b80ee3e7a0d7c16f05760d3499883eb00c241840d78f9e85770d340b790fd08160924998822d23d259fc2f282ba881705bc2f2906108c64c5c098414382de09240a192f0869b05bc2b393d513fa15e431b85811cf2076420b424f8ace163c1a6810302de17342058aef17321694127806120364fd430086751695105e081817088170d3403081030b4a02ac9ea85810af2093c2b3816f27ea102c1238913296e0fdc18c914d21ee48145b4440b82062bb42d280ab27aa160431b8579049e159c0b785cd15c24fd486f824712264bdca5b83f70c02453487b920513c90d365ca841716320d34205835d020605bc727933114c1105e205810317262e542ca816f2131102e9ea834d0b020d740818aab1c9d0d3658c810317262e542ca873f02de173420785f50bee2e5c205942727aa093c4fe84170b0211045a381d90c020c343168b53110a221c4078697113a1b2435e8b61069a2982205c10317262e542ca9064858f040c747840e83cf040c16341e18af209ba098c0dd02620d7466e942b01ba04c41ae83690a0659dc4c489850816565c0f3413181ba0d740f3840b03c204c415280dd06d2340a205c0dd06ba0d9c28a41e781ba0d7406e835109fd078606e835d0262093415480f5054a26444c68bbd1ace0782098c0dd06ba0d9c1b4813121f2337a098c0dd06ba3374081840b162203343049677024e163c1b3851506a213fc0b583690a061b2458781e7049a1d0c56b90f924224c943d18801100a1ff45898b0b113a4fdc13f968702621a3c27b8a71090a55c42c090ee83c310340f041138e6e044a13fc6c906f21fc42ba827f254914566238c4b054a2bca281cd0319c20a9458f44ff99da33441528b0c89ef269458a44f581fa5c4a278ccf905562c52276c13d030e180a26bc37901861c12257c015120a0094281431796b2135c2578317173a13b42068b9a89db229434b85951549135e257886d173a2bc4ab08b9682c32bc45ce8b59062e12bc5ba8833114a1554400878d026e07b43a186f51eda2e6c0b0810307862c7ca9d8b970ea2102c0bc8b7d25022d32265c5ff293512be5ce8807095e2dd42aa8af0895f0d7459b4317973a0c5c57844ad8526240a252c4ad09ad081619085f3016a2ecc03882048937433481b8ff523ee3ef2244c48508bd11fe6408c8f175e1a6c659447ba0be580c9fd43a984261eb440583a90dda131c81293e520e10ea610987b110f64fb4a21901e819303241d4445b81921a82220c0c9088108de0648236889f032434041978192065a056c0c9015911360648a0a885f0324217429f81920a7a21fc0c90cb510e606489f28847032474c4419819223221fbc0c921e10606064818087d303244ab43b781921cb219ec0c912990ce60648a76857f03244ec423b819224e2027c0c9009d075e064892483a3032498941cf819224420e2c0c90935061e064890c82ef03240bb414581920512017c0c9005d04f60648556822719c47744087888e021a07ec45b1a42168468e403184761a9c480402d805a0fb40108077228e103420384f107d613bc1f184d909d22b44a2394f903b600c493b833920c100c621c82db05be0e4c89a906116aa3fd47de8f8d212a08049cc8c83139e1e7c5fc93f50c9e1eb41a888b1022e044c1bb82f914ba34dc5fb813d099500b616d8021294e01dc02d803101fa00b40c38c8326623e6a0c3c02d281a015c8a68c0301fa00c401094a700ee06bc9988367030e1e7a0d7d40d00ae4534601805b06ce13cc0c3c14d1f1900b607e803100b60084a53914700ee090c2038187005a025c7cd418784d215f42bc959d0156529c0bf83f104a60f2c1f081cf030e4fd432789cf19060aac062925906ce0d4452e882b03ae129417c4187a94e29f497b8ea91f3503f601090608063008484a402d80b608748a38077019200fc601959d046d008616d803103a206bc010802d0a3600cc03b914700b650341c9843f038a0afc89f8295271a05f40c3403183a200b428d83f10a4a00b40198643121607440d780210a36451c03b82bf1402453401880fd067a08fc14e86db0ab10cf629286430a4e146ca068393266208a419e84850d521ccc1d784af0dbe19aa19ed66117f2413207ec3f7091203f42ca95952a4d00c620381d10a4a00b40198643057e28048a682770ab2124410e82d5228e249c01880210a36143c19e91df1ece3e8c7fb8ff31fc2064c42b9450867b00cc28d802d2c3a00840e8827705aa1564248833d02fa06bc287885f0066))))) (q (q (q (ReplayFast.packedGroup 6 0xcec18880032d0207a439a8a8d058e081c206861f0642092c4a38b6f042e076c19c8367195e094c1a8828d042a1e3c28c953b174e24b460c860718090a3618d953b051a2d1a10ac003058e0ce4b4081e90e6a2a34081861f052208541a28a590d362d4a1a2c37716de0a340618df7191a385c72981370d92096a148cb6f0a3254ec432886114b21f9c8c780c305221c6c95c8c7d142237f219cc9d12ab22ecc19c80b48677081c3344339a08e27a46a3431b9b822f9c6e290471b490a36a9882a50f1e36a434d821591b2378a103c207081a016c102805b0622081c2068003042a08cc0dd4215a28e081c081861f20ce507c7bb8fd9278e16bc80e4207842a040c30f82070b523ddc7ec93c720cd0a260c98894842b040c13b8ce302060fc4206805b05b214e416780d1042a123c24682db15ea10ec23082070b520a247fd8ffd277221dc7d18ff3106a3ec49fc428981a2040c30f885f11a21eb486c8fc321861c0c41a8fb108390856081861f040e16a445e420b8206187c49e4207a28e49da068c20701a104be786812e840f081c00181030c3e0f9c86a90b707823fe2103c0030206187c10390d51f2242dc2d693c71ff1081e001861f07c6081c16c8539219e3fe44e182db21ad0816001800104660812103c003020643520dcca17293a092a0cfc1b90c2d034602d866881533cb4054815f01a106761f1909081a33f8c030820b2136034402d9147209a28a4207900f07e64c5c0cf8f7f04ee08543d687b91016375c8488f430b920f8c1fe83d72ade425c847819d12be119a0cfca2900b6103c98b904d007e0f9c0e2837a82bf02a4796815f01b700b484e840d01a201dc826839301b6081a0afcfe31e5a02a40168511213a1034203950d211e163c2749097145241341c9900f212a12141e48815103621043c9815f04f2067a0afce9d1dda589c0af83db26f1081e1b48d9081b73f8c2888243201e09e412b819f211d034606882b7213503467f18203209a0374121900f1efe17342b1917f0f5a1ec43e187b9101621ec61d902701a242441f8832f28fa062c1c984ef09d200b41b7859f2b010346b69908f0b3a2582054cf2d209a4264068909b0c4a3f8c746818d1f6a00f4a7387ad0f6a1ec43ad877110f64ee4a33853121220f9c1f18f7f212e064c04480a9213a002402d80f504925274847802d081e0fcc1d984610511034606d80610726040c84c8fe30b2a0344b3840db82063f8c07a80d184923a341f783eb07ca3dfc84b90910636064ca168fb481131bb422180fe80330064721406d862238ba034c60101860de40f9903301a2439476480db10c221b4034806d231e468c46085af0102081c044816706ad081e377871d19d600443e04167818605ac0b3828c8387165439f81c3111a229490f41c38efa1e4c72181c326710306266851710c6224c3cb88610fe221b439d837527364e2c0b592b10d92459c05086f30c92081c26b80c10e390cde0f88c0f1162306a060c0c106750cb60f888b1080e35c210dc35b04350cae30f83d4862b007418a405d83b20172163c1031a95052608181488577040c7bd42b782062a5a027c103009d09f639584a284ab0b6c1c64013803a004a00fc01f0bb908d608189668467040cb67421b820647f20f4c1030c8505e6081817883ab040cb2a41c584fa04c209fc53b027d06be06e8678809300dc02441a39e462c9a0d0c5a51ea506161ba833682e7163457340ef864203ba02ec05d034105c60ec81d4829323d4030414382ae4eb20a0c27114fd04a685780dc81ff158c8bf845124a503f625891c281f707a40f28b3081b7207419640d59046077a068c7e52d0502ae641904c80c3034405581031742035405580d102065964030840328a9018606a80ab01a2040c06d80fb00c21d5c0b7824902061afc12a8129028503ee05580d10206596406a816f01b6092427092f11f060fac07d8495158624ec17993f081f705bc12880db81aa02ac06881031f06596420780db1556485c59f8129127608d40a580fb09c20fac0c2848f08ba068c06e80fd20c503ee055825481b702ac0b789450156034406e810301aa55c41f5840f02de173406d906301fa49347c040db81ba2774195904c81ab03fc15b80ff20c2040c207816f049203ec06a83eb015603441f780ff1d1e3e0cb2c8d8f152205c42768723094e472c826806701b503fe081840f1d1e02ac1f783eb01aa05bc06e80011f3609240b8806101f6363c54840d587de02ac081800f069203440b785cd01aa03fc06e8249044a3e74818923b1f3616543de81e91eba0d2c3008d3081ff0fac1f295b520c2125410d40d5820605bc06a840f01f6092415b40fb9d1e02ac06881032cb20d3206ac0ab02060344b2c816f01ba0004124840f02063a3c06a817081a302ac0818a9702de0344055824901f600040a080ff087e4bc20a0c103081d03fe0558001020605bc747817102923e6a07dc16f01a20504081840f01fe3a3c38585e10be21bf4383862b06720f941f7817308b6092402080fb038a0f1a0a0d5b501ff17842f8816f01a2092497883b70206103c513816f0492018c97889130575034608185a5015603d406e83bf20c902ae07f80d1035e040c0b7836906a20d743ab8233048e092424a93d5015615cc170814109be123a119c35d06ce0d441b480ff01a2) (ReplayFast.packedGroup 6 0x449480f4055818602fca6f404f970e030c06289e5242e397a026c0030a39012e0018e9d1dda2adc5c4404780061692018c02b1eee41a416e8f21000600cc12880f520ce45fc3d8887b0f5a202c22a80330ac600c482e85ad065e28cc8e785d90316479c24886e329e100c60199065209a1ee41e1905b293a402c16b804b04460b94824402ba0ce3c8401b803120c61bb401593ed20b900ae1e590670062418c3768f21006e00ac2b0866728a640741f38f7722fe494c07f87ad0f6214c429a91ff0eb621ec52b88cd0e7e446406584ab1df2122c143852708c211b482d83c303be01341d980bd0b6900c6015906707da3ddc01883e320b900c628d82a28057112c229843b20ce158483189c720bd000e04a804f06fe011c027800300621024786802b045e02b2015c03108123c340278095055a023c0238103005609dc001805b00aa02b609895b480ab097c2579117120100c604a808f008e00ac081835104ee013c001857900aa498412f83dd0b0202542068003091e123488e803080ab0074117826e808f023c1ae8003117e000c8828095009e040c30f8f2d008e015409380df1e3d011e04a804f1e5a000c0158217081a5a4482680471efe3f8c512811e811f000c047409580060254193800306ba023ea89808e812b0834206802b012a0b6c16782d9015a3c2477584bb091a082a056c095081a0c7c10683110056000c16782d91e123bac246912b042a27da04ac02b012a15e40018103015a04c49309061003a49dc00340ad812a0dcc18f8311081a000c32096210c220c04399802b012a0b6410680450006302c2bc82ff063e103465783670e120a4c1a081fd0a110256106800308123c34ada81310006103410684091e1a56d406e802b195e0984117823102060b6c7cf856d0dd204f2047c00301ba10341268b07198e1d0424b869880ab00ac50d404f800601da015c00300ee0154027802b05b6000c1f3808f0262037413c82710935023e027906080ab0b64015404f870e00ac16c802b07da000c027813105b6040c30f90631f5a41a483382f51fb1013e027802b00aa001c320863b0006086c138840d016e19cc3288e7f1f990156015804f05b618ec02a83ed08be498c02194931f990156001813120c1013e001805503ce04c4027906080ab1024027802b00060c9c7cf82cf15962b32027c40d091e00ac1f6809500aa023c16d8103091e3d3c3a9848d08ba10940274095881a123c02a808f000600ac246832707da102404a8f0d08d23c24168845c812b000c2e240558056103402a840d091a000c01583270d4e08841b395a907da0f9c2048f0d16f613d202ac00306c6025477f402b80aa00ac001837f0b0209a405680af0442027c0818f2120d2419c12695130d620d7425c90f9037a107c03886ed06a23c145dd40ada09a01561bf802b0b02000c09880dd00aa09c4328405580560f7417d8054812b0fb40fa4055800604c430894d106fe08bc87480dc80571024015837f1e1a0ab40ea800300aa04c428381e70c2203741ce80b7117e39fc7a8405b800608e202ac43106fd00ae02a9061000603dc15681d506fe04c47cf81e70a0e441497880630ce6230c979914b0056052c056824e80ab01541c383dc80ab103420483a08007000c02a8095180619a202ac09500aa02e4101812e80ab0154097859f012a04bc4fc823f0206000cb0e83ed081a0154068861f091e3ef48308ff5218e432c01e94e713861eb413882db203209648224055812a088404f8003055a0154021805b0cd2092c18881b507ce10341f697032b6a0b1cb4082050162053202dc09500aa000c16c8c0280ab025400182ad020604bc01f805b02ee451c01787e307da015c02a80531b96418420683e7091a2dec2418207089215b409e88130466069c0bc80ba834f069c04a4177843a04ba02dc12f02ee02548a3968100060b1c20682ad020650e402d821d091a1f8c02b9579040a372c10384491df215b409e80b902f307f41f3826311d105de09780950006300c04a83ed0e9104be0bb8003081204bcada4177881219a404a840d07ce0fb4b408003058e088404f82ad0622081405b80b901622e340a6cf9f2e262dec2468bab1516245c23381452c720a945068483046e10446ef81e9061e31da04ac0950006092c21880950cd2076c20685f3020609dc0ed82610c2237fc001809504961034b818f9f091e12347a7911d053e496c11b409583b610340a6805b012a0d9c2f94095829a016c0ed823f22de14340e6809503a61844500840d02ee54a20a6c1db0006079c206805b062205342f981ba829b016c0ed840d047e4c5c3088a01229a14e41888103000658740f38bad00ce05e439a827901a2187c49a82db059e05341d18b3f08c20a34507848f087a10ec1f1829105d63ddc83389b520b90bae78582eb07110a46081861f1ff63fc41c5915a851b14e4105821587c6040c30f90cb1fea2484468420b8206187c86590cd218e270c7fa414d8006040c2b6821d03b6103498b916f0a1a02540ec853902f209e415680d10c3e372c09e927d040e41847de8ff509023e34785885f0416192ca9d87b507c6124442d8583218e05342694207abaa12320edc33b03b6081c0018e4b2b69076e00182c702061034103833b03b60c84125821718fe0ce20f4c731172d076e08183f10976)) (q (ReplayFast.packedGroup 6 0x19f2013c01d0e9a009c0e5814b091614a2037c74d2b5a10e2013c02706160b543a6870d0cb20074655959100de0d8403b830b05aa25bc0f883b103923c82037c02706160b543a6870d0cb200746559591044a25bc1b0840704c6150c2459060804f474c35286a7004e48d400e848b25e2102a013c22523a6199c353821706d20d84007836b1e2e0ab4013924510021ff444e918f00de18044608b3511aa2cb2037c00f1a7223546a04027801e0ab45938d331ada030c3e5401d8d120072012c2a105590076275874d06d60d84203801d24c612141b49263104600948c092130bc217c4092845d020a10aca7d813d004e0d54513858901390076203836109d61d3400e80e9091217342f085f10bee1bf41aa809d11a604f4529800100dd02762e682bb00df003c0ae85bf0b2a2384939401d86d20d8416c806f013a17842f886fd06aa04b400e82bb02cb09240d0401d803a101c3a688d3027a1b340d7825100ae01d204ec06f09d60b6400e840706c210ec3a6870d06aa15b422686d10d9e04b452882170ada3414156906720c641a482690650cee1082037c4eb05b2101c1b086e3013a0adc2bc821714524c341aa812d14a2003c7e6951920ce41347909155084201bc9f68fd8813b0d8427582b70af2474c1aa82d314a20c241a280aa803b101c78684eb013a00748a383bb237a1214244836905b22b1204ec40709d61d341b5816508ae117c04e842508ea059c90985f10dfa108a0b3c36925f9027647f84010da602720b2c40706c21d341b58823090a23fc5a083bb0daa262a090c70d23aa25ba074c4eb0e9a32ac955845d121e0e3a073c0e71c362dcc0ed840709b238cc60b81eb024203a40df816502d612dc64883cb246e20b43c68d6d017205f4087870e81d305a45b98c1703d6039c70d80e91cb21b240ed8739080e38cc2ff80c506ea066491b9311105e04e43558e470d1e059a0ccc12116e6305c0f580e91cb2101c71980c501ce386c1ba849114d6299c0ed83cb160632440cc8e3f00a2391c09c8371245d066606285ff03d61b2439c84cf022e3d044e2875d2606173c2e8866d0f2a1e6c0458f1b1052221c15487650c6505a60908b73182e07ac0738e1b01d2396436481db0e72101c71985ff018a13641ba8dfb026e05a472380511c7e0664988871d07961e54581875d192106660738e1b02d632441b38d6c82d317fc0628c9b0d3a05942c384b710620662090cb73080e38cc06281db024237ec0b480511d5e391a0b4cb73080e38cc0628c1701ce386c0908dfb1ada01c40f58e3f02d20d9c648416982d6045c40641218e4e305c2038e330242391c0b3cc17049a0c840a58b73018a0c347178217046e37148918e4282431ca43938b7303d6031403882b3049a28ac11b831125ed03a61b48d6c81cf0d446b640a385ae18049fa80c305520de405187750ef6463c445828f0c6615d417686af1bf5028e9fa80c305ae0aa472140938f3e2d5445f82d70c024fd406182a906f20c440498c1717ee24c449681210d2e203c0b485a70ef21f342e780e701d2028c0b3412185ae18049fa82a906f2305c5fb869702410f1e52e8e091c1d0f0e1a88c82817f1914b6d40bb990644d415640af80d607c201ec6ed007a135429a8f5a812302ec17580bf082a02ba046c0910162023419742898ac20a22018c0311fb10526a3f91470291043615683930219044e2c0826904820894089800f055a0e2439f836107260d2c1af82fb247657b41a4922902d613344308d970fa9044e1128243074215e41b4827704a649dc1ae836706a2026c17a824f046e0c7c0c183f102d61b24089916704c613a411c426184c215221e0d217011d0efe1f883b987ae023a1dbc58f2b710ece1908eee87570efc07a4003800611fa196c00306590cde0018336802f000c00b41a9800606a21d0c00309390e7e0018aaa873b000c3f5410d8006043204bc003012d060e001818283e3000c0f840f5800603d20bfc00302fd0e560018c6e871b000c1dc438b800636420b9c00302e50dee001837a801f000c007438980063e721c3c0030bad0e0600185da86ff000c1cf437380060eaa1b1c0030c1d0d6e00184e486af000c2a7434d8006130a1a2c0031dc90d0600192088247000c091433b8006164a19cc0032cf1069600181a48347000c0d1432f80063d5a193c00324f50c7e00184f28637000c3e441a180060682187c003284d04a600181288603000c7a642ff80060e0217dc00320610bd60018b7883ef000c0fb42eb8006481a172c00307990b760018aa085af000c32742d180062732163c0032ce10ab60018f9a854b000cb6c42918006549a146c0032c9d0a1e001966084df000c5c4426380063e1212fc0032c7d09660019626849f000c74e42398006393a11bc0031dd908ce0018e048463000ca95422f80064d8a111c0030ead08860018aec8437000c5b1421580063022105c0031c5108160018dc28407000c5f741f58006376a0f4c00316e1079e0018b0083b7000c72a41d5800638620dac00317fd069e0018de682f3000c5cd417780062d220a6c0031b6904be0018de0824f000c63c4103800636aa07fc0031c1503de0018a4681a3000c50140cb800627fa05fc003188102ee0018e56815f000c70640ad800637a204ac0031c3a2d941558e2a811f000c207405ba886) (q (ReplayFast.packedGroup 6 0x202c3db887b28d60844a2185d91fb63f442d483e7088a0c520dec16f0ace125419c41a1834206f20e1c4a120cd06f60199069005700ac7ec41a1a0ce00cc00e94c100ee090c26e8393209a41a483186ed063a0f1a09dc00f1b46367459b83a71a8503ee07d8bdb22ba2f3a071d36d01ad02de1569066809f0d048a98a64809b124c0f882ab1c7100be0078381052204ec1c3401f81ae0b9402682c706364c94152401385a60b3c15a801d03420dbc1388275016e02c400f82c5058600bc00981bd009e1194b20822b0261013e8ca809f003a06fc83490671f5a418c376805b170e30b40278e4102ae0d6c071405b8dda143c1c7849109a2216443e83e700b506fe00e818304c60c7c127823705ea122422e938b04b210446af87f4837b0b0c0178013056a00748be904d0306098c098831f049e0bd424481cf2716096434782fd0fee019c404401f84e20b4c9e986d912de2fe4826826305ca06bc00f9438835f098c172801f048e0944104802e835707c47118e1316be0aac82b41a1856a0d4416089f91906003c195904d0ba60e041c382910b1e44a20ccc367001d05f6030814882d3018426f83be82032dd45b684c715f1035e07a830101ae340c00e8cfd161e07cc0b483a3037a4ab206bc0d7161e03d4126810119f22ef4886840719e9040606b8b0f01ea09341808047177a06f403b84fb1eaa33942428cf70ce20bcc7af40d799fa03d41268301161e3b246698cbf03e61b8c08090290bf6023c06b921724de094c1b38fca820332fc08083671895040667e80f5049a0c045878ec9197e07cc371834d10c6224c3cb8861132202741a88cec813b13342e8809d22ce040474140e982d61ce426680e882d306f4587850f0756011c7648cd3067632fc0918cfb00ee3d6426084bf18960db46814167864236920b2d1551906003c19591350242144a0aec1e503c601b20a4c3ad011d04f62038dcc825b214c47e40cd8446242a045d0c31e7a43547e1815921b101e61af834903560d84021963100f246041a5800f0086418404f80011f9a57b491d8e8305f501b60a4806d01162bc2036caef04422b843a3815d16aa01b45748ad515b2033424f92af12aa568c12782a515ba0c448518e2f25ea2b8c573825d0bfe04b456f40cd82ba2b54570806d15d21b1c5778b55019a19c477184f91d0a2b9c127813d054903360368ae902ba2b5426084c715d60074578408b86d22b62036cad904420594578873900da2b6c300849102ba2b5446d88dd02ce2bac1ae8ae116aa093c957926d054e20143fe85d10b9e20c48c787f1080e2b8c06692bd2582022c1a8876515be1b0c3d0864d0669059e036816515e20d740ae8ad515c2093c216416582ba2b5400e84fd15d608840368adb0c020d94577824f2ae501b6036836915e101b6036816515d6101c571815d15aa088457784cb111a201c957835d15c101b6110816515d6101c57185ff0e722bbc0368ae702ce04b634a83750d921aac2c3882f10923ffa036caef02ca2bac0ae8ad500a22b94267867106ba2b845aa82a5043204b40368adc82cf0d4456f416582ba3a2456a835119522b7a0aec36715b105261ae8ad8827b0c4471793f4825b3bec10f41118b2a1ce438885550e36200c871862681d303a408887d482430aa430087cf111623041db863282031a4c348914281d3145c431879703e6030408a91ec813b1fc43a292b10d924e2c9cd87a122ce19bc8d6864904f501be2c885fd2105017e364816b06ea017c17782e9038e0fe202fc6c906ea194c02f87f905ce4e2a02fc1e507fd0076277801c804f03740d0401d804e17dc013816f0726027437e870b00de040419f812101d2149c0ef801d0e9a0bfc0008025025211e4239805f12a24882090c35508350406013809d003a04840808001087e122a080c1d903a6009c0b7839300de007404e85270e160dac8ff92252d7604041698f2104fa544c513830b04a2091c14c8a9c8243009c0b78393065e03a6013816f07260dac00e870b00de47fc91296bb1e4214cca89406f803a01ba04ec0270e9a14a4a5381cd06d20d540a4832f20c101be6b1832d1655009e1b0802705b60dac013801d05b20274b46828d0622101c78680e906d201ba074ca4306d203a204ec02706d20b6c16c874d06c2474c986809d062201be00e922500dd027601281dd068901be0078bd51b062cac14381c2804f00743a6836b080e02741b0806f03f204b4013801d0e9a3bbc245812105aa29f2096c36100de009c00e83c506d20a1c830406f804e00743a6836b080e02741b5801d06c20da47da80e9025a07c41b0836b003a0da47da80e9025a01bc595412d9f6a0da409640e9850e0e5c1c3406f9f6a00741b0840706d201bc074812d948a0b740b240e9866e070c71f409d86d20b7c62e937b07e901be3a3836b06c22d541c28407003a49d4862854b1cb9009e013809d01d20d843a6870d0d9e1b543688cab261a474c00e836b0dc60da4528812d045201bc5149121019e320c1d7909b1fc63cb4815881e825b0ab42718349001e27946b183270cc903a6013809d05ba1d340748227050503a601382dd05be03a43a686fb11a6007411e81fb025a0da422786150e66426409e859503e20a5c2359094827b0a44826412d89164252074c0270e9a07ec0fc409d8e9a07ec013804700ee) (ReplayFast.packedGroup 6 0x1fc41bf848526464a94129867281a301bc06b824d063207b407a813101974314a0840ad849a01bc06b86d701e9027603780d701ea068404e8b190dae093204ec0d713060932013c369004d01be5da835d00de2f0c15280e280df2ed412680f5003a2f2439c806d00de00e41b980d70aee200c443898680df0dcc06b806f003a2f2403680f506a20d9c5dd8b9f0d9244c4129921711622efa037c37305490146b418869024100e602881530072032c4f2805100de36f46e2848517ce081459e84fb015a36942038cac80df00e459e805100de2f9c09c809d01a1032e21d806f0072014400e8205167a3714adf80cb1b7a2354451879117ce03460f580712a05032e01c8d3306ce00e459e8c7303ca08146e2859500a2007421d95bf00de371c39c80dd17ce01c427d81631b4a0c44ad3914b119e053204ec789013a03141fd406f80722f9c03789e5007234cc08b836718e501be01c8be71b8a01bc056c039167a081406e84fb02cd01be01c8dc5167a2f9c102805100de12146de910d013b101c6dc406f821e0374037868b072a00b4028406f9f0e0146028806f00a200e404e81071b8d02760658051807204ac6e0403980a200e40688bec80a300e40368103015900e60568039025e00745a686d71bd500e606880ad024e02b401c8051007202b43c182ab03da1d1c36b92750279014636b8d4106ce31ea01ccb21169600e44f29325013900e65a58319015a056c87588050ffe200c3ce8893110e00e49948050807305c457b8b4b015a1d1c26385b1233628c499a803909965a120b8c3671641056e5a5815b16960c6406e8415212a0c8459c415b870612149948258825f02b40688127824e1b5c5a341279bc6034608380d0820722c40bc4051968601445a240ad820602b400e8107025d040e0818199024d040e101815b02060c4cad188010f1a05dc35c81a682b705c4037812f0406056c4f29325034d056e101817700e2069c18c8aa302b642520b8c32101b904ae0b8818c81a30344095418d8196054c5f64179880e2fa20b8c17101960d846f58de5169a02b406e8393064613ec6d7417182a601bc1ae8d3c82b712140fa4153ab7a03720a6cbe5167605340a98db10dae36da0a9c35d1a6104ae0378dea820f041c1b083691a65041e08383691a81041e1c18107049e4db2083c38313060da415640d1819601bc6e382f513062fca065c35d06c2350c037c06f164201bc5a5835d167a01b418c9149013b0d9c57b406f80de0d7c04e8dc51cda069a04ec0cb013a34cc1b3806e813b02740378983020d032e1af806e813b01bc1af8367055901be0378c7b013a0d741a4409d824e31cc4de8983174501be04e80cb00de10b4102406f819604ac04e84cd0a2e4664430886313da37143f8889300de0344b17412b801e466469940d1899a1cec3648e8322ce1ef49c586f30cde3b42065c34b06ba35040658bcb134e268c0748d308197032c06882031ace053204ec09d03e60ab426689b106a2060a04ec1f30dc6143c1ae8389001e2f2c4d386bb069621844318d311dee1e5c449809c824b07cc0f7806c820f0d9c5e540dd81ba035c0838cdb161203d420388b119a9041e09880dd01ae09344c18bb681bb0d7465c40d396e62d9c5ad81e9062e2d3c12f8f6e817f09e4a0240a383ce086c0bc934b03d101961c3832100ca0a42049c291070e01961c084150345012e00e82c905ae0f1c1e182f902561ce43648b55054e028c049402b80564f44069402b8056012c05f82ad000203740329135005e085c76d824a81a7012c01580bf070e0ab406e80650066041c0eb80d3019e586c8a6833d050e056c64b8071000e3cc462d4107800204a40128101842e00ba05fc02b0096037408780792b7a0d7c1b0834b24d201361a48061001e0fc41dc91b9011e304c90b82fb247657b439c8ab080970d741b3810705b206f4128882300560194b0d804b01de0d441bb8247044e1604019858f021e0da41d080bf26f6321424593cf017a0a4c0b882770d1e1c9c04f842f02a60494080879f212e316c026412585f2316c0d5410196aa03bc0b581950f321e543cb879d113a1c743ff88b50202024417583c7154904065aa81010249054e7968c9717f104965d8828b068104060a98071212e22ec08040bf844e00ac0328125017e0cf2025c10705b206f412882470b0200ac025823d06ce056c19e80b10225056e032937b0832122a025c04b06ce154a025c1bd05b2041c123822b042e00ac087812b16aa012a083c2d9037a00ac0878067092a45348a3818d06ce2d5416983510596041c127831f03060784137816b04ee04dc04f922b02b5041e16c914d037a0b2c0c6858f00ae00ac10e8107092a019c0328a01245a4c5c2fd949307e2023c1e5815f07924fd44e78815018a4b120dac06d17ee0aac0da40ff9bf603fc1558b56837b00ac0de81a181ae068416382a51e922c620dec0d700560b1c1d5810f054a0df400e81a1162a12141b3801e83430aac07a403180e23cc2015c02b05b2063401582d904a20eac832802b8056041c28d806107da00c2015c1bd0342070c0158030838700cc0e1402b83420f9c83380331fb200ac794848720e100ae01581a1a29a0ed40d0807704860e7c8a3914d011e0fcc83380332c22167c51b843b20be418c83486470dda19ec44788971122)))) (q (q (ReplayFast.packedGroup 6 0x14c02b802b011e0b6498b8061228e50342bc8445013205b2008c01b003e05bc033820d064a004402e831100b50176007838705220e040d1859503fd016e007906700b62dbc219405b803a00b41b190610a36128201fcb550072093c1378237063e0bd40c181370d2e1cdc13f947a8053093c1378237063e0bd49ba82628023016c00d801f064a08fc008803f005a3e1c02e802904f202ac1f68ecf00d102ae008801b003e08fc02d9147007e0174014827902de0c9413b8351015500a60b7961d005102ae0168f87080e0364ae0940507e2148c26c852111de4884034c26320c1017602d80110036007c01f802d1f0e101c287821d0a021ed442d823f02de1f8c02c945929f201d42a285470d460d44661813f2dfa148402e8ecf086e07c424880bb08b100fe00f8367228e0c9411f808f262e01a401f83e706f602660e2906080d30fcc0b7836905b611141a883d90155016e8a3821d0036007c192823f02de00441b3882300d202b401684070a3615b402d848b013201d402988e9015e0f9c05b8351140209840c486192c924c240cb40b78282146c292850f002214043da885b003605bcb0e83510312124407e85e7038a419c282922520c60ea426940af84ee06a42ac85c909560a7a04cc23f02de00fc13b82cf03520d442ac85c9280a065c30c8bf080b7007c8a38011003601a4056851b080e00b4192816f06ce208c5aa821d2c3a08fc106831100ce121422e8411015e01d402988e901320fc41a8827103120a6c214805b04de096415c88411a2e093a02dc43b20ce41a402d9062815f007c008801b00d202b428d802d08ba104410e820d090a461421d8407064a05bc1b38b550a021ec43eb87b510b61eb43dc823f0622019c01f8277059e06a41a88559280a026413c80d5017a02dc0578bb1036a05cc03682b9108e212c42087791032201c44d80e50792584c4449696815f124428780af0192165405d8fc081930abc11989a88177479cb52834e816f416ca12900a815f007446380e705d6362407f40ad82de0d9c192823f091e123404783691e9e0fcc98b85e3015e0b6c05640af811e451c10e814501920fa410384ec815b00fc13b8351280a02ae050860a80d3007c8a3801b002214043da885b0f5a20d4192823f02de1f8c7d08ee704ee0da416d82cf08c211a40fb81510b8e111404782310352143c2ac8485244212440f891e7069e5a948fd4029ac2a0a0432f401b803e00a400d801100ce101c034839322aa06dc0b280bb0a164382034c067015100a600d840706ba004400f821d228e5034601802d00ae0b841a8802900d248949108663086a0afc717822d196a071411d8525095206a2034c067015e02a2014c35105c23e1c27486d90a4a08b4162823b0139006e014801100d2007c601940d226a02ac1e081010036023a055c01f226a300c04783c10156006e8a3821d06963edc136817d0a9a493ca88801a805301a4014800f06c2546403080b70dc6004428087b110f60184b0e85d90b521414a29914704d64072014c011180600a43338069001e02b491d82ad05f60d7c1a4834b12d657b2056c011228e00a429c85010f6a1dc403480ad03160d4c1338f77276e4072056c3491eee41847d695110c3900a603480a300ce00a2051c039001e48ec15682fb05520d7c1a58b250692459c3d48e828053003c01c8601209a028c1af8b6f22aa168c01440a3811e0fcc0309061091e05a43058c1307c6418a034c011180601a2050c23905ea0c7c23e818280d301841a8836706d20d7413b801100ce007c10e9147281a1954111809d019a028411284ad0d16585c03483c705f228843cf84c9035902861ae806106d209dc1a8914700ae0d9ca028c2307e20bcc24684bb012a418204ec2770caa15b417081b111ee33bc1828342812b2eb411c82f5063e26c40c1406b9ec651f47dc406997f202a2008c01f048a01a417082b5048608742bc830f00221734030801d13fa18dc11a827504e60e4c1b38ead06a231d414e8b5505c61eb43dc9193046e093c17a831f03061cdc4558f41097606fa008c579228e0874034801f048609148ca82110f5a1ee4008806b0726101ca868095068a560413640958726413464182e3232501ae007830f0af20b8415a801f0b1e023c98b803904d60d5c035923b021a0d1415482c106c20d7c09d8b2509ce0d22035c01f209a418424683b3249e320a008c01f00d2465410887b10fae1eb43dc87b5061e087412282e1056a090c2c7806704020d741b38ead06a20da41718eef2d7e0274203806b232610ec2748013037e02a41e4853904ee0fc413c88151036094c1e587f110521df400881c106620254a5887ab1f52405480b8f6b0112404a008c01124b20694a5883330f56301c70f8e110222404a008cb55055e0ac400b80e52832028410a820b01ee00444d4409d891a023c64590f720c24c5c1314069803e090c122858f040200cc016809d0036023c98b80390146025c007847106ae043405a811d00d1028e2bc856905aa0fda04ec01f048a4252037c237171609ba035c24505c210d491081f100d6036a013c31106d20d9c051401f86e601bc06b81ed01ea093418c80ad004e007c065402786ce2c1a00fc24d004e02b458f806f01ae0eac0688b07063202740f680f515e6007c45d958717161ff41a884f11616) (q (ReplayFast.packedGroup 6 0x1ed43b887ad0fb63b64000908b06420c9429689b9000a029c3d4807f233a01f485c815d004a0b6c12090d9202a067ca4b832905e246e40e383690fee4a940b0402582de00440dc801b85b2009401782db0482009c00884a52bae1eb43e18321064a0fb41f38047003600ec1388092807700ec01e90392c6642d201dd0bb010a40fa017c027004a0b6c01790d7007a0fb4867402f804a0b6c0138011094a575c3d8887b07da0f9c023838d277209c443a402785b63f140128011094a575c3d8887b0ac60fb41f38fbf28663ee2012c2db00221294aeb87b110f61eb4405856302de00bc0138025008100be00884a52bae1ed43c280011f7a42147c690cd0b2e03c401d852b218e0f8c859402780a600bc16d8011094a575c3da87710f5a1f6c025802720d2038479d8fa6804f004425295d70f5a1f6c16d802f00a6012c3da87710ac60c84192816f00aa0904003857906ce0da4657835116aa094c1bb805b01be0384296806d2b36009c0b0807b00fe01f40a786210dca1114988818516b9016e2b1805a80ab004425295d70f5a1f6c16d802f00a6012c04487b110f60c94832806b01c20f8c85b404b864a05bc0008f911f2a3ddc0258f7d048253dc01e8329000e146c1f181a906ce0da498b809480a700bc16d8321064a05bc7e08fc51f5a3d8c12080df01c205fc7dc809b0b92024c1b4844502c20f843769535077100be00884a52bae1ec43eb83210b1e092c017858f0b2e418491982790c2500be01780110b1e092c10b82db094a575c3d687db06420c940b780011e423bf40208f2b1e7e0e3431284bb29ee0d9c1b48091000606b428d839c805f0c9402a858f05b6004425295d70f6221ec0b7805f005e41a4923838d0c4a5134034402f80221294aeb87b110f6163c19280550496085c1908311007a01ac28d8053005e45d2029c32500221294aeb87b110f6163c02a816f05b6017c01e806b0a362dbc28f824b008a1f5c3d688350fb6158c190800106ce0da465783511a120ddc03982790c5e0a4c075810500a641241f1960308f6417ca7b905d276252d409c839b0a6e1264024825a80e70c940008011128e0254a02904920b64174078893280d7158c0b7801123ce418c00791591e8a01a61a8802680bf158c1a7804b22b60f8c7c440559f5a3d8c1c6862501be32bc1a88253004d014e06f92328077110c9d94031806e084c3d8887b0f5a1f0ca4983e710ea17547ad82a90dda42ec456903e801b030c06380a4801700c41c3400980220e82000c2d305aa0b3c00880010016007c03690610012003c1c382a9153e00e445381748013000400890610016007c004835d049e03bc84a83ed0265002e7cb8f3680030b3c00483ef003e002c004803b001a0fb4029800100aa0e4c1a58361011e028ca688623242d015610b82ad044a00ba029d0671f5a011e834803d20c5002e00f836906ba0d9c1a8800907da002c21d964112de042c331842704fa4f4ca8a82f5063e133c1c590d2801700241f6835d06a209c48ca809f0022002c02392f50db2023488b8bf9035d011e1b4835d06ce0d4404f82f5063e060c74180130471002e00884a504261ed43c287ad0f86419c7d6901d209a3c84759906302ae046c08c800b0322063c07680550f0100ee0088247003d006e809803d202d002616780090022006c7cb859700d9006e0088f368013002400883a1001b0044128801e8013006c8ca81b30f6a1dc4029803b0ed20044022805b008e091c00683f100be14b406f80090102029c039818b12ca560441d940506ba208c059405f80963d8a006c047232a06cc3d8887b0f5a202c00880450a360f8c047800d0216198c04383e90212101202dc7b110f61eb440590691f5a3ddc01e90630a360f8ca3e905c8077419c84d8fc31f26055c2968009023d006e8ca81b300a61ec443d87b50ee2004412880f5069e00ec8f3801b00b63cec01e906880b73eb47e282f71f81006e00d90d4807746540d987b110f61eb4405803b0a360f8c86a947d216d014e8ca804100223cf43d8887b0f5a202c012c51b07c60092025cf95007a3e3a020c0111de63cf477e8f3f01123ce2006c51b011e0fcc8ca801100820094025806b02ae003421d91b5054642ec45790b080973dfca3e90908083004486c909b1f863e4c79e90b902ae020c1e888af09223764861403b803600ec3d8887b0f5a202c02580411efe0f8c28d82a321210106008803b0f5a202c3d8887b0036012c2b680450a36023c020810b0cc6376420983e9030e11a46ee40418022328c01d87ad10161ec443d83e3004a01048da82a321763ee40ac90b08097328c21d844709d201047bf947d03390106651801107c6023c1f9802500d600360a1800d01e60f4c85840259de651f4799401b8022284c86c909b1f863e4c79e808b02ae11a40858663158e0af4209816909b24342008c01b0022453402b801f008256f4029802500564182020c01b002200ac8a6805700a641840008025140200b61b080a2804b0004012401b80220d9c16c8011229a015ca06801f00360d74016858f080e01640299147043a0104033855309d202a402d8567280e0b44025405b81520d745aa8553003a00ac02d804b0f3e0b5c9fa83c7139e0d4431785ff0e7252c4062887905f21cac1d2805f03a237d202dc2d3028d006e008914d00b2) (ReplayFast.packedGroup 6 0x26a02cc00301f5015e0018ccc80ab000c4fc4053800602d2027c0031289003e001800e809b000c1a4404b800608ba024c00311d5011e00188e6808b000c136404380062cda01fc0031a8900f60018b308077000c6ce40398006354a01ac0031b4500c60018bde8053000c6ae402780062cd2012c00313bd008600189da803b000c4d74017800626aa009c003164900460018be08017000c6cd400980062f6a002c003000a019401680050642000c0b79067062206ec00e851b06c60b6c2504005800a002400890950006320c2bc800a802300b4004c003000a00240128387052200ac7da858f0af2002c1c0805d03461a5c0aa952c8017000c03f8129002a01540ec804d060e09b2004c003001e4554641800905220e1c03f82ab011a022c6b2910d036d002600180050b1e00246d68c8322aa00cc015800f244a3c44242800b011a06dc2df925f0bfe03144a18bd68017000c002858f001e455419593930242030c446877b100e390cb2b8bd08013000c6419155001e0cac0288ec5011a17fc0db4005800a020400482510006019c02e80248013000c002808119050016001800f2a36009412482170006003ca8d832b22aa0484061877b0f96390c5ef4003803e000c015805e8007000c04b8003000a00bc1b4801106420d7412083110b1e02e4138835107ce00242038013010e011c005803b0b56012a009cb5500de00fc039807101a50046002827106d20b841ae836706a20fb401780130013023c0508052800b000c004825500be000c00483a106d20d441b3835d04ee15e4008832104820b3c411802f000a00d4014848501410046001800907420da41a8836706ba09dc0228339048e0b8429d8011002e149c01781130142010c9e98099010611745fc401785c2000c2bc830f010a028c18180948023002400183390a760b8412383a106d20d740fb835104ee0114187819b00c6138435f949d077a11bc041834707e6060430584df02262fe410482cc8013017c001803306ba0da4122836706a20b84010802f056a28a4187821d1d5a3bbc7cc848d08ca029c02a82730012012401380430022064c00b400980620024024802700221dbc0c986ed0556324a010c579013e27f402c807d00e9000e02f8021049601e4128832109b609c40108251064a0c840b7802f00f20d4412584db04a65274018821706220d9c1b483f10a36000c312803c80070244001839d2a76459c0ea402180be015c16d8c0300ae00e4010806080730d741248057005e0da413b810906a207dc485942907e202fc021808100721a2c5fc804f043a0d6202bc05f005e015c0b78093001200c401e83ed06d20c841ae862500d60042049c057047e0c840b7831106ba019c017836906ce0b3c1a8803f000b01ec1188539000a00c2035c6ed0121015e601803d06a20b841ae8067005e015c030815f00121acc035808127a6020c28d86d917f1015e1b4824900ae0d748a381f704ee092401781090ada0d44170809d11ee00e416180928153092400f403f84f200fa014c2790051029e13c81be814309e4050406f84f201ba052c2790219028e13c812c807312b401c409f84ae00e204dc279247502660918038812b09e4724400180021a7a049c279184502368518038811738bc01c4089aa2a00e2043c67300710216059803881070004aec4081a26a00e203fc279055901f613c8cc280f74c5c01c407980023c62039c279049d01ae13c823680d3229c01c405f80023fd202dc0012ab9015697a803880a7485c01c404f8002477a026c0cf0071012e0008fd4809300047d1404780023f3a021c0011fc501061148038807b00047fc403b80023fba01bc0011d4d00c60008ffa805f00047ec402d80023f72013c0011ecd00960008fd6803700048024015844a00e2008c0011fed002e0008ff0801300047fe40078002400a002c0011f463f847b38ffd1fee110c1444001803e006c00280010022001c79b4001800200ac09a4007800e002400d4007800e00ac8658025002a001c087800500020044013801b0afe091c0cd8063079e3c348a5823d04a605ec142800b07260d841af834b029203e41a484bb02ba4c0c5e780711649002e1f98005212a002c8378b291ef1009e0128015006e575c3d687b9000e043c0029095004e09e432f822520c2002c1c9807906c20d7c091834b0099009e0128015000a41841568393005900561b3835d000e0b7c2b180050022009400a8043048e418484a8027044a089c05883ed067a1314027803114c9009e012801520c2001c1b4835d05be0bd404f90cd0dda11da00ac02506ce0d7400382df000a0044123801504ee3e340138225044e0a541498dff0c5e0cf445b81fd000a001c29184c520c2425406f8a64804f001c012827704a60d44a0283f120c212ec1b4835106ce0d7408782f5063e060c48f9302804b00ac003401b800a00441284007800a0044000859b05c1001616c816f00360094120901505b6436483380051f86432c1f38007217209c425a4025803605bc0128fc30056432a012c01b02de00140088f3d07ce42e41cc83ed0496085c86a961d0002422c0788049004a0b6c86c402582de004400d8f3d006e083c3d687db1db200048458649147653dca7593b1072252d40b59367026e055425e4005803605bc83380111e7a3e4c06f8037041e))) (q (ReplayFast.packedGroup 3 0xd7c026800b09fa003c027873900c200b484a8007006e006c04782a90d5a1884372807b002a15d410b804b10c23932000c005001e0d2c1af804d001600ac0018033003e094402a95110b2a0002001c01f000a003c39c8009069600ac17082b506be013402c800b09fa000c12882470b1e0c3c10b9129094a493c025803f003a005c07580c080070014247802b05c20d2c10e9147249e1b642a6830f008a02a401784db00060262004c00f091a1a9c0a5800900ee022c154802e8017003c01080250052002c07480308013007c007808900a20174061800f0032003c036802300110016002801e8007000c052405d8006) (q (ReplayFast.packedGroup 2 0x1334364816b0f7a25ac43088630aea48e42e887970d1e1a4c35691ed0eda099408a876b0019000600283610002001c1928056800f003c0028361000200ec3a28011006a015c48e805100d200e2000c0050002000e192801e800300040278003001e0184016808f0552016c03d804104d1000e00280010696) (ReplayFast.packedGroup 1 0xa000c00083930009000600f8005001e000402980690c020de4191806d007a009c0928745008e01241af83610696013402180130d76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37391 : (runProg 6 (evenMask 217) (s37391,get4 s37391 0) p37391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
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
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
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
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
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
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [18, 57] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h34 h36 h44 h72 h76 h82 h88 h90 h94 h98 h100 h102 h104 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R (R Z7284 u44 44) u82 82),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4358,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2009 104),(R (R Z4989 u76 76) u124 124),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2815 63),Z5635,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R (R Z7568 u34 34) u98 98),(R u1 Z200 1)⟩,⟨Z1135,Z4636,Z1135,Z1135⟩,⟨Z2240,Z5124,Z2240,Z2240⟩,⟨(R u90 Z2998 90),Z5867,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4020 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,(R Z4765 u72 72),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5266 u20 20) u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,(R Z6748 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4191 u20 20) u22 22),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4885 u72 72),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R Z5400 u22 22),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3415,Z6973,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,(R (R Z7406 u44 44) u88 88),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),Z4452,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2109,(R (R Z5034 u76 76) u124 124),Z2109,Z2109⟩,⟨Z2863,Z5690,Z2863,Z2863⟩⟩,⟨⟨Z249,Z3862,Z7683,Z249⟩,⟨(R Z1180 u88 88),Z4674,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2319,Z5177,Z2319,Z2319⟩,⟨(R u127 Z3057 127),(R (R Z6131 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4059 u22 22) u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1422 90),(R (R Z4784 u22 22) u72 72),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u104 Z2494 104),(R Z5306 u20 20),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3249 127),(R (R (R Z6796 u34 34) u88 88) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,(R Z4250 u20 20),Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4905 u22 22) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2696 u100 100),(R Z5416 u22 22),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3460,(R Z7041 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,Z7459,(R u65 Z63 65)⟩,⟨Z1005,Z4498,Z1005,Z1005⟩,⟨Z2146,(R Z5055 u76 76),Z2146,Z2146⟩,⟨(R u104 Z2902 104),Z5737,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3884,(R (R Z7756 u34 34) u98 98),(R u15 Z305 15)⟩,⟨(R u90 Z1262 90),Z4710,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2352,(R (R Z5200 u20 20) u22 22),Z2352,Z2352⟩,⟨Z3124,(R (R Z6534 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),(R Z4108 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1482 94),(R Z4806 u72 72),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2528 113),(R (R Z5325 u22 22) u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z6848,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4285 u22 22),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,(R (R Z4930 u20 20) u76 76),Z1817,Z1817⟩,⟨(R u113 Z2738 113),Z5460,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,(R (R Z7134 u34 34) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R (R (R (R Z7526 u34 34) u44 44) u88 88) u98 98),(R u65 Z129 65)⟩,⟨Z1053,Z4540,Z1053,Z1053⟩,⟨Z2189,(R Z5077 u22 22),Z2189,Z2189⟩,⟨(R u113 Z2956 113),Z5824,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z367,(R Z3978 u72 72),Z7793,Z367⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z4740 u72 72) u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2380,(R Z5221 u20 20),Z2380,Z2380⟩,⟨Z3175,(R (R Z6567 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R Z590 u44 44),Z4158,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z4845 u72 72),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2546 49),(R Z5365 u22 22),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R Z6884 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z758,(R (R Z4308 u22 22) u124 124),Z758,Z758⟩,⟨Z1923,(R (R Z4951 u22 22) u76 76),Z1923,Z1923⟩,⟨(R u102 Z2787 102),Z5503,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3560,(R (R (R Z7217 u34 34) u82 82) u98 98),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R (R Z7297 u34 34) u98 98),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4364 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z4999 u76 76),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2826 63),(R Z5648 u124 124),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3830,(R (R Z7594 u34 34) u98 98),(R u1 Z211 1)⟩,⟨Z1145,Z4646,Z1145,Z1145⟩,⟨(R (R Z2291 u76 76) u124 124),Z5142,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u90 Z3010 90),(R Z5871 u124 124),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4032 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,(R (R Z4769 u20 20) u72 72),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5288 u20 20),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3219 94),(R (R Z6759 u44 44) u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z669,(R Z4195 u20 20),Z669,Z669⟩,⟨(R Z1629 u30 30),(R Z4890 u72 72),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2635 113),(R Z5404 u22 22),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,(R (R Z6993 u34 34) u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,Z7425,(R u65 Z30 65)⟩,⟨Z950,Z4460,Z950,Z950⟩,⟨Z2115,(R Z5039 u76 76),Z2115,Z2115⟩,⟨Z2877,(R Z5705 u124 124),Z2877,Z2877⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3868,(R (R Z7737 u34 34) u98 98),(R (R Z272 u22 22) u38 38)⟩,⟨Z1192,Z4682,Z1192,Z1192⟩,⟨Z2338,(R Z5185 u124 124),Z2338,Z2338⟩,⟨(R Z3068 u124 124),(R (R Z6254 u34 34) u98 98),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z503,(R Z4072 u76 76),Z503,Z503⟩,⟨Z1447,(R (R Z4791 u22 22) u72 72),Z1447,Z1447⟩,⟨Z2503,(R (R Z5310 u20 20) u124 124),Z2503,Z2503⟩,⟨(R u127 Z3254 127),(R Z6805 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4256 u22 22),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u36 Z1772 36),(R Z4914 u76 76),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2700,Z5439,Z2700,Z2700⟩,⟨Z3465,(R (R Z7058 u34 34) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R (R (R Z7491 u34 34) u88 88) u98 98),(R u1 Z89 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4504,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2165,(R Z5060 u20 20),Z2165,Z2165⟩,⟨(R u49 Z2921 49),Z5743,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3902,(R (R (R Z7760 u34 34) u44 44) u98 98),(R u15 Z315 15)⟩,⟨(R u90 Z1268 90),Z4718,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2360,(R (R Z5205 u20 20) u22 22),Z2360,Z2360⟩,⟨(R u63 Z3128 63),(R (R Z6546 u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4122 u20 20),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R Z4810 u72 72),Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R Z5345 u22 22),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),Z6854,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4292 u22 22),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),(R (R Z4936 u20 20) u76 76),(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44)⟩,⟨(R u113 Z2745 113),Z5481,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3525,(R Z7164 u44 44),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z146,Z3762,(R (R (R Z7530 u34 34) u88 88) u98 98),Z146⟩,⟨Z1071,(R Z4546 u124 124),Z1071,Z1071⟩,⟨Z2217,(R Z5083 u22 22),Z2217,Z2217⟩,⟨Z2966,(R Z5841 u124 124),Z2966,Z2966⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z3986 u22 22) u72 72),(R Z7811 u44 44),(R Z378 u40 40)⟩,⟨Z1345,(R (R Z4746 u72 72) u76 76),Z1345,Z1345⟩,⟨(R u102 Z2385 102),(R Z5243 u20 20),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3185,Z6705,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z620 15),Z4166,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z4852 u72 72),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2569 113),(R Z5369 u22 22),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,(R Z6914 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z762 15),Z4322,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1959 102),(R Z4958 u76 76),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2791 102),Z5507,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3578,(R Z7235 u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R (R (R Z7357 u34 34) u44 44) u98 98),(R u1 Z18 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4425,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2083,(R Z5006 u76 76),Z2083,Z2083⟩,⟨(R u127 Z2841 127),Z5655,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3845,(R (R Z7644 u34 34) u98 98),(R u65 Z226 65)⟩,⟨Z1155,Z4656,Z1155,Z1155⟩,⟨Z2295,(R Z5146 u124 124),Z2295,Z2295⟩,⟨(R u63 Z3019 63),(R Z5961 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z460,(R Z4040 u72 72),Z460,Z460⟩,⟨Z1394,(R (R Z4776 u20 20) u72 72),Z1394,Z1394⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5295 u20 20),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3233 63),(R Z6763 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z684,(R Z4211 u20 20),Z684,Z684⟩,⟨(R u94 Z1648 94),(R Z4897 u72 72),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2652,(R Z5408 u22 22),Z2652,Z2652⟩,⟨Z3437,(R (R Z6998 u34 34) u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R (R Z7444 u34 34) u98 98),Z35⟩,⟨Z961,Z4472,Z961,Z961⟩,⟨Z2130,(R (R Z5045 u76 76) u124 124),Z2130,Z2130⟩,⟨(R Z2883 u40 40),Z5729,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u102 Z283 102),Z3876,(R (R Z7742 u34 34) u98 98),(R u102 Z283 102)⟩,⟨(R (R Z1205 u20 20) u22 22),Z4692,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2342,Z5189,Z2342,Z2342⟩,⟨Z3084,(R (R Z6311 u34 34) u98 98),Z3084,Z3084⟩⟩,⟨⟨Z512,(R Z4079 u76 76),Z512,Z512⟩,⟨(R Z1468 u30 30),(R (R Z4795 u22 22) u72 72),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2514 49),(R Z5315 u22 22),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z6827,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4264 u22 22),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1785,(R (R Z4919 u76 76) u124 124),Z1785,Z1785⟩,⟨(R u49 Z2712 49),Z5443,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3491,(R Z7092 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R (R Z7507 u44 44) u88 88),(R u1 Z104 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4522,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2174,(R Z5068 u20 20),Z2174,Z2174⟩,⟨(R u49 Z2932 49),(R Z5748 u124 124),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3930,(R (R Z7764 u34 34) u98 98),(R u79 Z341 79)⟩,⟨(R u90 Z1318 90),Z4728,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2369 u38 38),(R Z5210 u20 20),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3152 127),(R (R Z6554 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z568,Z4130,Z568,Z568⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z4831 u72 72),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u113 Z2536 113),(R (R Z5350 u22 22) u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),Z6871,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4300 u22 22),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),(R (R Z4941 u22 22) u76 76),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,Z5490,Z2764,Z2764⟩,⟨Z3543,(R (R Z7188 u82 82) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3773,(R Z7545 u88 88),(R u36 Z159 36)⟩,⟨(R u94 Z1110 94),Z4552,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2224,(R Z5087 u22 22),Z2224,Z2224⟩,⟨Z2977,(R Z5848 u124 124),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),(R Z3992 u72 72),Z7817,(R u1 Z414 1)⟩,⟨Z1355,(R (R Z4750 u72 72) u76 76),Z1355,Z1355⟩,⟨(R u102 Z2389 102),(R Z5255 u20 20),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3199 u30 30),(R Z6717 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z632 15),Z4174,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1553,(R Z4856 u72 72),Z1553,Z1553⟩,⟨(R u49 Z2595 49),(R Z5390 u22 22),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3378,(R (R Z6936 u34 34) u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z766 15),Z4338,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R Z4964 u76 76) u124 124),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u102 Z2796 102),Z5600,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3589,(R (R (R Z7249 u34 34) u82 82) u98 98),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R Z7391 u44 44),(R u65 Z22 65)⟩,⟨Z935,Z4440,Z935,Z935⟩,⟨Z2096,(R Z5011 u76 76),Z2096,Z2096⟩,⟨(R u127 Z2850 127),Z5660,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,(R (R Z7649 u34 34) u98 98),(R u65 Z238 65)⟩,⟨Z1174,Z4663,Z1174,Z1174⟩,⟨Z2312,(R Z5170 u124 124),Z2312,Z2312⟩,⟨(R u63 Z3035 63),(R (R Z6062 u34 34) u98 98),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4052 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1413,(R (R Z4780 u20 20) u72 72),Z1413,Z1413⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5300 u20 20),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3238 63),Z6790,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4241 u20 20),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4901 u72 72) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2680,(R Z5412 u22 22),Z2680,Z2680⟩,⟨Z3454,Z7007,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,(R (R Z7449 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z966,Z4488,Z966,Z966⟩,⟨Z2135,(R Z5051 u76 76),Z2135,Z2135⟩,⟨(R u104 Z2888 104),Z5733,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u102 Z293 102),Z3880,(R (R Z7746 u34 34) u98 98),(R u102 Z293 102)⟩,⟨Z1248,Z4700,Z1248,Z1248⟩,⟨Z2347,(R (R Z5193 u20 20) u22 22),Z2347,Z2347⟩,⟨(R Z3094 u44 44),(R (R Z6410 u34 34) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4098 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1478 94),(R Z4800 u72 72),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2524 49),(R Z5321 u22 22),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R (R Z6844 u34 34) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4270 u22 22),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1812 u100 100),(R (R Z4924 u20 20) u76 76),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2727 113),Z5456,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R (R Z7129 u34 34) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R Z7511 u88 88),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),Z4532,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2184 u98 98),(R Z5072 u20 20),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u113 Z2947 113),(R Z5752 u124 124),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3970,(R (R Z7768 u34 34) u98 98),(R Z349 u72 72)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R (R Z4735 u22 22) u72 72) u76 76),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u102 Z2376 102),(R Z5216 u20 20),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3163 127),(R (R Z6561 u34 34) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z586,Z4142,Z586,Z586⟩,⟨(R u94 Z1535 94),(R Z4837 u72 72),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2541,(R Z5359 u22 22),Z2541,Z2541⟩,⟨Z3317,Z6878,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),(R Z4304 u22 22),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1900 102),(R (R Z4947 u22 22) u76 76),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z5495,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3551,(R (R (R (R Z7205 u34 34) u82 82) u88 88) u98 98),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3811,(R (R Z7559 u44 44) u88 88),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1129,Z4628,Z1129,Z1129⟩,⟨Z2231,Z5099,Z2231,Z2231⟩,⟨(R Z2989 u26 26),(R Z5860 u124 124),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4004 u72 72),(R Z7847 u44 44),(R u1 Z426 1)⟩,⟨Z1364,(R Z4757 u72 72),Z1364,Z1364⟩,⟨Z2393,(R Z5262 u20 20),Z2393,Z2393⟩,⟨Z3209,Z6729,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z646 79),Z4186,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4880 u72 72),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z5395 u22 22) u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R (R Z6954 u44 44) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z788 79),Z4350,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2001 u40 40),(R Z4983 u76 76),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2801,Z5605,Z2801,Z2801⟩,⟨Z3596,(R (R (R Z7254 u34 34) u82 82) u98 98),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R (R Z7285 u44 44) u82 82),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4359,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2010 104),(R Z4990 u76 76),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2821 63),(R Z5636 u124 124),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3826,(R (R Z7591 u34 34) u98 98),(R u1 Z201 1)⟩,⟨Z1136,Z4638,Z1136,Z1136⟩,⟨Z2241,(R Z5125 u124 124),Z2241,Z2241⟩,⟨(R u90 Z3001 90),(R Z5868 u124 124),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4024 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R (R Z4766 u72 72) u124 124),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5267 u20 20),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,(R (R Z6750 u82 82) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4192 u20 20) u22 22),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,(R Z4886 u72 72),Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R (R Z5401 u22 22) u124 124),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,Z6979,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3666,(R Z7408 u88 88),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),Z4454,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2110,(R Z5035 u76 76),Z2110,Z2110⟩,⟨Z2866,Z5692,Z2866,Z2866⟩⟩,⟨⟨Z258,Z3863,(R (R Z7733 u34 34) u98 98),Z258⟩,⟨Z1181,Z4676,Z1181,Z1181⟩,⟨Z2327,Z5180,Z2327,Z2327⟩,⟨(R u127 Z3061 127),(R (R (R Z6194 u34 34) u82 82) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,(R (R Z4060 u22 22) u76 76),Z492,Z492⟩,⟨Z1425,(R (R Z4786 u22 22) u72 72),Z1425,Z1425⟩,⟨(R u104 Z2495 104),(R Z5307 u20 20),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3250 127),(R Z6797 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4253 u22 22),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1765,(R Z4906 u76 76),Z1765,Z1765⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z5417 u22 22) u124 124),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3462,(R (R (R Z7043 u34 34) u82 82) u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,Z7465,(R u65 Z66 65)⟩,⟨Z1006,Z4500,Z1006,Z1006⟩,⟨Z2155,(R (R Z5056 u76 76) u124 124),Z2155,Z2155⟩,⟨(R Z2907 u88 88),Z5739,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,(R (R Z7757 u34 34) u98 98),(R u15 Z308 15)⟩,⟨(R u90 Z1264 90),Z4712,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2354,(R (R Z5201 u20 20) u22 22),Z2354,Z2354⟩,⟨(R u63 Z3125 63),(R (R Z6535 u34 34) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4112 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1483 94),(R Z4807 u72 72),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2529 113),(R Z5326 u22 22),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),Z6850,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4286 u22 22),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1828 36),(R (R Z4933 u20 20) u76 76),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2739 113),Z5461,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,(R (R Z7135 u34 34) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R (R (R Z7527 u34 34) u88 88) u98 98),(R u65 Z130 65)⟩,⟨Z1058,Z4542,Z1058,Z1058⟩,⟨Z2209,(R Z5080 u22 22),Z2209,Z2209⟩,⟨(R u113 Z2958 113),Z5828,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z374,(R Z3980 u72 72),Z7794,Z374⟩,⟨Z1341,(R (R Z4743 u72 72) u76 76),Z1341,Z1341⟩,⟨Z2381,(R Z5235 u20 20),Z2381,Z2381⟩,⟨Z3177,(R (R Z6568 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R Z591 u44 44),Z4160,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 Z1540 94),(R Z4846 u72 72),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2548 49),(R Z5366 u22 22),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,(R (R Z6891 u34 34) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R Z4310 u22 22),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z4953 u76 76),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2788,(R Z5504 u124 124),Z2788,Z2788⟩,⟨Z3561,(R (R (R Z7228 u34 34) u82 82) u98 98),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R (R (R Z7310 u34 34) u88 88) u98 98),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4366,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2064 104),(R (R Z5000 u76 76) u124 124),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2834 127),(R Z5650 u124 124),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3831,(R (R Z7595 u34 34) u98 98),(R u1 Z213 1)⟩,⟨Z1148,Z4648,Z1148,Z1148⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z5143,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u90 Z3011 90),(R Z5872 u124 124),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4034 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R (R Z4771 u20 20) u72 72),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5289 u20 20),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3221 94),(R Z6760 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z671,(R Z4202 u20 20),Z671,Z671⟩,⟨(R Z1630 u30 30),(R Z4891 u72 72),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2636 113),(R Z5405 u22 22),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3433,(R (R Z6995 u34 34) u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,Z7426,(R u65 Z31 65)⟩,⟨Z951,(R Z4464 u124 124),Z951,Z951⟩,⟨Z2119,(R (R Z5040 u76 76) u124 124),Z2119,Z2119⟩,⟨(R Z2880 u40 40),Z5706,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3873,(R (R Z7738 u34 34) u98 98),(R (R Z273 u22 22) u38 38)⟩,⟨Z1202,Z4684,Z1202,Z1202⟩,⟨Z2339,Z5186,Z2339,Z2339⟩,⟨Z3073,(R (R Z6255 u34 34) u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u90 Z504 90),(R Z4076 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1464,(R (R Z4792 u22 22) u72 72),Z1464,Z1464⟩,⟨(R u49 Z2509 49),(R Z5311 u20 20),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R (R Z6808 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,(R Z4261 u22 22),Z708,Z708⟩,⟨(R u36 Z1774 36),(R Z4916 u76 76),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2705 49),Z5440,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3467,(R (R Z7072 u34 34) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R (R Z7496 u44 44) u88 88),(R u1 Z91 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4508 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2166,(R Z5062 u20 20),Z2166,Z2166⟩,⟨(R u49 Z2926 49),Z5744,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3910 u22 22),(R (R (R Z7761 u34 34) u44 44) u98 98),(R u15 Z318 15)⟩,⟨Z1277,Z4720,Z1277,Z1277⟩,⟨Z2361,(R (R (R Z5206 u20 20) u22 22) u124 124),Z2361,Z2361⟩,⟨(R u63 Z3136 63),(R (R Z6547 u34 34) u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4124 u20 20),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z4811 u72 72) u124 124),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2533 113),(R Z5346 u22 22),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),(R Z6858 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4294 u22 22),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R (R Z4937 u22 22) u76 76),Z1871,Z1871⟩,⟨Z2750,Z5484,Z2750,Z2750⟩,⟨Z3536,(R Z7165 u44 44),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3763,(R (R Z7534 u44 44) u88 88),(R u36 Z150 36)⟩,⟨Z1072,(R Z4547 u124 124),Z1072,Z1072⟩,⟨Z2218,(R Z5084 u22 22),Z2218,Z2218⟩,⟨Z2968,Z5843,Z2968,Z2968⟩⟩,⟨⟨Z406,(R (R Z3987 u22 22) u72 72),Z7814,Z406⟩,⟨Z1349,(R (R Z4747 u72 72) u76 76),Z1349,Z1349⟩,⟨Z2386,(R (R Z5245 u20 20) u124 124),Z2386,Z2386⟩,⟨Z3188,Z6713,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),Z4168,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z4853 u72 72),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2572 113),(R Z5370 u22 22),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,(R (R Z6922 u34 34) u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z763 15),Z4326,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z4959 u76 76),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2793 102),(R Z5508 u124 124),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3579,(R Z7236 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R (R Z7358 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4426,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2084,(R Z5008 u76 76),Z2084,Z2084⟩,⟨(R u127 Z2846 127),Z5656,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R (R Z7646 u34 34) u98 98),(R u65 Z227 65)⟩,⟨Z1167,Z4660,Z1167,Z1167⟩,⟨Z2300,Z5147,Z2300,Z2300⟩,⟨(R u63 Z3023 63),(R Z5963 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z466,(R (R Z4044 u72 72) u124 124),Z466,Z466⟩,⟨Z1400,(R (R Z4777 u20 20) u72 72),Z1400,Z1400⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z5296 u20 20) u124 124),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3234 63),(R Z6774 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,(R Z4222 u20 20),Z689,Z689⟩,⟨(R Z1657 u88 88),(R Z4898 u72 72),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u36 Z2661 36),(R Z5409 u22 22),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3439,(R (R Z6999 u34 34) u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R (R Z7445 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z963,Z4482,Z963,Z963⟩,⟨Z2131,(R Z5046 u76 76),Z2131,Z2131⟩,⟨(R Z2884 u40 40),(R Z5730 u124 124),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z290,Z3877,(R (R (R Z7743 u34 34) u44 44) u98 98),Z290⟩,⟨(R (R Z1208 u20 20) u22 22),Z4694,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2343,(R Z5190 u124 124),Z2343,Z2343⟩,⟨Z3086,(R (R (R Z6361 u34 34) u88 88) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z513 15),(R Z4080 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1469 u30 30),(R (R Z4796 u22 22) u72 72),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2515 49),(R Z5316 u22 22),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R (R Z6840 u34 34) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4266 u22 22),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1791,(R Z4920 u76 76),Z1791,Z1791⟩,⟨(R u49 Z2713 49),Z5447,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3493,(R (R Z7097 u34 34) u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R Z7508 u88 88),(R u65 Z115 65)⟩,⟨Z1023,Z4524,Z1023,Z1023⟩,⟨Z2175,(R Z5069 u20 20),Z2175,Z2175⟩,⟨(R u113 Z2940 113),Z5749,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3931,(R (R Z7765 u34 34) u98 98),(R u79 Z343 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4732 u124 124),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R Z2370 u38 38),(R Z5211 u20 20),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3153 127),(R (R Z6555 u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z573,Z4132,Z573,Z573⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z4834 u72 72),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2537 113),(R Z5351 u22 22),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R Z6874 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4301 u22 22),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),(R (R Z4944 u22 22) u76 76),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2775 u22 22),Z5491,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3545,(R Z7190 u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3774,(R (R Z7552 u44 44) u88 88),(R Z162 u20 20)⟩,⟨(R u94 Z1111 94),Z4622,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2225,Z5091,Z2225,Z2225⟩,⟨Z2979,Z5849,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z415 1),(R Z3998 u72 72),Z7841,(R u1 Z415 1)⟩,⟨Z1356,(R (R Z4751 u20 20) u72 72),Z1356,Z1356⟩,⟨Z2390,(R (R Z5256 u20 20) u124 124),Z2390,Z2390⟩,⟨(R Z3200 u30 30),(R (R Z6721 u34 34) u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z633 15),Z4176,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4857 u72 72) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z5392 u22 22),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,Z6937,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z767 15),Z4340,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,(R Z4965 u76 76),Z1977,Z1977⟩,⟨Z2797,Z5601,Z2797,Z2797⟩,⟨Z3591,(R (R (R Z7251 u34 34) u82 82) u98 98),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3660,Z7395,(R u65 Z23 65)⟩,⟨Z937,Z4442,Z937,Z937⟩,⟨Z2105,(R Z5029 u76 76),Z2105,Z2105⟩,⟨(R u127 Z2852 127),(R Z5661 u124 124),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R (R Z7650 u34 34) u98 98),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z4664,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2313,Z5173,Z2313,Z2313⟩,⟨(R u63 Z3036 63),(R (R Z6063 u34 34) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4056 u20 20) u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z4781 u20 20) u72 72),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u104 Z2491 104),(R Z5302 u20 20),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3241 63),Z6791,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4243 u20 20),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4902 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2686,(R (R Z5413 u22 22) u124 124),Z2686,Z2686⟩,⟨Z3455,Z7013,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3704,(R (R Z7450 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z967,Z4490,Z967,Z967⟩,⟨Z2136,(R (R Z5052 u76 76) u124 124),Z2136,Z2136⟩,⟨(R u104 Z2891 104),Z5734,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z294 u72 72),Z3881,(R (R Z7747 u34 34) u98 98),(R Z294 u72 72)⟩,⟨(R Z1257 u26 26),(R Z4704 u124 124),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2348,(R (R Z5195 u20 20) u22 22),Z2348,Z2348⟩,⟨(R Z3095 u44 44),(R (R Z6411 u34 34) u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4100 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 Z1479 94),(R Z4801 u72 72),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2525 113),(R Z5322 u22 22),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R (R Z6845 u34 34) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4272 u22 22),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1813 u100 100),(R (R Z4925 u20 20) u76 76),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2731 113),Z5457,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,(R (R Z7131 u34 34) u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R (R (R Z7522 u34 34) u88 88) u98 98),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),Z4534,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2186 u98 98),(R Z5073 u22 22),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u113 Z2952 113),Z5820,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z356,(R (R Z3973 u72 72) u76 76),Z7783,Z356⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z4736 u72 72) u76 76),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2377,(R Z5218 u20 20),Z2377,Z2377⟩,⟨(R u127 Z3164 127),(R (R Z6562 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4144,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1536 94),(R Z4838 u72 72),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2542 49),(R Z5360 u22 22),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z6880,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4305 u22 22) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1905 102),(R (R Z4948 u22 22) u76 76),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z5496,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3553,(R (R Z7207 u82 82) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z194,Z3813,(R (R Z7560 u44 44) u88 88),Z194⟩,⟨Z1130,Z4630,Z1130,Z1130⟩,⟨Z2236,(R Z5100 u124 124),Z2236,Z2236⟩,⟨(R Z2990 u26 26),Z5863,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4006 u72 72),(R Z7848 u44 44),(R u65 Z434 65)⟩,⟨Z1366,(R Z4761 u72 72),Z1366,Z1366⟩,⟨(R u102 Z2394 102),(R Z5263 u20 20),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u94 Z3210 94),(R Z6731 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4188,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z4881 u72 72) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),(R Z5396 u22 22),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R Z6956 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z794 79),Z4354,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2002 u40 40),(R Z4984 u76 76),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2806,(R Z5606 u124 124),Z2806,Z2806⟩,⟨Z3613,(R (R (R Z7255 u34 34) u82 82) u98 98),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,(R (R Z7286 u44 44) u82 82),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4360,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R Z4991 u76 76),Z2029,Z2029⟩,⟨(R u63 Z2823 63),Z5640,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3828,(R (R (R Z7592 u34 34) u44 44) u98 98),(R u1 Z206 1)⟩,⟨Z1141,Z4640,Z1141,Z1141⟩,⟨Z2269,Z5140,Z2269,Z2269⟩,⟨Z3008,(R Z5869 u124 124),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z447 65),(R Z4026 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R Z4767 u72 72),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5286 u20 20),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3216 94),(R Z6751 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4193 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u30 30),(R (R Z4887 u72 72) u124 124),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2633 113),(R Z5402 u22 22),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,Z6980,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,(R Z7410 u88 88),(R u65 Z28 65)⟩,⟨Z948,Z4456,Z948,Z948⟩,⟨Z2112,(R Z5036 u76 76),Z2112,Z2112⟩,⟨Z2872,(R Z5700 u124 124),Z2872,Z2872⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3864,(R (R Z7735 u34 34) u98 98),(R (R Z270 u22 22) u38 38)⟩,⟨Z1190,Z4678,Z1190,Z1190⟩,⟨Z2328,Z5183,Z2328,Z2328⟩,⟨(R u127 Z3062 127),(R (R (R Z6195 u34 34) u82 82) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4062 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1431 90),(R (R Z4787 u22 22) u72 72),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u104 Z2497 104),(R (R Z5308 u20 20) u124 124),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3252 127),(R Z6802 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z704,(R Z4254 u22 22),Z704,Z704⟩,⟨(R u36 Z1770 36),(R Z4908 u76 76),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2698 u100 100) u124 124),Z5432,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3463,(R Z7050 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3719,(R Z7482 u44 44),(R (R Z87 u82 82) u98 98)⟩,⟨Z1016,Z4502,Z1016,Z1016⟩,⟨(R Z2159 u44 44),(R (R Z5057 u20 20) u22 22),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2912,Z5740,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R (R Z7758 u34 34) u98 98),(R u15 Z309 15)⟩,⟨(R u90 Z1265 90),(R Z4714 u124 124),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2355,(R (R Z5202 u20 20) u22 22),Z2355,Z2355⟩,⟨(R u63 Z3126 63),(R (R Z6538 u34 34) u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4116 u76 76) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R Z4808 u72 72),Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R Z5340 u22 22),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R Z6851 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4287 u22 22),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44),(R (R Z4934 u20 20) u76 76),(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44)⟩,⟨(R u113 Z2743 113),(R Z5462 u124 124),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3519,(R (R Z7136 u34 34) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3760,(R (R (R Z7528 u34 34) u88 88) u98 98),Z139⟩,⟨Z1063,Z4544,Z1063,Z1063⟩,⟨(R Z2212 u44 44),(R Z5081 u22 22),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2961,Z5836,Z2961,Z2961⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z3982 u20 20) u72 72),Z7796,(R Z375 u40 40)⟩,⟨Z1343,(R (R Z4744 u72 72) u76 76),Z1343,Z1343⟩,⟨(R u102 Z2382 102),(R Z5236 u20 20),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3182,(R Z6685 u44 44),Z3182,Z3182⟩⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,⟨(R u94 Z1541 94),(R Z4848 u72 72),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2550 49),(R Z5367 u22 22),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R Z6905 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),(R Z4312 u22 22),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z4954 u76 76),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u102 Z2789 102),Z5505,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3572,(R Z7232 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R (R Z7315 u44 44) u88 88),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4368,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5004 u76 76),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2837 127),Z5651,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,Z7621,(R u65 Z221 65)⟩,⟨Z1153,Z4650,Z1153,Z1153⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z5144,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R Z3012 u124 124),(R (R Z5915 u34 34) u98 98),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z455,(R Z4036 u72 72),Z455,Z455⟩,⟨Z1392,(R (R Z4772 u20 20) u72 72),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5290 u20 20) u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,(R Z6761 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z676,(R Z4209 u20 20),Z676,Z676⟩,⟨Z1631,(R (R Z4892 u72 72) u124 124),Z1631,Z1631⟩,⟨Z2645,(R (R Z5406 u22 22) u124 124),Z2645,Z2645⟩,⟨Z3434,(R (R (R Z6996 u34 34) u44 44) u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,Z7431,(R u65 Z32 65)⟩,⟨Z952,Z4468,Z952,Z952⟩,⟨Z2121,(R Z5041 u76 76),Z2121,Z2121⟩,⟨Z2881,Z5725,Z2881,Z2881⟩⟩,⟨⟨Z281,Z3874,(R (R Z7739 u34 34) u98 98),Z281⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z4688 u124 124),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2340,Z5187,Z2340,Z2340⟩,⟨Z3075,Z6289,Z3075,Z3075⟩⟩,⟨⟨(R u90 Z505 90),(R Z4077 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1465,(R (R Z4793 u22 22) u72 72),Z1465,Z1465⟩,⟨(R u49 Z2510 49),(R (R Z5312 u20 20) u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),(R (R Z6819 u34 34) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4262 u22 22),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1782,(R Z4917 u76 76),Z1782,Z1782⟩,⟨(R u49 Z2706 49),(R Z5441 u124 124),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,(R (R (R Z7085 u34 34) u88 88) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R (R (R Z7502 u34 34) u88 88) u98 98),(R u1 Z92 1)⟩,⟨(R Z1020 u82 82),Z4510,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2168,(R Z5066 u20 20),Z2168,Z2168⟩,⟨(R u49 Z2927 49),Z5746,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3915,(R (R (R Z7762 u34 34) u44 44) u98 98),(R u15 Z320 15)⟩,⟨Z1287,(R Z4724 u124 124),Z1287,Z1287⟩,⟨Z2364,(R (R Z5207 u20 20) u22 22),Z2364,Z2364⟩,⟨(R u63 Z3140 63),(R (R (R Z6551 u34 34) u44 44) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4126 u22 22),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 Z1528 94),(R Z4812 u72 72),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2534 113),(R Z5348 u22 22),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),Z6860,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4296 u22 22),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,(R (R Z4939 u22 22) u76 76),Z1885,Z1885⟩,⟨Z2753,(R Z5486 u124 124),Z2753,Z2753⟩,⟨Z3540,(R Z7176 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z152,Z3764,(R Z7535 u88 88),Z152⟩,⟨Z1074,(R Z4548 u124 124),Z1074,Z1074⟩,⟨Z2219,(R Z5085 u22 22),Z2219,Z2219⟩,⟨Z2971,Z5846,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3988 u22 22) u72 72),Z7815,(R u1 Z408 1)⟩,⟨Z1350,(R (R Z4748 u72 72) u76 76),Z1350,Z1350⟩,⟨Z2387,(R Z5247 u20 20),Z2387,Z2387⟩,⟨Z3194,(R Z6714 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),Z4170,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1546 94),(R Z4854 u72 72),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z5371 u22 22) u124 124),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3375,Z6929,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z764 15),Z4327,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z4962 u76 76),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2794,Z5587,Z2794,Z2794⟩,⟨Z3582,(R Z7237 u82 82),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,(R (R Z7360 u34 34) u98 98),(R u65 Z20 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4428,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2089,(R Z5009 u76 76),Z2089,Z2089⟩,⟨(R u127 Z2847 127),Z5658,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R (R (R Z7647 u34 34) u44 44) u98 98),(R u65 Z232 65)⟩,⟨Z1168,Z4661,Z1168,Z1168⟩,⟨Z2303,Z5165,Z2303,Z2303⟩,⟨(R u63 Z3024 63),(R (R Z5990 u34 34) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z470,(R Z4046 u72 72),Z470,Z470⟩,⟨Z1401,(R (R Z4778 u20 20) u72 72),Z1401,Z1401⟩,⟨(R Z2477 u44 44),(R Z5297 u20 20),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3236 63),Z6777,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4230 u20 20),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1659,(R (R Z4899 u72 72) u124 124),Z1659,Z1659⟩,⟨(R u36 Z2664 36),(R (R Z5410 u22 22) u124 124),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3451,(R (R Z7000 u34 34) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,(R (R Z7447 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z964,Z4484,Z964,Z964⟩,⟨Z2133,(R Z5047 u76 76),Z2133,Z2133⟩,⟨(R Z2885 u40 40),Z5731,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u102 Z291 102),Z3878,(R (R Z7744 u34 34) u98 98),(R u102 Z291 102)⟩,⟨Z1235,Z4696,Z1235,Z1235⟩,⟨Z2344,Z5191,Z2344,Z2344⟩,⟨(R Z3092 u44 44),(R (R (R Z6362 u34 34) u88 88) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4092 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1470 u30 30),(R (R (R Z4797 u22 22) u72 72) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2518 49),(R Z5319 u22 22),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R (R Z6842 u34 34) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u94 Z714 94),(R Z4268 u22 22),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1808,(R (R (R Z4921 u20 20) u22 22) u76 76),Z1808,Z1808⟩,⟨(R u49 Z2717 49),Z5451,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3495,(R (R Z7108 u34 34) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3742,(R Z7509 u88 88),(R u65 Z116 65)⟩,⟨(R Z1044 u22 22),Z4528,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2178,(R Z5070 u20 20),Z2178,Z2178⟩,⟨(R u113 Z2943 113),(R Z5750 u124 124),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3951,(R (R Z7766 u34 34) u98 98),(R u79 Z344 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z4733 u72 72) u76 76),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R Z2372 u38 38),(R Z5214 u20 20),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3154 127),(R (R Z6558 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z576,Z4138,Z576,Z576⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z4835 u72 72),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2538 113),(R Z5352 u22 22),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3300 127),(R Z6875 u44 44),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4302 u22 22),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1896 u38 38),(R (R Z4945 u22 22) u76 76),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z5492 u124 124),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3546,(R (R (R Z7192 u34 34) u82 82) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3794,(R (R Z7557 u44 44) u88 88),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u94 Z1122 94),Z4624,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2229,Z5095,Z2229,Z2229⟩,⟨(R Z2987 u26 26),(R Z5850 u124 124),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4000 u72 72),(R Z7843 u44 44),(R u1 Z421 1)⟩,⟨Z1361,(R (R Z4752 u22 22) u72 72),Z1361,Z1361⟩,⟨(R u102 Z2391 102),(R Z5260 u20 20),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R Z3201 u30 30),(R Z6726 u44 44),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),Z4178,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4858 u72 72),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R Z5393 u22 22),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,Z6943,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z768 15),Z4344,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1989,(R Z4979 u76 76),Z1989,Z1989⟩,⟨(R u102 Z2798 102),Z5602,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3593,(R (R (R (R Z7252 u34 34) u44 44) u82 82) u98 98),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R (R (R Z7401 u34 34) u88 88) u98 98),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),Z4444,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2107,(R Z5030 u76 76),Z2107,Z2107⟩,⟨Z2855,Z5662,Z2855,Z2855⟩⟩,⟨⟨Z244,Z3860,(R (R Z7651 u34 34) u98 98),Z244⟩,⟨(R Z1177 u88 88),(R Z4668 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2315,Z5174,Z2315,Z2315⟩,⟨(R u63 Z3037 63),(R Z6102 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4057 u22 22) u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z4782 u20 20) u72 72) u124 124),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2492,(R Z5303 u20 20),Z2492,Z2492⟩,⟨(R u63 Z3247 63),(R Z6793 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4245 u20 20) u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4903 u72 72) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z5414 u22 22),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3456,(R Z7027 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,(R (R Z7451 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z969,Z4494,Z969,Z969⟩,⟨Z2142,(R Z5053 u76 76),Z2142,Z2142⟩,⟨(R u104 Z2897 104),Z5735,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z300,Z3882,(R (R (R Z7754 u34 34) u44 44) u98 98),Z300⟩,⟨(R Z1259 u26 26),Z4706,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2349,(R (R Z5196 u20 20) u22 22),Z2349,Z2349⟩,⟨(R Z3096 u44 44),(R (R Z6454 u34 34) u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4104 u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u94 Z1480 94),(R Z4802 u72 72),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2526 113),(R Z5323 u22 22),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R (R Z6846 u34 34) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4282 u22 22),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1814 u100 100),(R (R Z4926 u20 20) u76 76),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2732 113),Z5458,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3501,(R (R (R Z7132 u34 34) u44 44) u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R (R (R Z7523 u34 34) u88 88) u98 98),(R u65 Z127 65)⟩,⟨Z1051,Z4536,Z1051,Z1051⟩,⟨(R Z2187 u98 98),(R Z5075 u22 22),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2953 113),(R Z5821 u124 124),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z359,(R (R Z3975 u72 72) u76 76),Z7784,Z359⟩,⟨(R u90 Z1330 90),(R (R Z4738 u72 72) u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2378,(R Z5219 u20 20),Z2378,Z2378⟩,⟨(R u127 Z3165 127),(R (R Z6563 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4146,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R Z4841 u72 72),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u49 Z2543 49),(R (R Z5361 u22 22) u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z6881,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4306 u22 22) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R (R Z4949 u22 22) u76 76),Z1911,Z1911⟩,⟨Z2781,(R Z5497 u124 124),Z2781,Z2781⟩,⟨Z3555,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3814,(R Z7564 u88 88),(R u1 Z195 1)⟩,⟨Z1132,Z4632,Z1132,Z1132⟩,⟨Z2237,Z5116,Z2237,Z2237⟩,⟨(R Z2991 u26 26),(R Z5864 u124 124),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4008 u72 72),Z7850,(R u65 Z437 65)⟩,⟨Z1371,(R Z4763 u72 72),Z1371,Z1371⟩,⟨Z2397,(R Z5264 u20 20),Z2397,Z2397⟩,⟨(R u94 Z3212 94),(R (R Z6738 u34 34) u98 98),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4189 u20 20) u22 22),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4882 u72 72),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),(R Z5398 u22 22),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,(R (R Z6961 u34 34) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4356,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u104 Z2004 104),(R Z4987 u76 76),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2811 63),Z5607,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3614,(R (R (R Z7256 u34 34) u82 82) u98 98),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z7287 u82 82),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4362 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z4994 u76 76),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2824 63),Z5647,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3829,(R (R Z7593 u34 34) u98 98),(R u1 Z207 1)⟩,⟨Z1142,(R Z4644 u124 124),Z1142,Z1142⟩,⟨(R (R Z2289 u100 100) u124 124),Z5141,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u90 Z3009 90),Z5870,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4028 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R (R (R Z4768 u20 20) u22 22) u72 72),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5287 u20 20),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3218 94),(R (R (R Z6754 u34 34) u82 82) u98 98),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4194 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u30 30),(R Z4888 u72 72),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2634 113),(R Z5403 u22 22),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R (R Z6992 u34 34) u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R (R Z7424 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z949,Z4458,Z949,Z949⟩,⟨Z2113,(R Z5038 u76 76),Z2113,Z2113⟩,⟨Z2874,Z5702,Z2874,Z2874⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3866,(R (R (R Z7736 u34 34) u44 44) u98 98),(R (R Z271 u22 22) u38 38)⟩,⟨Z1191,Z4680,Z1191,Z1191⟩,⟨Z2331,Z5184,Z2331,Z2331⟩,⟨(R u127 Z3063 127),(R (R Z6213 u44 44) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4064 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z4788 u22 22) u72 72),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u104 Z2498 104),(R Z5309 u20 20),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3253 127),(R Z6803 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4255 u22 22),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u36 Z1771 36),(R Z4910 u76 76),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2699 u100 100) u124 124),Z5436,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3464,(R Z7051 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3721,Z7486,Z88⟩,⟨(R (R Z1017 u82 82) u88 88),Z4503,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2163,(R Z5058 u20 20),Z2163,Z2163⟩,⟨(R u49 Z2920 49),(R Z5741 u124 124),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3898 u76 76),(R (R (R Z7759 u34 34) u44 44) u98 98),(R u15 Z314 15)⟩,⟨(R u90 Z1267 90),(R Z4716 u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,(R (R Z5204 u20 20) u22 22),Z2358,Z2358⟩,⟨(R u63 Z3127 63),(R (R Z6539 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4120 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,(R Z4809 u72 72),Z1491,Z1491⟩,⟨(R u113 Z2531 113),(R Z5341 u22 22),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),Z6852,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4290 u22 22),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R Z4935 u20 20) u76 76) u124 124),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2744 113),Z5463,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3524,(R Z7163 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R (R (R Z7529 u34 34) u88 88) u98 98),Z141⟩,⟨Z1070,(R Z4545 u124 124),Z1070,Z1070⟩,⟨(R Z2214 u44 44),(R Z5082 u22 22),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2965,Z5840,Z2965,Z2965⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z3985 u22 22) u72 72),(R Z7808 u44 44),(R Z377 u40 40)⟩,⟨Z1344,(R (R Z4745 u72 72) u76 76),Z1344,Z1344⟩,⟨(R u102 Z2383 102),(R Z5241 u20 20),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3183,Z6697,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z619 15),Z4164,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R Z4851 u72 72),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2568 113),(R Z5368 u22 22),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,(R (R (R Z6907 u34 34) u82 82) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z761 15),Z4318,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z4955 u76 76),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2790,(R Z5506 u124 124),Z2790,Z2790⟩,⟨Z3575,(R Z7234 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R (R Z7333 u34 34) u98 98),(R u1 Z14 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4422,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),(R Z5005 u76 76),(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R u127 Z2840 127),(R Z5652 u124 124),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3842,(R (R Z7643 u34 34) u98 98),(R u65 Z225 65)⟩,⟨Z1154,Z4652,Z1154,Z1154⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z5145,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3018,Z5958,Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4038 u72 72),Z459,Z459⟩,⟨Z1393,(R (R Z4773 u20 20) u72 72),Z1393,Z1393⟩,⟨Z2454,(R Z5294 u20 20),Z2454,Z2454⟩,⟨(R u63 Z3232 63),(R Z6762 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z678,(R Z4210 u20 20),Z678,Z678⟩,⟨(R u94 Z1644 94),(R Z4894 u72 72),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2647,(R Z5407 u22 22),Z2647,Z2647⟩,⟨Z3436,(R (R Z6997 u34 34) u98 98),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7432,(R u65 Z34 65)⟩,⟨Z960,Z4470,Z960,Z960⟩,⟨Z2122,(R Z5044 u76 76),Z2122,Z2122⟩,⟨(R Z2882 u40 40),Z5728,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u102 Z282 102),Z3875,(R (R Z7740 u34 34) u98 98),(R u102 Z282 102)⟩,⟨(R (R Z1204 u20 20) u22 22),Z4690,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2341,(R Z5188 u124 124),Z2341,Z2341⟩,⟨Z3080,(R (R Z6310 u34 34) u98 98),Z3080,Z3080⟩⟩,⟨⟨(R Z507 u76 76),(R Z4078 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1466,(R (R Z4794 u22 22) u72 72),Z1466,Z1466⟩,⟨(R u49 Z2511 49),(R Z5314 u22 22),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R Z6824 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z710,(R Z4263 u22 22),Z710,Z710⟩,⟨Z1783,(R Z4918 u76 76),Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z5442,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3489,(R (R Z7090 u44 44) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R Z7503 u88 88),(R u1 Z102 1)⟩,⟨(R Z1021 u88 88),Z4512,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2169,(R Z5067 u20 20),Z2169,Z2169⟩,⟨(R u49 Z2930 49),Z5747,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3922,(R (R Z7763 u34 34) u98 98),(R u79 Z340 79)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4726,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2367,(R Z5209 u20 20),Z2367,Z2367⟩,⟨(R u127 Z3151 127),(R (R (R Z6552 u34 34) u44 44) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z567,(R Z4128 u22 22),Z567,Z567⟩,⟨(R u94 Z1530 94),(R Z4827 u72 72),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2535 113),(R Z5349 u22 22),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),Z6862,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4298 u22 22),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),(R (R Z4940 u22 22) u76 76),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2755,Z5488,Z2755,Z2755⟩,⟨Z3542,(R (R (R Z7178 u34 34) u82 82) u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3765,(R (R Z7541 u44 44) u88 88),(R u36 Z154 36)⟩,⟨Z1075,Z4550,Z1075,Z1075⟩,⟨Z2223,(R (R Z5086 u22 22) u124 124),Z2223,Z2223⟩,⟨Z2976,Z5847,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z411 1),(R Z3990 u72 72),Z7816,(R u1 Z411 1)⟩,⟨Z1351,(R (R (R Z4749 u72 72) u76 76) u124 124),Z1351,Z1351⟩,⟨(R u102 Z2388 102),(R Z5254 u20 20),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3198,Z6716,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z630 15),Z4172,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1550 94),(R Z4855 u72 72),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2594,(R Z5372 u22 22),Z2594,Z2594⟩,⟨Z3376,Z6934,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z765 15),Z4328,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z4963 u76 76),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2795 102),(R Z5596 u124 124),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3585,(R (R (R Z7248 u34 34) u82 82) u98 98),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R (R Z7361 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z917,Z4438,Z917,Z917⟩,⟨Z2095,(R (R Z5010 u76 76) u124 124),Z2095,Z2095⟩,⟨(R u127 Z2849 127),Z5659,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3849,(R (R Z7648 u34 34) u98 98),(R u65 Z237 65)⟩,⟨Z1171,Z4662,Z1171,Z1171⟩,⟨Z2304,Z5169,Z2304,Z2304⟩,⟨(R u63 Z3025 63),(R (R Z5991 u34 34) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z472,(R Z4048 u72 72),Z472,Z472⟩,⟨Z1404,(R (R Z4779 u20 20) u72 72),Z1404,Z1404⟩,⟨(R Z2478 u40 40),(R Z5299 u20 20),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3237 63),(R (R Z6783 u34 34) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z693,(R Z4238 u20 20),Z693,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4900 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2669 u20 20),(R Z5411 u22 22),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3452,Z7006,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3701,(R (R (R Z7448 u34 34) u44 44) u98 98),(R u1 Z38 1)⟩,⟨Z965,Z4486,Z965,Z965⟩,⟨Z2134,(R Z5050 u76 76),Z2134,Z2134⟩,⟨Z2886,Z5732,Z2886,Z2886⟩⟩,⟨⟨(R u102 Z292 102),Z3879,(R (R Z7745 u34 34) u98 98),(R u102 Z292 102)⟩,⟨Z1247,Z4698,Z1247,Z1247⟩,⟨Z2345,(R Z5192 u124 124),Z2345,Z2345⟩,⟨Z3093,(R (R (R Z6363 u34 34) u88 88) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z518 15),(R Z4096 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1471 u30 30),(R (R Z4798 u22 22) u72 72),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2519 49),(R Z5320 u22 22),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z6843 u34 34) u44 44) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z719,(R Z4269 u22 22),Z719,Z719⟩,⟨Z1809,(R (R Z4922 u20 20) u76 76),Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R Z5452 u124 124),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R (R Z7128 u34 34) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3745,(R Z7510 u88 88),(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),Z4530,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2183 u98 98),(R (R Z5071 u20 20) u124 124),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u113 Z2946 113),Z5751,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3966 u124 124),(R (R Z7767 u34 34) u98 98),(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),(R (R (R Z4734 u20 20) u72 72) u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2375,(R Z5215 u20 20),Z2375,Z2375⟩,⟨(R u127 Z3162 127),(R (R Z6559 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,Z4140,Z579,Z579⟩,⟨(R u94 Z1534 94),(R (R Z4836 u72 72) u124 124),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2540 113),(R Z5356 u22 22),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3316 u124 124),(R Z6877 u44 44),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4303 u22 22),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1899 102),(R (R Z4946 u22 22) u76 76),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z5493,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3547,(R (R Z7203 u82 82) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3810,(R (R Z7558 u44 44) u88 88),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4626,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2230,Z5098,Z2230,Z2230⟩,⟨(R Z2988 u26 26),Z5851,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4002 u72 72),(R Z7845 u44 44),(R u1 Z423 1)⟩,⟨Z1362,(R Z4753 u72 72),Z1362,Z1362⟩,⟨(R u102 Z2392 102),(R Z5261 u20 20),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3208,Z6728,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),(R Z4184 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4879 u72 72),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),(R Z5394 u22 22),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3394,(R (R (R Z6949 u34 34) u88 88) u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z787 79),Z4346,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1998 u40 40),(R Z4980 u76 76),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u102 Z2799 102),Z5604,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3595,(R (R (R Z7253 u34 34) u82 82) u98 98),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R Z7403 u88 88),(R u65 Z25 65)⟩,⟨(R Z939 u20 20),Z4450,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2108,(R Z5033 u76 76),Z2108,Z2108⟩,⟨Z2859,(R Z5685 u124 124),Z2859,Z2859⟩⟩,⟨⟨Z247,Z3861,Z7682,Z247⟩,⟨(R Z1179 u88 88),Z4672,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2318,Z5175,Z2318,Z2318⟩,⟨(R u127 Z3056 127),(R (R Z6130 u34 34) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4058 u22 22) u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1421 90),(R (R Z4783 u20 20) u72 72),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2493,(R Z5304 u20 20),Z2493,Z2493⟩,⟨(R u127 Z3248 127),(R Z6794 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4247 u20 20) u124 124),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4904 u20 20) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2695 u124 124),(R (R Z5415 u22 22) u124 124),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3458,Z7034,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R (R Z7452 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z1004,Z4496,Z1004,Z1004⟩,⟨Z2143,(R (R Z5054 u76 76) u124 124),Z2143,Z2143⟩,⟨(R u104 Z2899 104),(R Z5736 u124 124),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z302 15),Z3883,(R (R Z7755 u34 34) u98 98),(R u15 Z302 15)⟩,⟨(R Z1260 u26 26),Z4708,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2351,(R (R Z5197 u20 20) u22 22),Z2351,Z2351⟩,⟨(R Z3097 u44 44),(R (R Z6455 u34 34) u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4106 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 Z1481 94),(R Z4805 u72 72),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2527 113),(R Z5324 u22 22),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R (R Z6847 u34 34) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4284 u22 22),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1815 u100 100),(R (R Z4929 u20 20) u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2733 113),Z5459,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3503,(R (R Z7133 u34 34) u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R (R (R Z7525 u34 34) u88 88) u98 98),(R u65 Z128 65)⟩,⟨Z1052,Z4538,Z1052,Z1052⟩,⟨(R Z2188 u98 98),(R Z5076 u22 22),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u113 Z2955 113),Z5822,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z365,(R (R Z3976 u72 72) u76 76),(R Z7790 u44 44),Z365⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z4739 u72 72) u76 76),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u102 Z2379 102),(R (R Z5220 u20 20) u124 124),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3166 127),(R (R Z6566 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4148,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z4842 u72 72),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2545 49),(R Z5362 u22 22),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,Z6882,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4307 u22 22) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,(R (R (R Z4950 u22 22) u76 76) u124 124),Z1912,Z1912⟩,⟨(R u102 Z2782 102),Z5499,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3559,(R Z7215 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3817,(R Z7566 u88 88),(R u1 Z199 1)⟩,⟨Z1133,Z4634,Z1133,Z1133⟩,⟨Z2238,Z5120,Z2238,Z2238⟩,⟨Z2997,Z5865,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z440 65),(R Z4018 u72 72),Z7851,(R u65 Z440 65)⟩,⟨Z1375,(R Z4764 u72 72),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5265 u20 20),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3213 94),Z6744,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4190 u20 20) u22 22),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4884 u72 72),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R Z5399 u22 22),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,(R (R Z6972 u34 34) u98 98),Z3412,Z3412⟩⟩,⟨⟨Z811,Z4357,Z811,Z811⟩,⟨(R u104 Z2006 104),(R Z4988 u76 76),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2814 63),(R Z5630 u124 124),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,(R Z7263 u82 82),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37391 ok37391)
