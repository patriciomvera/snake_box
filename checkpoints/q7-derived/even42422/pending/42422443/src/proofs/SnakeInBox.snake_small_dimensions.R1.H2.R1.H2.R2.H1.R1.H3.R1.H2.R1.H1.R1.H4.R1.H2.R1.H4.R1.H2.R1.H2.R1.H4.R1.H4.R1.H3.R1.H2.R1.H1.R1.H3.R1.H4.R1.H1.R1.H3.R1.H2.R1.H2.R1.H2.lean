import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s23861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877534855512118) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 105012487651336) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929188018558074372242) (lf 111059801817096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153060609606975676) (lf 1098989367538040880) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 9740205152083657170950) (lf 819750793317302296) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 133602945163411) (lf 105015977410596) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990891) (lf 9932505108) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 8560181066288524214332) (lf 3522847) (lf 3522847))) (node (node (lf 46731190542357) (lf 7600842277067709333544) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 891820491177246788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846250187) (lf 909828284765110308) (lf 16846250187) (lf 16846250187)) (node (lf 3277139) (lf 1044950569519480914) (lf 3277139) (lf 3277139))) (node (node (lf 103364630315148) (lf 1116992771199664182) (lf 103364630315148) (lf 103364630315148)) (node (lf 12101532530700077023300) (lf 9002677715489687502856) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16712114405) (lf 9002920926362240368678) (lf 16712114405) (lf 16712114405)) (lf 107214597963800))) (node (node (node (lf 1597575) (lf 117660831105096) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1044909887320743944) (lf 1400875) (lf 1400875)) (node (lf 1098995421161226388) (lf 81373255860236) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023663) (lf 7231952437086679138354) (lf 2023663) (lf 2023663))) (node (node (lf 11476885643) (lf 136347495497752) (lf 11476885643) (lf 11476885643)) (node (lf 134153036562580) (lf 105014769352746) (lf 134153036562580) (lf 134153036562580)) (node (lf 16443580645) (lf 107762072190996) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 111063828348996) (lf 3457327) (lf 3457327))) (node (node (lf 5838675991) (lf 9297996775047603634216) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 1098987173548294214) (lf 1564855) (lf 1564855)) (node (lf 16175194287) (lf 1098986069003108388) (lf 16175194287) (lf 16175194287)) (lf 3228003)) (node (node (lf 1335331) (lf 9150539925943575281722) (lf 1335331) (lf 1335331)) (node (lf 7315529803) (lf 765686706665242632) (lf 7315529803) (lf 7315529803)) (node (lf 16577880279) (lf 7231925411090868355114) (lf 16577880279) (lf 16577880279)) (lf 89620667236380))) (node (node (node (lf 4630814725) (lf 1080980466318344259) (lf 4630814725) (lf 4630814725)) (node (lf 1540266) (lf 936853735249412108) (lf 1540266) (lf 1540266)) (node (lf 2040023) (lf 8560172032700990390284) (lf 2040023) (lf 2040023)) (node (lf 2105585) (lf 7748515317645549535288) (lf 2105585) (lf 2105585))) (node (node (lf 1695887) (lf 6715398554930970476572) (lf 1695887) (lf 1695887)) (node (lf 9076653869361651925158) (lf 115461539381296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16040911015) (lf 9932996628) (lf 16040911015) (lf 16040911015)) (node (lf 3440955) (lf 7674755370644922777670) (lf 3440955) (lf 3440955))) (node (node (lf 1946378251) (lf 9150548923247225389096) (lf 1946378251) (lf 1946378251)) (node (lf 1728707) (lf 115461539594322) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991998988336) (lf 127550597431332) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539313)) (node (node (lf 56628540137479) (lf 1117024657037197384) (lf 56628540137479) (lf 56628540137479)) (node (lf 114912858300615) (lf 74774038839304) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905641238713) (lf 882803388063301680) (lf 136905641238713) (lf 136905641238713)) (lf 927848736896958504))) (node (node (node (lf 13355786375) (lf 783712100156669976) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260750) (lf 891817739512496148) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2105553) (lf 936830091722522644) (lf 2105553) (lf 2105553)) (node (lf 3375385) (lf 8560226100085774745656) (lf 3375385) (lf 3375385))) (node (node (lf 5570207763) (lf 963856087936204828) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 860290895269298232) (lf 1531963) (lf 1531963)) (node (lf 136904835915945) (lf 101158828245028) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162439) (lf 115462277578826) (lf 3162439) (lf 3162439))) (node (node (lf 33537051025429) (lf 7822347324439237607470) (lf 33537051025429) (lf 33537051025429)) (node (lf 98531217821732469624815622) (lf 7305541231908302716936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443662515) (lf 101166210285606) (lf 16443662515) (lf 16443662515)) (lf 3506557)) (node (node (lf 8486322024707295297670) (lf 105013293342740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16174948559) (lf 7305757404690416893960) (lf 16174948559) (lf 16174948559)) (node (lf 16846315707) (lf 936856480001851440) (lf 16846315707) (lf 16846315707)) (lf 927837191689322542)))) (node (node (node (node (lf 90119) (lf 1135014320695902262) (lf 90119) (lf 90119)) (node (lf 57727649128457) (lf 828737104602660872) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135158341) (lf 8560226073697495678984) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056887) (lf 114356457701424) (lf 1056887) (lf 1056887))) (node (node (lf 92368171745412) (lf 1116988373152940056) (lf 92368171745412) (lf 92368171745412)) (node (lf 16443187379) (lf 111057050353700) (lf 16443187379) (lf 16443187379)) (node (lf 8929278100447367282850) (lf 7674647256766074994708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 936852083834486844) (lf 3260709) (lf 3260709))) (node (node (lf 10537312403) (lf 9297942731852075089960) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860061) (lf 13154115652) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389501035) (lf 101162317971492) (lf 8389501035) (lf 8389501035)) (node (lf 3359063) (lf 1099005860212736104) (lf 3359063) (lf 3359063))) (node (node (lf 188431) (lf 9150539923744552026166) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 828737101985251336) (lf 1663051) (lf 1663051)) (node (lf 16443547861) (lf 936839989206581286) (lf 16443547861) (lf 16443547861)) (lf 116561319460888))) (node (node (node (lf 1335443) (lf 136352529055816) (lf 1335443) (lf 1335443)) (node (lf 10994736881380318601250) (lf 860268902083624972) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12617996332616565440534) (lf 9395535884) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105473) (lf 882803390747803698) (lf 2105473) (lf 2105473))) (node (node (lf 1946263563) (lf 1135023662652096536) (lf 1946263563) (lf 1946263563)) (node (lf 30239992635415) (lf 909832139498405930) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892455) (lf 8560181044298291658772) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 7748569367438147846212) (lf 3244337) (lf 3244337))) (node (node (lf 14429642899) (lf 1080956277062434856) (lf 14429642899) (lf 14429642899)) (node (lf 8657543217) (lf 1044946177043005514) (lf 8657543217) (lf 8657543217)) (node (lf 16040911023) (lf 108858899480612) (lf 16040911023) (lf 16040911023)) (lf 3178857)) (node (node (lf 417827) (lf 9298276008120105762874) (lf 417827) (lf 417827)) (node (lf 7315480589) (lf 8560054936911655288840) (lf 7315480589) (lf 7315480589)) (node (lf 16577650871) (lf 7748515309948968140842) (lf 16577650871) (lf 16577650871)) (lf 963877533110681628))) (node (node (node (lf 10000375941) (lf 981902379597906006) (lf 10000375941) (lf 10000375941)) (node (lf 26941189349415) (lf 9396019212) (lf 26941189349415) (lf 26941189349415)) (node (lf 12765696389844703002650) (lf 9002902897670079692812) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3219847) (lf 9002893914660080746552) (lf 3219847) (lf 3219847))) (node (node (lf 9597722761) (lf 9150368772665060474908) (lf 9597722761) (lf 9597722761)) (node (lf 1515577) (lf 134153237332016) (lf 1515577) (lf 1515577)) (node (lf 9076870068535266164902) (lf 91262686642212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375425) (lf 114362497499206) (lf 3375425) (lf 3375425))) (node (node (lf 85232590957988797898440714) (lf 9298239969427482083368) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 125908377182341) (lf 15570108511) (lf 125908377182341) (lf 125908377182341)) (node (lf 140753663541456) (lf 828753594659766310) (lf 140753663541456) (lf 140753663541456)) (lf 3309941)) (node (node (lf 100617059377319) (lf 8855401038958056620110) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 97865662087176) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712016057) (lf 882806686598234160) (lf 16712016057) (lf 16712016057)) (lf 981891932425502760))) (node (node (node (lf 13355901063) (lf 1080949679992307736) (lf 13355901063) (lf 13355901063)) (node (lf 7583703081) (lf 945860935041040404) (lf 7583703081) (lf 7583703081)) (node (lf 942183) (lf 1098959680723779604) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 9002956965054864048184) (lf 3490073) (lf 3490073))) (node (node (lf 10403094675) (lf 1134992876326420508) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 936849883938816056) (lf 67623924949035) (lf 67623924949035)) (node (lf 9150666052579048063144) (lf 111055640854564) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342663) (lf 1044946171472969802) (lf 3342663) (lf 3342663))) (node (node (lf 85835946946058649289785356) (lf 8855392014166615818286) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035941177349128326) (lf 666607514057605128) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846315699) (lf 7748515307749944885286) (lf 16846315699) (lf 16846315699)) (lf 3408255)) (node (node (lf 22542605918217) (lf 107764958093380) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 7453367386077380771848) (lf 1728595) (lf 1728595)) (node (lf 9298289549712696230074) (lf 107759387836464) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 963865988708352046)))) (node (node (node (node (lf 1106053) (lf 963877535123947578) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 891817738707189768) (lf 128105521160359) (lf 128105521160359)) (node (lf 1531270608053633044) (lf 127552476479496) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14093889000144529899614) (lf 115455969345584) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 5033287691) (lf 1080963973643681816) (lf 5033287691) (lf 5033287691)) (node (lf 12685090965) (lf 778276) (lf 12685090965) (lf 12685090965)) (node (lf 7047258181) (lf 7674674278363839266836) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 7453376426261984362564) (lf 3211559) (lf 3211559))) (node (node (lf 117108525670533) (lf 7896026211044618059816) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107357) (lf 909835989198389318) (lf 12685107357) (lf 12685107357)) (node (lf 7584211023) (lf 12616957988) (lf 7584211023) (lf 7584211023)) (lf 3440987)) (node (node (lf 1564827) (lf 9150666024534118629430) (lf 1564827) (lf 1564827)) (node (lf 7181393995) (lf 936823494652755976) (lf 7181393995) (lf 7181393995)) (node (lf 8121147447) (lf 127554489745446) (lf 8121147447) (lf 8121147447)) (lf 131954482479128))) (node (node (node (lf 872488965) (lf 981897981551394894) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 860280996711710732) (lf 11745452171) (lf 11745452171)) (node (lf 16577650899) (lf 9395634188) (lf 16577650899) (lf 16577650899)) (node (lf 8658034801) (lf 115460666966066) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286285) (lf 6420223628153316507676) (lf 1286285) (lf 1286285)) (node (lf 101717107957927) (lf 1098983323848310826) (lf 101717107957927) (lf 101717107957927)) (node (lf 7449927719) (lf 909808495837659156) (lf 7449927719) (lf 7449927719)) (node (lf 3309875) (lf 9002947964452679057476) (lf 3309875) (lf 3309875))) (node (node (lf 963870385950048390) (lf 8855364989270316662824) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 945870277333106768) (lf 1597507) (lf 1597507)) (node (lf 62129856946225) (lf 13959299108) (lf 62129856946225) (lf 62129856946225)) (lf 3244397)) (node (node (lf 1315073083908046852) (lf 1117005965339246664) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7315431437) (lf 846751500763267080) (lf 7315431437) (lf 7315431437)) (node (lf 66528306077753) (lf 891806191956049962) (lf 66528306077753) (lf 66528306077753)) (lf 1116999920441557020))) (node (node (node (lf 2617319431) (lf 1080983770423492698) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 1098983321835044876) (lf 61026049810471) (lf 61026049810471)) (node (lf 137453652033738) (lf 114358605185036) (lf 137453652033738) (lf 137453652033738)) (node (lf 3490055) (lf 108863999754296) (lf 3490055) (lf 3490055))) (node (node (lf 9530605704) (lf 8855256896282189807644) (lf 9530605704) (lf 9530605704)) (node (lf 66524279136281) (lf 936853737799548978) (lf 66524279136281) (lf 66524279136281)) (node (lf 66528037642313) (lf 909818389160312868) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506497) (lf 127556637229126) (lf 3506497) (lf 3506497))) (node (node (lf 14698127515) (lf 9150404811357684154414) (lf 14698127515) (lf 14698127515)) (node (lf 1026937276495052932) (lf 16375513183) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852679251) (lf 945847186716229670) (lf 7852679251) (lf 7852679251)) (lf 3424633)) (node (node (lf 127005875314855) (lf 8855419056655101018196) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071971074416623758) (lf 7305739390291907379208) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389615675) (lf 945857082320945200) (lf 8389615675) (lf 8389615675)) (lf 1116999921246863400))) (node (node (node (lf 22541666164743) (lf 819747494782369816) (lf 22541666164743) (lf 22541666164743)) (node (lf 63225878470707) (lf 105013293449236) (lf 63225878470707) (lf 63225878470707)) (node (lf 1925349) (lf 747678909252026388) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 1044936275868319800) (lf 3391773) (lf 3391773))) (node (node (lf 14161207443) (lf 9298113862040845713436) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 1044936275599810616) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117024664621449384) (lf 7248150564) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359055) (lf 127557308317776) (lf 3359055) (lf 3359055))) (node (node (lf 10478020865789331144716) (lf 9150666020136072118318) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 40136939708425) (lf 6936642379230459625480) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528306159701) (lf 7674737338654227218470) (lf 66528306159701) (lf 66528306159701)) (lf 95668450910254)) (node (node (lf 57727649128487) (lf 860264503768612872) (lf 57727649128487) (lf 57727649128487)) (node (lf 63227757748243) (lf 882780301003620360) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926889558125) (lf 13288128560) (lf 70926889558125) (lf 70926889558125)) (lf 1080959579020197934)))) (node (node (node (node (lf 1597573) (lf 1116999922454822970) (lf 1597573) (lf 1597573)) (node (lf 127555698237606) (lf 945830694914506760) (lf 127555698237606) (lf 127555698237606)) (node (lf 16443416773) (lf 9003056017858387312648) (lf 16443416773) (lf 16443416773)) (node (lf 2105535) (lf 16375513136) (lf 2105535) (lf 2105535))) (node (node (lf 10403029131) (lf 1080966172666970136) (lf 10403029131) (lf 10403029131)) (node (lf 103366442500244) (lf 7248535588) (lf 103366442500244) (lf 103366442500244)) (node (lf 7315693605) (lf 9002839851673342902292) (lf 7315693605) (lf 7315693605)) (node (lf 3309867) (lf 8560181070686570725444) (lf 3309867) (lf 3309867))) (node (node (lf 1237015) (lf 837761894499958824) (lf 1237015) (lf 1237015)) (node (lf 1548445) (lf 13288333382) (lf 1548445) (lf 1548445)) (node (lf 7449731119) (lf 945863679390810148) (lf 7449731119) (lf 7449731119)) (lf 3318163)) (node (node (lf 104463940632718) (lf 1080966172667084858) (lf 104463940632718) (lf 104463940632718)) (node (lf 1053955576127045770) (lf 747672308155727880) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986667575) (lf 891806189405732906) (lf 7986667575) (lf 7986667575)) (lf 878294296783290396))) (node (node (node (lf 1409392645) (lf 1135020368882270286) (lf 1409392645) (lf 1409392645)) (node (lf 15771984011) (lf 882810539720867852) (lf 15771984011) (lf 15771984011)) (node (lf 118211661586583) (lf 7305793435686459179020) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050865) (lf 103366441533496) (lf 17249050865) (lf 17249050865))) (node (node (lf 5301985295) (lf 7822176177757792567324) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 107764957872176) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577798375) (lf 936830093601931284) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 134153572876356) (lf 3506487) (lf 3506487))) (node (node (lf 10330320810210796666888) (lf 8855392010868080934952) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 680003) (lf 1098992671106433104) (lf 680003) (lf 680003)) (node (lf 70926084186161) (lf 1098993765584617508) (lf 70926084186161) (lf 70926084186161)) (lf 3441009)) (node (node (lf 1315106069256880132) (lf 1135023662652096584) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 43435743043599) (lf 936823494652854280) (lf 43435743043599) (lf 43435743043599)) (node (lf 13872528070710259417144) (lf 8560226092389193351210) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 878301994170105896))) (node (node (node (lf 79187223900077411688054791) (lf 1135039058432458864) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 131403384971431) (lf 860285395295158292) (lf 131403384971431) (lf 131403384971431)) (node (lf 1126020317460381850) (lf 9396125708) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178773) (lf 111063023042616) (lf 3178773) (lf 3178773))) (node (node (lf 13959790728) (lf 8855274910680699322396) (lf 13959790728) (lf 13959790728)) (node (lf 12416639145) (lf 11946156082) (lf 12416639145) (lf 12416639145)) (node (lf 108807751488355205487820872) (lf 91266713174052) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195205) (lf 9003056051943247773766) (lf 3195205) (lf 3195205))) (node (node (lf 14698111115) (lf 963865983540854830) (lf 14698111115) (lf 14698111115)) (node (lf 56630687883271) (lf 134153237332076) (lf 56630687883271) (lf 56630687883271)) (node (lf 7718199347) (lf 7674647266661679644710) (lf 7718199347) (lf 7718199347)) (lf 3187075)) (node (node (lf 6715398561535624495238) (lf 9150666042126304673878) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965263) (lf 101164197019656) (lf 7583965263) (lf 7583965263)) (node (lf 16980599019) (lf 1044938474622779440) (lf 16980599019) (lf 16980599019)) (lf 878301994572759086))) (node (node (node (lf 40134926082057) (lf 963862685005709336) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550856883) (lf 12818186276) (lf 12550856883) (lf 12550856883)) (node (lf 1925351) (lf 828743699055116308) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 107764756545596) (lf 3359007) (lf 3359007))) (node (node (lf 7748434236364146507923) (lf 9298275991627431346204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 891817742196850748) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449960523) (lf 936846584397053988) (lf 7449960523) (lf 7449960523)) (node (lf 3539279) (lf 1098992666073202768) (lf 3539279) (lf 3539279))) (node (node (lf 846763051944411276) (lf 8855274924974350483510) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729796874309) (lf 7674512142180183867400) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712114419) (lf 7674755353052736733222) (lf 16712114419) (lf 16712114419)) (lf 107212852920344)) (node (node (lf 31339370061861) (lf 105012487553032) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020455122562727954) (lf 108860778528776) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 14020102025499227619388) (lf 936859778536783920) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 1135014320159031342))))) (node (node (node (node (node (lf 90117) (lf 981891933365026870) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 860285394489851912) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206032956583854226) (lf 8560199052099731406856) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140754468946108) (lf 945870276460675120) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 9740205152083657170948) (lf 95662343831576) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8929061901273685835922) (lf 107764957872164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925315) (lf 1044916484390125588) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 111063291478076) (lf 3178789) (lf 3178789))) (node (node (lf 10182728842672787832836) (lf 7822203205952626606120) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548349) (lf 936856481008582724) (lf 1548349) (lf 1548349)) (node (lf 16846250155) (lf 936849882931986468) (lf 16846250155) (lf 16846250155)) (node (lf 3293523) (lf 15570141288) (lf 3293523) (lf 3293523))) (node (node (lf 270359) (lf 1135007169977581622) (lf 270359) (lf 270359)) (node (lf 12101424440460528091144) (lf 747672307484622856) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16712114389) (lf 7748569350945473429542) (lf 16712114389) (lf 16712114389)) (lf 107214866432024))) (node (node (node (lf 1204363) (lf 119859854393416) (lf 1204363) (lf 1204363)) (node (lf 32438747488267) (lf 105012488142856) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761367) (lf 828739301008506892) (lf 1761367) (lf 1761367)) (node (lf 2023615) (lf 7674674294856513683506) (lf 2023615) (lf 2023615))) (node (node (lf 13624369291) (lf 1080977167783411736) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 860285396771553322) (lf 1499191) (lf 1499191)) (node (lf 15638241477) (lf 8560172037099036901396) (lf 15638241477) (lf 15638241477)) (node (lf 3506479) (lf 8560199085085080240196) (lf 3506479) (lf 3506479))) (node (node (lf 3691175943) (lf 927833887450136616) (lf 3691175943) (lf 3691175943)) (node (lf 1564847) (lf 945866985240674378) (lf 1564847) (lf 1564847)) (node (lf 16040943823) (lf 936857579513495588) (lf 16040943823) (lf 16040943823)) (lf 3260771)) (node (node (lf 303139) (lf 9298113878533520130106) (lf 303139) (lf 303139)) (node (lf 5436432397) (lf 7231889363602151653384) (lf 5436432397) (lf 5436432397)) (node (lf 16577880247) (lf 7674647268860702900266) (lf 16577880247) (lf 16577880247)) (lf 107212853280796))) (node (node (node (lf 9463472261) (lf 1080980471888609364) (lf 9463472261) (lf 9463472261)) (node (lf 1392780) (lf 945860934504169484) (lf 1392780) (lf 1392780)) (node (lf 2040021) (lf 882782500026875916) (lf 2040021) (lf 2040021)) (node (lf 3162371) (lf 107764488110136) (lf 3162371) (lf 3162371))) (node (node (lf 11745222795) (lf 783712101901647900) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 1564720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577781959) (lf 134150351650836) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 111063962566726) (lf 3506491) (lf 3506491))) (node (node (lf 3959660571) (lf 8855419032465845207080) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 115455969452114) (lf 1613893) (lf 1613893)) (node (lf 111225898279995991730552880) (lf 134148204101668) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3178869)) (node (node (lf 88858040197222780681601030) (lf 1135039055815114824) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967755) (lf 1098953083654111240) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712114361) (lf 945853783786012720) (lf 16712114361) (lf 16712114361)) (lf 954870334661230632))) (node (node (node (lf 11208351879) (lf 837755296490422296) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 909832138022010900) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2097360) (lf 945837291111481364) (lf 2097360) (lf 2097360)) (node (lf 3408153) (lf 936849884811231288) (lf 3408153) (lf 3408153))) (node (node (lf 3422773267) (lf 981870486714122268) (lf 3422773267) (lf 3422773267)) (node (lf 33539064487979) (lf 882810542673657912) (lf 33539064487979) (lf 33539064487979)) (node (lf 136904835899561) (lf 103358119936036) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211591) (lf 127556905664586) (lf 3211591) (lf 3211591))) (node (node (lf 18143888187405) (lf 8855364992568851546158) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 76974940848136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880275) (lf 8560118003799113007142) (lf 16577880275) (lf 16577880275)) (lf 3539325)) (node (node (lf 1384489) (lf 12818571312) (lf 1384489) (lf 1384489)) (node (lf 1712335) (lf 103363220307976) (lf 1712335) (lf 1712335)) (node (lf 16846250203) (lf 945863679390810160) (lf 16846250203) (lf 16846250203)) (lf 927848737299611694)))) (node (node (node (node (lf 155655) (lf 107214866546746) (lf 155655) (lf 155655)) (node (lf 57728185999369) (lf 860290892048072712) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734814781461) (lf 936823496532164616) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007735) (lf 1098992666072973360) (lf 1007735) (lf 1007735))) (node (node (lf 2885787659) (lf 1135002771930857496) (lf 2885787659) (lf 2885787659)) (node (lf 12685041813) (lf 114355585286180) (lf 12685041813) (lf 12685041813)) (node (lf 1876069) (lf 8560090972305744085012) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 127555966140476) (lf 3309861) (lf 3309861))) (node (node (lf 117108525670547) (lf 819747495990444072) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107741) (lf 1044942878508122180) (lf 8389107741) (lf 8389107741)) (node (lf 8389533805) (lf 891816085010481188) (lf 8389533805) (lf 8389533805)) (lf 3424599)) (node (node (lf 10551960966120767406094) (lf 9298113876334496874550) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 6107553867) (lf 882780298319003656) (lf 6107553867) (lf 6107553867)) (node (lf 9298276040563618513108) (lf 8560235097389424853030) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 117658683621400))) (node (node (node (lf 1597587) (lf 138551552344136) (lf 1597587) (lf 1597587)) (node (lf 10994736874783047434250) (lf 666609717040283660) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248672278) (lf 1098955282677268492) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658067577) (lf 891810590002561074) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537246859) (lf 1080981565829988376) (lf 10537246859) (lf 10537246859)) (node (lf 65424633258023) (lf 936853737262678058) (lf 65424633258023) (lf 65424633258023)) (node (lf 7986815079) (lf 891794097328144404) (lf 7986815079) (lf 7986815079)) (node (lf 3162419) (lf 114362363281476) (lf 3162419) (lf 3162419))) (node (node (lf 12282159239) (lf 1116985074618269736) (lf 12282159239) (lf 12282159239)) (node (lf 1441222253529727008) (lf 111063493083210) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040714415) (lf 936859778536783908) (lf 16040714415) (lf 16040714415)) (lf 3211625)) (node (node (lf 1368227) (lf 963883575726948424) (lf 1368227) (lf 1368227)) (node (lf 7315529797) (lf 765686710691774472) (lf 7315529797) (lf 7315529797)) (node (lf 9150697582724241866934) (lf 8560172049193664806954) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 981891931620196380))) (node (node (node (lf 13221601413) (lf 1080981571400237142) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349391) (lf 1044940126306500620) (lf 26941189349391) (lf 26941189349391)) (node (lf 12765696389844702937114) (lf 7674755338759085572108) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260675) (lf 7453376419664914595896) (lf 3260675) (lf 3260675))) (node (node (lf 14026924173) (lf 819740898920677404) (lf 14026924173) (lf 14026924173)) (node (lf 3825655849) (lf 882810542271004722) (lf 3825655849) (lf 3825655849)) (node (lf 1908841) (lf 828753594659684388) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 8560226107782356140102) (lf 3408193) (lf 3408193))) (node (node (lf 10537361555) (lf 9298275998224501112872) (lf 10537361555) (lf 10537361555)) (node (lf 125358554259650) (lf 1564780) (lf 125358554259650) (lf 125358554259650)) (node (lf 1153054011731804368) (lf 882796790993518630) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3342709)) (node (node (lf 96218610196615) (lf 9150666037728258162766) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071971074416656582) (lf 801715507710803976) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9445854497302812360888) (lf 891813885987192880) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1080956280485314600))) (node (node (node (lf 13356032135) (lf 1116978477548142616) (lf 13356032135) (lf 13356032135)) (node (lf 1369155862660497448) (lf 12819005460) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 942187) (lf 747678905225494548) (lf 942187) (lf 942187)) (node (lf 3522841) (lf 127555697705016) (lf 3522841) (lf 3522841))) (node (node (lf 12013707411) (lf 8855364982673246896156) (lf 12013707411) (lf 12013707411)) (node (lf 11585104750433446281242) (lf 945860937456959544) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1080992019110461608) (lf 114354578391076) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375433) (lf 115462680232016) (lf 3375433) (lf 3375433))) (node (node (lf 10477894764999764770828) (lf 9150539919346505515054) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1035945575395639430) (lf 666607514862911496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16309182643) (lf 8560172046994641551398) (lf 16309182643) (lf 16309182643)) (lf 3441023)) (node (node (lf 57727112241189) (lf 1564767) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618231379) (lf 7674728314962298044424) (lf 50033618231379) (lf 50033618231379)) (node (lf 2072701) (lf 1098986069003108400) (lf 2072701) (lf 2072701)) (lf 963877534318641198)))) (node (node (node (node (lf 1138821) (lf 981891933633462330) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 891787499385962504) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295916741) (lf 9127690248) (lf 14295916741) (lf 14295916741)) (node (lf 2105595) (lf 1098993765584617520) (lf 2105595) (lf 2105595))) (node (node (lf 2885902347) (lf 1116992771199516696) (lf 2885902347) (lf 2885902347)) (node (lf 16443220153) (lf 127556167467044) (lf 16443220153) (lf 16443220153)) (node (lf 7047258149) (lf 7748461254658811691028) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 7674737355146901635140) (lf 3227943) (lf 3227943))) (node (node (lf 14295474325) (lf 8855256902879259574312) (lf 14295474325) (lf 14295474325)) (node (lf 16980091067) (lf 936857580520210502) (lf 16980091067) (lf 16980091067)) (node (lf 7584210991) (lf 103361341259812) (lf 7584210991) (lf 7584210991)) (lf 3473755)) (node (node (lf 1237135) (lf 9298239977124063477814) (lf 1237135) (lf 1237135)) (node (lf 6107521035) (lf 9127100424) (lf 6107521035) (lf 6107521035)) (node (lf 7986896983) (lf 11140956198) (lf 7986896983) (lf 7986896983)) (lf 136352529055768))) (node (node (node (lf 1409359877) (lf 1080977171206242382) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 860285394758287372) (lf 15772016811) (lf 15772016811)) (node (lf 14430134423) (lf 9002812825677532119052) (lf 14430134423) (lf 14430134423)) (node (lf 1056889) (lf 127555295051826) (lf 1056889) (lf 1056889))) (node (node (lf 10537246853) (lf 6862945485923151052828) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957911) (lf 105015306240048) (lf 101717107957911) (lf 101717107957911)) (node (lf 7986798631) (lf 9002920916466635718676) (lf 7986798631) (lf 7986798631)) (node (lf 3326259) (lf 115461874925636) (lf 3326259) (lf 3326259))) (node (node (lf 13745439023113) (lf 9150512894450206359592) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 13959422032) (lf 565315) (lf 565315)) (node (lf 62129856913457) (lf 1044949469739221028) (lf 62129856913457) (lf 62129856913457)) (lf 3260781)) (node (node (lf 1315106069458231330) (lf 1135020364117164104) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1695823) (lf 882780298319101960) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259515496) (lf 7674755355251759988778) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1135014318951071772))) (node (node (node (lf 4764803079) (lf 1117012567442522202) (lf 4764803079) (lf 4764803079)) (node (lf 11142328842871013457958) (lf 105013292859412) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 120410617757850) (lf 936825695555420172) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211529) (lf 8560181064089500958776) (lf 3211529) (lf 3211529))) (node (node (lf 114358739894408) (lf 9150404801462079504412) (lf 114358739894408) (lf 114358739894408)) (node (lf 3825541145) (lf 936846585403932722) (lf 3825541145) (lf 3825541145)) (node (lf 66528037642281) (lf 936839987327189028) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522881) (lf 13288439878) (lf 3522881) (lf 3522881))) (node (node (lf 12550627475) (lf 9297978763947629002798) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 127556167499880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852679219) (lf 1044926379994775590) (lf 7852679219) (lf 7852679219)) (lf 3449251)) (node (node (lf 127004935774343) (lf 9150666041026793046100) (lf 127004935774343) (lf 127004935774343)) (node (lf 1071970524325265550) (lf 7453313342881852227592) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8255266907) (lf 12348489776) (lf 8255266907) (lf 8255266907)) (lf 1134999476013858856))) (node (node (node (lf 40133852209159) (lf 92363808899096) (lf 40133852209159) (lf 40133852209159)) (node (lf 11289668611578869858322) (lf 81371108990996) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1990885) (lf 765693303735009300) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 7305793462074738245692) (lf 3440925) (lf 3440925))) (node (node (lf 12013756563) (lf 8855401011470265925660) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 105015709368376) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925227) (lf 134148203610148) (lf 1925227) (lf 1925227)) (node (lf 3408207) (lf 13959528528) (lf 3408207) (lf 3408207))) (node (node (lf 86322065875085) (lf 9298239972726016966702) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874311) (lf 7231790284410349322248) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727597867093) (lf 7748524314949199642662) (lf 68727597867093) (lf 68727597867093)) (lf 107214597963811)) (node (node (lf 31338833174537) (lf 630578720997998600) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222141603906) (lf 9002893888271801679880) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926889492541) (lf 1044943972181000240) (lf 70926889492541) (lf 70926889492541)) (lf 1080971124630487086)))) (node (node (node (node (lf 1138823) (lf 1135014320964337722) (lf 1138823) (lf 1138823)) (node (lf 127554691580040) (lf 12818907144) (lf 127554691580040) (lf 127554691580040)) (node (lf 14295802005) (lf 1098953083654602760) (lf 14295802005) (lf 14295802005)) (node (lf 2056439) (lf 127550597431344) (lf 2056439) (lf 2056439))) (node (node (lf 11476770955) (lf 1135009369000722456) (lf 11476770955) (lf 11476770955)) (node (lf 134153036562610) (lf 134153237332004) (lf 134153036562610) (lf 134153036562610)) (node (lf 7852564549) (lf 103364025614356) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 891820485607211076) (lf 3326251) (lf 3326251))) (node (node (lf 1677910035) (lf 7822257249148155150376) (lf 1677910035) (lf 1677910035)) (node (lf 2072765) (lf 1044943978019749958) (lf 2072765) (lf 2072765)) (node (lf 16175194347) (lf 13153894436) (lf 16175194347) (lf 16175194347)) (lf 3514795)) (node (node (lf 2214830105) (lf 1135009369000837178) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173196812426) (lf 6789149491433807593480) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130791) (lf 945849385739485226) (lf 16712130791) (lf 16712130791)) (lf 783715955829489692))) (node (node (node (lf 2483134469) (lf 963886881576763476) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 891817738975625228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108003719927611542) (lf 7453367388276404027404) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105597) (lf 7305793459875714990136) (lf 2105597) (lf 2105597))) (node (node (lf 1171595) (lf 8855193845887406506012) (lf 1171595) (lf 1171595)) (node (lf 100617327796375) (lf 108864469516336) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638257863) (lf 9002947938064399990804) (lf 15638257863) (lf 15638257863)) (node (lf 3522871) (lf 1044942872938086468) (lf 3522871) (lf 3522871))) (node (node (lf 10330428900450345598996) (lf 9150539916047970631720) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1614019) (lf 14094426194) (lf 1614019) (lf 1614019)) (node (lf 62129722499121) (lf 15570108452) (lf 62129722499121) (lf 62129722499121)) (lf 3457393)) (node (node (lf 1368103) (lf 1080981565829988424) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465414) (lf 945830694041813000) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130793) (lf 936842188229836842) (lf 16712130793) (lf 16712130793)) (lf 878304193193394216))) (node (node (node (lf 9597689991) (lf 1135039060579942512) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 860288693830090772) (lf 131403384938639) (lf 131403384938639)) (node (lf 778331) (lf 134149814779916) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 909828287046959160) (lf 3277077) (lf 3277077))) (node (node (lf 1204243) (lf 9150422815860589019164) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 1044940128856637490) (lf 16711622839) (lf 16711622839)) (node (lf 108807751488355205487820840) (lf 936842186350477348) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260741) (lf 1098987168515063878) (lf 3260741) (lf 3260741))) (node (node (lf 14698373275) (lf 1080959575597318190) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 5460866824533992112136) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577896691) (lf 8560090982201348735014) (lf 16577896691) (lf 16577896691)) (lf 3219847)) (node (node (lf 8486322024707362447522) (lf 9298239994716249522262) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62127843434569) (lf 8560117987306438590472) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980599003) (lf 103361341259824) (lf 16980599003) (lf 16980599003)) (lf 837765199141748782))) (node (node (node (lf 9740061028098481635332) (lf 1080956277062172696) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12282388627) (lf 105015306240036) (lf 12282388627) (lf 12282388627)) (node (lf 1990887) (lf 882786895388868628) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 8560172059089269456956) (lf 3408159) (lf 3408159))) (node (node (lf 1220629) (lf 6715398561528040243240) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 945860937725395004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181262891) (lf 11945787428) (lf 7181262891) (lf 7181262891)) (node (lf 3244369) (lf 127557442535506) (lf 3244369) (lf 3244369))) (node (node (lf 86321998758028) (lf 9150422830154240180278) (lf 86321998758028) (lf 86321998758028)) (node (lf 44535120437257) (lf 81372987424776) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980549875) (lf 111061815083046) (lf 16980549875) (lf 16980549875)) (lf 107213658325016)) (node (node (lf 26940786647049) (lf 74773166325768) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438020456222074355730) (lf 8560181037701221892104) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 14020102025499227553852) (lf 13556596784) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 107214598111286))))) (node (node (node (node (node (lf 155653) (lf 1080971125167358006) (lf 155653) (lf 155653)) (node (lf 31339370061833) (lf 801715506838388744) (lf 31339370061833) (lf 31339370061833)) (node (lf 8929206034056095482002) (lf 909801898767892488) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139105000128700) (lf 13959299120) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 11342520455) (lf 954858784151683096) (lf 11342520455) (lf 11342520455)) (node (lf 12685090995) (lf 108864469516324) (lf 12685090995) (lf 12685090995)) (node (lf 1925283) (lf 81371108605972) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 114361826410556) (lf 3195173) (lf 3195173))) (node (node (lf 10182981044251920580612) (lf 7895990182247599030312) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4094124061) (lf 945863686705791044) (lf 4094124061) (lf 4094124061)) (node (lf 15772246187) (lf 12348489764) (lf 15772246187) (lf 15772246187)) (node (lf 3342675) (lf 134155988795496) (lf 3342675) (lf 3342675))) (node (node (lf 221207) (lf 8855364996966898057270) (lf 221207) (lf 221207)) (node (lf 12101532530700077023240) (lf 765686706262540296) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16980549861) (lf 114360350015526) (lf 16980549861) (lf 16980549861)) (lf 13086818328))) (node (node (node (lf 1335435) (lf 131952334995528) (lf 1335435) (lf 1335435)) (node (lf 58827831894059) (lf 74774039224328) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426781003847) (lf 882782497342259212) (lf 65426781003847) (lf 65426781003847)) (node (lf 1958079) (lf 7305793456577180106802) (lf 1958079) (lf 1958079))) (node (node (lf 13624500363) (lf 1080980466318344216) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 882810541734133802) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443547845) (lf 7674737328758622568468) (lf 16443547845) (lf 16443547845)) (node (lf 3178801) (lf 909834884116725828) (lf 3178801) (lf 3178801))) (node (node (lf 5838921751) (lf 954855485617012776) (lf 5838921751) (lf 5838921751)) (node (lf 4094107697) (lf 13557555274) (lf 4094107697) (lf 4094107697)) (node (lf 16040943791) (lf 13288128548) (lf 16040943791) (lf 16040943791)) (lf 3309923)) (node (node (lf 319523) (lf 9150666026733141884986) (lf 319523) (lf 319523)) (node (lf 7315480645) (lf 7305676339897124077576) (lf 7315480645) (lf 7315480645)) (node (lf 16577781975) (lf 8560090984400371990570) (lf 16577781975) (lf 16577781975)) (lf 927848736091652124))) (node (node (node (lf 10000343173) (lf 1117009268907638868) (lf 10000343173) (lf 10000343173)) (node (lf 1540236) (lf 945832893937762316) (lf 1540236) (lf 1540236)) (node (lf 16644751572) (lf 9002893890470824935436) (lf 16644751572) (lf 16644751572)) (node (lf 3187075) (lf 8560172056890246201400) (lf 3187075) (lf 3187075))) (node (node (lf 11745222791) (lf 7822203199355556839452) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 127550328922160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577781927) (lf 1044916484659019796) (lf 16577781927) (lf 16577781927)) (node (lf 3277117) (lf 8560199086184591867974) (lf 3277117) (lf 3277117))) (node (node (lf 6107144219) (lf 9150566937645734903848) (lf 6107144219) (lf 6107144219)) (node (lf 5704851525) (lf 1098993770618060882) (lf 5704851525) (lf 5704851525)) (node (lf 140753663541480) (lf 7674611237864660615206) (lf 140753663541480) (lf 140753663541480)) (lf 3195253)) (node (node (lf 88859811120685952419553314) (lf 1135043453861691464) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912858300559) (lf 7231925392399170682888) (lf 114912858300559) (lf 114912858300559)) (node (lf 17249018089) (lf 1044932977064558640) (lf 17249018089) (lf 17249018089)) (lf 963877533915988008))) (node (node (node (lf 13355835527) (lf 85766739034136) (lf 13355835527) (lf 13355835527)) (node (lf 3288719401) (lf 936853735786283028) (lf 3288719401) (lf 3288719401)) (node (lf 843877) (lf 9932406804) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 115461069619256) (lf 3424537) (lf 3424537))) (node (node (lf 5570453523) (lf 1080949679992668188) (lf 5570453523) (lf 5570453523)) (node (lf 33539064422427) (lf 891817741928415288) (lf 33539064422427) (lf 33539064422427)) (node (lf 136905372803241) (lf 107756703318052) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260743) (lf 13556875338) (lf 3260743) (lf 3260743))) (node (node (lf 33537319477269) (lf 9150512897748741242926) (lf 33537319477269) (lf 33537319477269)) (node (lf 1035945575865442498) (lf 8559919828922833928200) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577880243) (lf 7453367402570055188518) (lf 16577880243) (lf 16577880243)) (lf 3359103)) (node (node (lf 26940786663461) (lf 105015306608690) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174948559) (lf 8560136001704948105224) (lf 16174948559) (lf 16174948559)) (node (lf 16846250171) (lf 13153894448) (lf 16846250171) (lf 16846250171)) (lf 954858789453594670)))) (node (node (node (node (lf 155659) (lf 927848738104918074) (lf 155659) (lf 155659)) (node (lf 89464347826477860678582280) (lf 882810539452432392) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 64327135158293) (lf 115457848393736) (lf 64327135158293) (lf 64327135158293)) (node (lf 1007727) (lf 14093533232) (lf 1007727) (lf 1007727))) (node (node (lf 5033271307) (lf 100060390408216) (lf 5033271307) (lf 5033271307)) (node (lf 16443220147) (lf 115461539381284) (lf 16443220147) (lf 16443220147)) (node (lf 7315726437) (lf 7231952420594004721684) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 12617351228) (lf 3326245) (lf 3326245))) (node (node (lf 14295408787) (lf 7600878305864728363048) (lf 14295408787) (lf 14295408787)) (node (lf 1423205656064114716) (lf 107764958199876) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 13429788193594314408036) (lf 909830483788398628) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490135)) (node (node (lf 1269911) (lf 8855401025763917086774) (lf 1269911) (lf 1269911)) (node (lf 7181295691) (lf 891787497707962376) (lf 7181295691) (lf 7181295691)) (node (lf 2023543) (lf 945847188461338662) (lf 2023543) (lf 2023543)) (lf 117660831105048))) (node (node (node (lf 7158066364012550996100) (lf 954876383787122766) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 105012755988492) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248573974) (lf 91268860657676) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8658067569) (lf 8560226096787239862322) (lf 8658067569) (lf 8658067569))) (node (node (lf 1155211) (lf 1117024657037197336) (lf 1155211) (lf 1155211)) (node (lf 11437512781245968695318) (lf 945860936517435434) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7047274567) (lf 9002902902068126203924) (lf 7047274567) (lf 7047274567)) (node (lf 3195187) (lf 8560226106682844512324) (lf 3195187) (lf 3195187))) (node (node (lf 14429642887) (lf 1134999473396187176) (lf 14429642887) (lf 14429642887)) (node (lf 1441222253529661472) (lf 1098989372571549770) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 8855513644349823500462) (lf 13556596772) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309929)) (node (node (lf 1400995) (lf 981897974504865864) (lf 1400995) (lf 1400995)) (node (lf 5436383245) (lf 801715503818473480) (lf 5436383245) (lf 5436383245)) (node (lf 2039929) (lf 9002893906963499352106) (lf 2039929) (lf 2039929)) (lf 1080953531236483100))) (node (node (node (lf 13221666949) (lf 1117010368419266646) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060971) (lf 1044912086343999500) (lf 61026184060971) (lf 61026184060971)) (node (lf 120410684874907) (lf 111060070252556) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 7674737348549831868472) (lf 3285391) (lf 3285391))) (node (node (lf 14026924169) (lf 7822239228152575868956) (lf 14026924169) (lf 14026924169)) (node (lf 3825655833) (lf 891817741525762098) (lf 3825655833) (lf 3825655833)) (node (lf 62129454243913) (lf 846767993437601828) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440961) (lf 936857581392625734) (lf 3440961) (lf 3440961))) (node (node (lf 10537361547) (lf 819750794525327406) (lf 10537361547) (lf 10537361547)) (node (lf 116561454579844) (lf 884831) (lf 116561454579844) (lf 116561454579844)) (node (lf 140753663492304) (lf 891803990382477350) (lf 140753663492304) (lf 140753663492304)) (lf 3252619)) (node (node (lf 127005338443943) (lf 9298239990318203011150) (lf 127005338443943) (lf 127005338443943)) (node (lf 936862535504150670) (lf 9002812823478508863496) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056315) (lf 909828284765110320) (lf 2056315) (lf 2056315)) (lf 1080971124227833896))) (node (node (node (lf 7305658333200028598407) (lf 1134992876326060056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 9932890132) (lf 1466419) (lf 1466419)) (node (lf 106994141370981130044981282) (lf 7231871355800711905300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277083) (lf 12348915768) (lf 3277083) (lf 3277083))) (node (node (lf 14161191059) (lf 8855392004271011168284) (lf 14161191059) (lf 14161191059)) (node (lf 11585104750433446215706) (lf 12819300408) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1117020816129425576) (lf 393252) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3424585) (lf 8560235120479169036368) (lf 3424585) (lf 3424585))) (node (node (lf 10478020867438799962132) (lf 9298113871936450363438) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 44535120453701) (lf 6567707497755597504520) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224480056519836713138) (lf 882796793678037030) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559)) (node (node (lf 31339370061863) (lf 127556167467103) (lf 31339370061863) (lf 31339370061863)) (node (lf 63227757764691) (lf 107761266884616) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727732084845) (lf 909835981346619440) (lf 68727732084845) (lf 68727732084845)) (lf 981880387217866798)))) (node (node (node (node (lf 1204357) (lf 1080966176089964602) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 909832137216704520) (lf 128105521160329) (lf 128105521160329)) (node (lf 16443416787) (lf 134149546344456) (lf 16443416787) (lf 16443416787)) (node (lf 2105591) (lf 15570108464) (lf 2105591) (lf 2105591))) (node (node (lf 5033517067) (lf 1135007169977434136) (lf 5033517067) (lf 5033517067)) (node (lf 16443187349) (lf 127550328922148) (lf 16443187349) (lf 16443187349)) (node (lf 7852630117) (lf 101165002326036) (lf 7852630117) (lf 7852630117)) (node (lf 3424553) (lf 7748524331441874059332) (lf 3424553) (lf 3424553))) (node (node (lf 14295408773) (lf 9150404808059149271080) (lf 14295408773) (lf 14295408773)) (node (lf 12685107357) (lf 945864786217418822) (lf 12685107357) (lf 12685107357)) (node (lf 7449960527) (lf 891820483057057828) (lf 7449960527) (lf 7449960527)) (lf 3490139)) (node (node (lf 1564823) (lf 9298276005921082507318) (lf 1564823) (lf 1564823)) (node (lf 1053962173398212802) (lf 1044909887320260616) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986798679) (lf 9003056034351061729318) (lf 7986798679) (lf 7986798679)) (lf 138551552344088))) (node (node (node (lf 2483101701) (lf 1080977173353726030) (lf 2483101701) (lf 2483101701)) (node (lf 12550758539) (lf 860288693293219852) (lf 12550758539) (lf 12550758539)) (node (lf 16577650887) (lf 101164465455116) (lf 16577650887) (lf 16577650887)) (node (lf 1056881) (lf 134152364916786) (lf 1056881) (lf 1056881))) (node (node (lf 1171471) (lf 756690504137375772) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 105015708942384) (lf 135802102669491) (lf 135802102669491)) (node (lf 6912794663) (lf 114359142055956) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 127556503011396) (lf 3359031) (lf 3359031))) (node (node (lf 31337759301641) (lf 9298086847040151207976) (lf 31337759301641) (lf 31337759301641)) (node (lf 581699) (lf 1044949475577888848) (lf 581699) (lf 581699)) (node (lf 62129722695761) (lf 114356457701412) (lf 62129722695761) (lf 62129722695761)) (lf 3285391)) (node (node (lf 10773348921001831055364) (lf 1080980466318344264) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535523139655) (lf 891787497708060680) (lf 44535523139655) (lf 44535523139655)) (node (lf 113643749955258445950943288) (lf 7748569353144496685098) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 783718705078321192))) (node (node (node (lf 2617434119) (lf 1135026965952036954) (lf 2617434119) (lf 2617434119)) (node (lf 11142328842871013425166) (lf 860280997248581652) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 137453652033690) (lf 115458116829196) (lf 137453652033690) (lf 137453652033690)) (node (lf 3293449) (lf 891813888537444408) (lf 3293449) (lf 3293449))) (node (node (lf 13959807116) (lf 837755297430192156) (lf 13959807116) (lf 13959807116)) (node (lf 8120639529) (lf 945860937054306354) (lf 8120639529) (lf 8120639529)) (node (lf 62129453998121) (lf 11140382756) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 134153707094086) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 7822257252446690033710) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 127550597431391) (lf 1630279) (lf 1630279)) (node (lf 7986896947) (lf 91266713255974) (lf 7986896947) (lf 7986896947)) (lf 3506553)) (node (node (lf 100617059360903) (lf 9298239993616737894484) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712209) (lf 7674674271766769500168) (lf 1712209) (lf 1712209)) (node (lf 8255135803) (lf 1044936275599491120) (lf 8255135803) (lf 8255135803)) (lf 1135014319756378152))) (node (node (node (lf 22541666164741) (lf 927833887449874456) (lf 22541666164741) (lf 22541666164741)) (node (lf 11289920813158002606098) (lf 1098983322371915796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1876163) (lf 7231889370199221420052) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 7453367414664683094076) (lf 3490077) (lf 3490077))) (node (node (lf 14161240211) (lf 9150666010240467468316) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 1098983324787834936) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315742795) (lf 891810587452260388) (lf 7315742795) (lf 7315742795)) (node (lf 3440975) (lf 134154378182736) (lf 3440975) (lf 3440975))) (node (node (lf 103914386186381) (lf 9298276001523035996206) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120453641) (lf 7305577260705321746440) (lf 44535120453641) (lf 44535120453641)) (node (lf 13724918087124272316500) (lf 108862791794726) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 13086818339)) (node (node (lf 57728185999399) (lf 860268901815189512) (lf 57728185999399) (lf 57728185999399)) (node (lf 102157552558725185994768402) (lf 7453376393276635529224) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329366077) (lf 108858899480624) (lf 68727329366077) (lf 68727329366077)) (lf 1116988376039227438)))) (node (node (node (node (lf 1204359) (lf 113262784528456) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468488) (lf 9127583752) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16443416725) (lf 666609713080860684) (lf 16443416725) (lf 16443416725)) (node (lf 2056431) (lf 1099005860212703280) (lf 2056431) (lf 2056431))) (node (node (lf 13624254603) (lf 113254932742168) (lf 13624254603) (lf 13624254603)) (node (lf 134152768077972) (lf 936839988334166054) (lf 134152768077972) (lf 134152768077972)) (node (lf 7852564517) (lf 7305793440084505690132) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 9002902928456405270596) (lf 3359023) (lf 3359023))) (node (node (lf 1677910023) (lf 8855274917277769089064) (lf 1677910023) (lf 1677910023)) (node (lf 16980091037) (lf 108864469827654) (lf 16980091037) (lf 16980091037)) (node (lf 16175194343) (lf 1044942872669356068) (lf 16175194343) (lf 16175194343)) (lf 3162467)) (node (node (lf 270365) (lf 8855364999165921312826) (lf 270365) (lf 270365)) (node (lf 8634058124478159274122) (lf 7674593206973476683784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130775) (lf 1044928579018031146) (lf 16712130775) (lf 16712130775)) (lf 878297595318222876))) (node (node (node (lf 2483200005) (lf 981901280086278228) (lf 2483200005) (lf 2483200005)) (node (lf 12684976269) (lf 891789698409218060) (lf 12684976269) (lf 12684976269)) (node (lf 1761493) (lf 7674728317161321299980) (lf 1761493) (lf 1761493)) (node (lf 17249018097) (lf 7453367412465659838520) (lf 17249018097) (lf 17249018097))) (node (node (lf 1171591) (lf 9150341751067296202780) (lf 1171591) (lf 1171591)) (node (lf 135801968418983) (lf 111063492804656) (lf 135801968418983) (lf 135801968418983)) (node (lf 15638257831) (lf 115458653700116) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 9003056050843736145988) (lf 3359035) (lf 3359035))) (node (node (lf 10330428900450345598984) (lf 9298113868637915480104) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1630403) (lf 14093639762) (lf 1630403) (lf 1630403)) (node (lf 62129454063665) (lf 884772) (lf 62129454063665) (lf 62129454063665)) (lf 3482023)) (node (node (lf 30239724216359) (lf 1080983764853276744) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 9127198728) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130745) (lf 11409391658) (lf 16712130745) (lf 16712130745)) (lf 92369916067880))) (node (node (node (lf 10134560903) (lf 1135043458626453624) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 860290892853379092) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 778327) (lf 81367081975828) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 7748569360841078079544) (lf 3293461) (lf 3293461))) (node (node (lf 1812111379) (lf 927827290380369948) (lf 1812111379) (lf 1812111379)) (node (lf 16711622825) (lf 105015306715186) (lf 16711622825) (lf 16711622825)) (node (lf 108807456308923179341512744) (lf 11408850980) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293509) (lf 114362765934666) (lf 3293509) (lf 3293509))) (node (node (lf 8043618171440365453450) (lf 1116988373153153070) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 630578717038575624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846332147) (lf 7231952430489609371686) (lf 16846332147) (lf 16846332147)) (lf 3391869)) (node (node (lf 8486285992611741450374) (lf 9298276037806919712880) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7583965257) (lf 828737105475076104) (lf 7583965257) (lf 7583965257)) (node (lf 16980598971) (lf 891820483057057840) (lf 16980598971) (lf 16980598971)) (lf 878304193596047406))) (node (node (node (lf 9740205152082650513412) (lf 1116985074618007576) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308953267) (lf 97862910623780) (lf 16308953267) (lf 16308953267)) (node (lf 1892547) (lf 891794094777827348) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 7674737350748855124028) (lf 3440927) (lf 3440927))) (node (node (lf 15944596496403) (lf 6862972514117985091624) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227824150620029082) (lf 12819333180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040943819) (lf 882806686598234148) (lf 16040943819) (lf 16040943819)) (node (lf 3162451) (lf 14093746258) (lf 3162451) (lf 3162451))) (node (node (lf 103364630364308) (lf 954863182198407222) (lf 103364630364308) (lf 103364630364308)) (node (lf 57729259970569) (lf 8559955857719852957704) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662549) (lf 8560199068592405823526) (lf 16443662549) (lf 16443662549)) (lf 95668450738200)) (node (node (lf 57727649128485) (lf 747672311309844488) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410953392339) (lf 891787500258377736) (lf 120410953392339) (lf 120410953392339)) (node (lf 140754468946164) (lf 1044946171204288560) (lf 140754468946164) (lf 140754468946164)) (lf 927848737836482614))))) (node (node (node (node (node (lf 286725) (lf 1116999922186387510) (lf 286725) (lf 286725)) (node (lf 57728186064937) (lf 860288693024784392) (lf 57728186064937) (lf 57728186064937)) (node (lf 1744981) (lf 114358336749576) (lf 1744981) (lf 1744981)) (node (lf 140754468896956) (lf 1044949469739221040) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 11342520453) (lf 1080959575597105176) (lf 11342520453) (lf 11342520453)) (node (lf 12416606357) (lf 111063492804644) (lf 12416606357) (lf 12416606357)) (node (lf 1990851) (lf 1098959680723877908) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 8560226102284798001212) (lf 3227941) (lf 3227941))) (node (node (lf 10182981046450943836164) (lf 9150368779262130241576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8389107771) (lf 13154902084) (lf 8389107771) (lf 8389107771)) (node (lf 7584194667) (lf 1044936275599491108) (lf 7584194667) (lf 7584194667)) (node (lf 3424597) (lf 16375513196) (lf 3424597) (lf 3424597))) (node (node (lf 221199) (lf 8855392018564662329398) (lf 221199) (lf 221199)) (node (lf 12101532530700077006856) (lf 74770012209160) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16980549845) (lf 8560226090190170095654) (lf 16980549845) (lf 16980549845)) (lf 113262784528408))) (node (node (node (lf 1597579) (lf 131954482479176) (lf 1597579) (lf 1597579)) (node (lf 10994520702000933650442) (lf 1098983321566609416) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 47834326425623) (lf 936825693676011532) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058960071049406) (lf 7674728338052042227762) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1155085) (lf 1117009263874179096) (lf 1155085) (lf 1155085)) (node (lf 65424767508531) (lf 891817740988891178) (lf 65424767508531) (lf 65424767508531)) (node (lf 134155989721284) (lf 108861583835156) (lf 134155989721284) (lf 134155989721284)) (node (lf 3211569) (lf 9002920942854914785348) (lf 3211569) (lf 3211569))) (node (node (lf 12282159251) (lf 981877083783888936) (lf 12282159251) (lf 12282159251)) (node (lf 4094042145) (lf 13556768842) (lf 4094042145) (lf 4094042145)) (node (lf 16040911055) (lf 1044943972181000228) (lf 16040911055) (lf 16040911055)) (lf 3342691)) (node (node (lf 352291) (lf 9298239979323086733370) (lf 352291) (lf 352291)) (node (lf 5033730061) (lf 7674611221371986198536) (lf 5033730061) (lf 5033730061)) (node (lf 16577781943) (lf 7674728333653995716650) (lf 16577781943) (lf 16577781943)) (lf 954870333855924252))) (node (node (node (lf 13221568645) (lf 1135023667417153620) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 12818939916) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 8560181039900245147660) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 882806689282687032) (lf 3195139) (lf 3195139))) (node (node (lf 13892968591) (lf 8855220867485170778140) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 7248535600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15503777959) (lf 1098959680724369428) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 909835983628353606) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 9150666016837537234984) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115941660810297348) (lf 15570821224) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507124957392) (lf 801731996492890150) (lf 132507124957392) (lf 132507124957392)) (lf 3277173)) (node (node (lf 88859811084653856798556166) (lf 8855392031758801862734) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405666967751) (lf 7748434226463977652232) (lf 131405666967751) (lf 131405666967751)) (node (lf 17249018041) (lf 97863783039024) (lf 17249018041) (lf 17249018041)) (lf 981877088682983464))) (node (node (node (lf 11208417415) (lf 954848888546885656) (lf 11208417415) (lf 11208417415)) (node (lf 7583703087) (lf 936830092729516052) (lf 7583703087) (lf 7583703087)) (node (lf 942181) (lf 81371108507668) (lf 942181) (lf 942181)) (node (lf 3473689) (lf 8560235107285029503032) (lf 3473689) (lf 3473689))) (node (node (lf 10134659219) (lf 1116978477548503068) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 936853738202202168) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117024664621465828) (lf 108856349163556) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293511) (lf 134153975529546) (lf 3293511) (lf 3293511))) (node (node (lf 33537050976269) (lf 7896161322331974303790) (lf 33537050976269) (lf 33537050976269)) (node (lf 963883583311200390) (lf 9002641686692668473352) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846315731) (lf 7674728331454972461094) (lf 16846315731) (lf 16846315731)) (lf 3383707)) (node (node (lf 31338833174565) (lf 105015709261880) (lf 31338833174565) (lf 31338833174565)) (node (lf 1974481) (lf 7305793433487435923464) (lf 1974481) (lf 1974481)) (node (lf 16846119099) (lf 1044942872669356080) (lf 16846119099) (lf 16846119099)) (lf 954870335063883822)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870335869190202) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 882780300131205128) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135043605) (lf 9002956938666584981512) (lf 64327135043605) (lf 64327135043605)) (node (lf 974959) (lf 1044950569250865200) (lf 974959) (lf 974959))) (node (node (lf 2885804043) (lf 954863182198259736) (lf 2885804043) (lf 2885804043)) (node (lf 16443138197) (lf 1564708) (lf 16443138197) (lf 16443138197)) (node (lf 7852597349) (lf 7305739396888977145876) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 1044938474891575356) (lf 3162407) (lf 3162407))) (node (node (lf 10537312389) (lf 7822239234749645635624) (lf 10537312389) (lf 10537312389)) (node (lf 1548475) (lf 1098986074036666436) (lf 1548475) (lf 1548475)) (node (lf 1957999) (lf 936852081955274788) (lf 1957999) (lf 1957999)) (lf 3391835)) (node (node (lf 1269903) (lf 9298122883533751631926) (lf 1269903) (lf 1269903)) (node (lf 5302214667) (lf 909801896485879816) (lf 5302214667) (lf 5302214667)) (node (lf 8121147479) (lf 9002956955159259398182) (lf 8121147479) (lf 8121147479)) (lf 119859854393368))) (node (node (node (lf 1089541) (lf 963883583041880142) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 76972189581324) (lf 12550791339) (lf 12550791339)) (node (lf 14430134471) (lf 828739301008605196) (lf 14430134471) (lf 14430134471)) (node (lf 1056893) (lf 936846586276347954) (lf 1056893) (lf 1056893))) (node (node (lf 1155205) (lf 1135039055815114776) (lf 1155205) (lf 1155205)) (node (lf 11437512781245968597014) (lf 12819185706) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7047274535) (lf 111060607123476) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 936856481880997956) (lf 3277107) (lf 3277107))) (node (node (lf 14429905047) (lf 7822347321140702724136) (lf 14429905047) (lf 14429905047)) (node (lf 1441222253261226016) (lf 945870283775557712) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1974385) (lf 1044946171204288548) (lf 1974385) (lf 1974385)) (lf 3342697)) (node (node (lf 1466531) (lf 1080977167783411784) (lf 1466531) (lf 1466531)) (node (lf 7315529741) (lf 828737101985349640) (lf 7315529741) (lf 7315529741)) (node (lf 66528440393833) (lf 7674737340853250474026) (lf 66528440393833) (lf 66528440393833)) (lf 1080971123422527516))) (node (node (node (lf 1105927) (lf 1135024766928781398) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 105012756578316) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003407855771) (lf 909804097791148044) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293443) (lf 7748524324844804292664) (lf 3293443) (lf 3293443))) (node (node (lf 14026907785) (lf 7896026204447548293148) (lf 14026907785) (lf 14026907785)) (node (lf 8120639543) (lf 909832140035276850) (lf 8120639543) (lf 8120639543)) (node (lf 62129454227529) (lf 882796790993436708) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473729) (lf 115462009143366) (lf 3473729) (lf 3473729))) (node (node (lf 12550643867) (lf 7822239238048180518958) (lf 12550643867) (lf 12550643867)) (node (lf 125357547602052) (lf 16376127604) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990771) (lf 936839987327270950) (lf 1990771) (lf 1990771)) (lf 3375481)) (node (node (lf 100616656707719) (lf 8855401042256591503444) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071971074416656526) (lf 7231952413996934955016) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8389615707) (lf 936849882931986480) (lf 8389615707) (lf 8389615707)) (lf 1116985077504344104))) (node (node (node (lf 1122313) (lf 783718697226534936) (lf 1122313) (lf 1122313)) (node (lf 32439284424723) (lf 1044940126843371540) (lf 32439284424723) (lf 32439284424723)) (node (lf 1892581) (lf 7674593213570546450452) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 134152767569976) (lf 3375389) (lf 3375389))) (node (node (lf 12013723795) (lf 9150539909450900865052) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648939) (lf 1044940129259290680) (lf 103916399648939) (lf 103916399648939)) (node (lf 1117024664621465768) (lf 127550328537124) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3539273) (lf 945870278205522000) (lf 3539273) (lf 3539273))) (node (node (lf 10478020867438799962124) (lf 9150548926545760272430) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 57729259987013) (lf 6789068426640514777096) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007157) (lf 9002893904764476096550) (lf 2007157) (lf 2007157)) (lf 3539327)) (node (node (lf 26940786663433) (lf 134153237332063) (lf 26940786663433) (lf 26940786663433)) (node (lf 63228026216531) (lf 8560172030501967134728) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727732019261) (lf 936857579513495600) (lf 68727732019261) (lf 68727732019261)) (lf 981891932828155950)))) (node (node (node (node (lf 1335429) (lf 1080971125435793466) (lf 1335429) (lf 1335429)) (node (lf 101166412513416) (lf 945860934235734024) (lf 101166412513416) (lf 101166412513416)) (node (lf 14295916693) (lf 1044909887589253128) (lf 14295916693) (lf 14295916693)) (node (lf 2105583) (lf 884784) (lf 2105583) (lf 2105583))) (node (node (lf 9597722763) (lf 954865381221548056) (lf 9597722763) (lf 9597722763)) (node (lf 16443220117) (lf 12818677796) (lf 16443220117) (lf 16443220117)) (node (lf 7315693637) (lf 8560117993903508357140) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 108864805060676) (lf 3162411) (lf 3162411))) (node (node (lf 954848892909928580) (lf 9297978760649094119464) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091067) (lf 13289119814) (lf 16980091067) (lf 16980091067)) (node (lf 7449960495) (lf 936856480001851428) (lf 7449960495) (lf 7449960495)) (lf 3539291)) (node (node (lf 1564815) (lf 954865381221662778) (lf 1564815) (lf 1564815)) (node (lf 981897982089117834) (lf 74774038741000) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798647) (lf 801734195516145706) (lf 7986798647) (lf 7986798647)) (lf 756694358065217564))) (node (node (node (lf 4630585349) (lf 1117005970372755534) (lf 4630585349) (lf 4630585349)) (node (lf 15772115115) (lf 860290892316508172) (lf 15772115115) (lf 15772115115)) (node (lf 14430036119) (lf 9002839847275296391180) (lf 14430036119) (lf 14430036119)) (node (lf 17249050873) (lf 1044932977333436466) (lf 17249050873) (lf 17249050873))) (node (node (lf 3154239499) (lf 7600815248872875294748) (lf 3154239499) (lf 3154239499)) (node (lf 101717107859607) (lf 105015977410608) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040927463) (lf 8560226080294565445652) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 13154222148) (lf 3424567) (lf 3424567))) (node (node (lf 31337759285257) (lf 8043735271623384268840) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 1044949469739343952) (lf 614467) (lf 614467)) (node (lf 62129722695729) (lf 14093533220) (lf 62129722695729) (lf 62129722695729)) (lf 3375473)) (node (node (lf 10773348921001831055364) (lf 1117009263874179144) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 61028197556295) (lf 909801896485978120) (lf 61028197556295) (lf 61028197556295)) (node (lf 13872528070710259515448) (lf 114360618450986) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 878297596123529256))) (node (node (node (lf 4765048839) (lf 1117024662070427760) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 105013292957716) (lf 96218744414351) (lf 96218744414351)) (node (lf 137453651968154) (lf 127552744914956) (lf 137453651968154) (lf 137453651968154)) (node (lf 3326217) (lf 7674755362948341383224) (lf 3326217) (lf 3326217))) (node (node (lf 13959807112) (lf 7822257242551085383708) (lf 13959807112) (lf 13959807112)) (node (lf 8120639513) (lf 12819251250) (lf 8120639513) (lf 8120639513)) (node (lf 66527500509225) (lf 1044926379994693668) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178821) (lf 1044943972449714246) (lf 3178821) (lf 3178821))) (node (node (lf 12550627467) (lf 954858784151896110) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 1099005865245966440) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255332403) (lf 7231925408891845099558) (lf 8255332403) (lf 8255332403)) (lf 3539321)) (node (node (lf 127005875364007) (lf 9298276022413756923988) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465225) (lf 7748461248061741924360) (lf 5436465225) (lf 5436465225)) (node (lf 16980599027) (lf 101162317971504) (lf 16980599027) (lf 16980599027)) (lf 819750800632234030))) (node (node (node (lf 40133852209157) (lf 954855485616750616) (lf 40133852209157) (lf 40133852209157)) (node (lf 11289920815357025861650) (lf 105014769303588) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1876131) (lf 7674611227969055965204) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 7674728343549600366652) (lf 3522845) (lf 3522845))) (node (node (lf 14161436819) (lf 9298239962830412316700) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 882810542942093372) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315742763) (lf 909824986230177828) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 1044949470007853136) (lf 3490127) (lf 3490127))) (node (node (lf 103914386137229) (lf 7822257256844736544822) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259986953) (lf 7453151213295266594824) (lf 57729259986953) (lf 57729259986953)) (node (lf 13724936101522781798484) (lf 8560181054193896308774) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 131954482479139)) (node (node (lf 57727112241161) (lf 666607518017028104) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 7674737322161552801800) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 114852675792889672658419772) (lf 1098987168514752560) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1135002774548742190)))) (node (node (node (node (lf 1335431) (lf 116561319460936) (lf 1335431) (lf 1335431)) (node (lf 127555698237576) (lf 1044940126038065160) (lf 127555698237576) (lf 127555698237576)) (node (lf 134704470204565) (lf 7674512144379207122956) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056383) (lf 134148204101680) (lf 2056383) (lf 2056383))) (node (node (lf 11476787339) (lf 131948912115736) (lf 11476787339) (lf 11476787339)) (node (lf 134153036513428) (lf 12819152934) (lf 134153036513428) (lf 134153036513428)) (node (lf 6778560549) (lf 7674728321559367811092) (lf 6778560549) (lf 6778560549)) (node (lf 3440943) (lf 7674755369545411149892) (lf 3440943) (lf 3440943))) (node (node (lf 3691192343) (lf 9150422822457658785832) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 108858899685446) (lf 1564859) (lf 1564859)) (node (lf 16175194319) (lf 107759387836452) (lf 16175194319) (lf 16175194319)) (lf 3195235)) (node (node (lf 270361) (lf 8855392020763685584954) (lf 270361) (lf 270361)) (node (lf 5436432453) (lf 8560036922513145774088) (lf 5436432453) (lf 5436432453)) (node (lf 16712130743) (lf 93465736511530) (lf 16712130743) (lf 16712130743)) (lf 878304192388087836))) (node (node (node (lf 4630683653) (lf 1080980469741125716) (lf 4630683653) (lf 4630683653)) (node (lf 12617859212) (lf 909832137485139980) (lf 12617859212) (lf 12617859212)) (node (lf 16711868629) (lf 107761535320076) (lf 16711868629) (lf 16711868629)) (node (lf 2105593) (lf 7674728341350577111096) (lf 2105593) (lf 2105593))) (node (node (lf 1433743) (lf 9297915703657241051164) (lf 1433743) (lf 1433743)) (node (lf 7010591510958326464662) (lf 114355585286192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16040911047) (lf 127553281785876) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 1098986069003436100) (lf 3391803) (lf 3391803))) (node (node (lf 1269787) (lf 8855401018067335692328) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 1044950575089516626) (lf 1663171) (lf 1663171)) (node (lf 111225898279995991999184976) (lf 16375513124) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3506545)) (node (node (lf 30239724199943) (lf 1117012562409111624) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644900102929432590) (lf 1044909887320358920) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712114409) (lf 1044928579286925354) (lf 16712114409) (lf 16712114409)) (lf 107213658587176))) (node (node (node (lf 11208302727) (lf 756690501989793816) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 882810540257738772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778319) (lf 882786895388770324) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 114361557975096) (lf 3326229) (lf 3326229))) (node (node (lf 3422724115) (lf 954848888547246108) (lf 3422724115) (lf 3422724115)) (node (lf 136351858475176) (lf 1098983324385181746) (lf 136351858475176) (lf 136351858475176)) (node (lf 108807751456828358694338600) (lf 97859890708516) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342661) (lf 936859780415881290) (lf 3342661) (lf 3342661))) (node (node (lf 1286173) (lf 1135002771931070510) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 7231754255613330292744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443662547) (lf 7305739406784581795878) (lf 16443662547) (lf 16443662547)) (lf 3416479)) (node (node (lf 8486322021408760414342) (lf 105012756471820) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1513271052884099144) (lf 7231970428395444469768) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16846315739) (lf 909834881834975280) (lf 16846315739) (lf 16846315739)) (lf 107214061240366))) (node (node (node (lf 79791760605869319544422404) (lf 1134999473395925016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12550824083) (lf 105015708942372) (lf 12550824083) (lf 12550824083)) (node (lf 1892515) (lf 945837291111579668) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 108864268189756) (lf 3490079) (lf 3490079))) (node (node (lf 15944596496389) (lf 783718698971414568) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227824150619963546) (lf 1044940129527726140) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040943787) (lf 891813885987192868) (lf 16040943787) (lf 16040943787)) (node (lf 3195219) (lf 134154512400466) (lf 3195219) (lf 3195219))) (node (node (lf 103364630364300) (lf 1080963973643829302) (lf 103364630364300) (lf 103364630364300)) (node (lf 57729796874249) (lf 666607518889443336) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980582645) (lf 909818391442309158) (lf 16980582645) (lf 16980582645)) (lf 107214061027352)) (node (node (lf 31338833158153) (lf 860280996443275272) (lf 31338833158153) (lf 31338833158153)) (node (lf 8043744303020015894674) (lf 9002902895471056437256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153060609606975676) (lf 111057922768944) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 954870335600754742))))))
set_option maxRecDepth 524288 in
private def p23861 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6940e241c7834a071a0e1c1a5038506ce0d181b2844f069c1134277835209da1fbc33907ed0d7619a835c86bf0cd41af4363866a0d8a1f9c33907e50fee19c83fa87eb0ce41fa444b88b6112a1dec45f077919b636a866c8da71b5436946bb8daa1aea335c6d50cd5062e38d818a80b31c6c02c46758e3619d237bc71b0ded1b1e38d87148cd31c6c334468d8d8e1a3232bc6c70cad1ace36386b2801f1c6400747038e321c0a39dc73d0e751a8639e86a08e0f1d4c383470b8ea61c2a376c7530dd91cd63af875c8e1f1d7c38746bf8ebe1afa38fc7670e3d193e3b3864e8e131d9c38446f18ece1bc235ec7670d791ad63b386b482931cd40a447278e6a1d1a362c7350d891bee3a686fa8d531d3435446a78eb61a9a33fc7590cfd190e3ac86428dfb1d6437e46118ede1842392c7690c211c8e3b686108e431dac308471f8eca1842236c72308d91c76390846c8d031c7c236467f8e3a11b233ec72708d919e6392846c831719fc0c5466d8d02062a328c67d0315193e33c818a829319b40a440598ca20162007c64f001d192e325800e8c8f191c00746438c86003a224c45b089110ae22e842a88531174214442d88ba10b21ddc45f07750efe22f83be87f30ce41fc42fb863e0bea1a8c33b06a10d4e19d83529f1b0c7c7c64f5b8ad63d6a7a9c33f1ea506e624c81b898970cfc6254faf80963c42356c04d0d59097e191825e869b0cec1a6434b86760d2a1cec33f07390e5e19f8396872b0cfc1ca42c186420b02162c32105890b1e19082c686030c7c18042f9863e0be20efc1ab03bd076e0d581da83c306ac0f04405868210121ffc34107fd07660d581d886d70cf41b542bf86420afa161c32105850a0e0d78282847706b411d4369867a0da21b2c33d06c90d9e19e836687330cfc1cc439b867e0e6a201c34108053cbe1908f2e9f5b012c1a7441f809a107a7b0c0df04ea3d840834fab81ae018c0ee46658ea619927d4c0bf04b919ee33d818a8d2b1d4c34a4fa78d721c3638d870c8d6f1d4c35b4fa580c606622a2c5210a893e8e2ba83470dba1d227d0c65d0e913e7e26284bd0b95096e313825b03313e7606280c300590d1e19983469f1311f401081dc92173e2443982cd12153e261698f889e3f0c8c05f8f1e9f370674182814302d93e662068eb29f2f05647cac0bb033119de36a86769dff051c2ea83eb08910bee2ee82fa86a3011c1a8451d897a13b228dc51d0a3612223a8c7530ea121c616a82d7059e21c2709c2d505ae1dea48accc31d72102c77f4893922a224a643cdeb190e102c70947d18fa20b4c3c942fd863e0bf27c9c4f7011611b411587270d371b1c34d491585a60b3448a489391260b2c43e4f91898a13043134f8f845e0bea13ac1a904e910061a080ed08013e362ee82fc9f170d042004f8985962232396c72d0cab1c6432a4f878f820b4c3c34e01867a12ec1b44df79bee38041da8e0a9d633a7475383b51d611b860d584bd03b51a76370869c85ff0c7c17f4f85863e177417f4f8381620352131c32304c53e0624884de9eff097c7bec5290a4a12227bdcc4d187e0e9462c4f7986fa12441a34f77874e3ada36ec7190db93dd6070803d081a3cac32d81048cbb1c6432e465f8d8e197a7b9cc0d182a10245f64f71981a103460a4f6f88f211ec2f44f6d88e211cc2f44f6b87c63da606083ce9ecf02fc06a4f658c5e0caa7b1c6970d053d8635586589ebf025411546ab8eb21aaa7aec0c101a53afe7ae849d09323afa7aecd1f092a34827adc0f70809194e32986d88ce31d9c34e45d98ebe19c22ebc5d90bae12227acc0bf01ad314e6758d4f03d22ee20eec1ab03b9312e04e8398987b312c7578c3d1d3d312e62583a7074a314a625cedf0762312a012c50107320e5401285df091113a625085c109d13d5e2ed86029eab05142254c3d87520e9461e4f17818e3c5a7a9c09d07353d4618e86049e9f314477983b11d553d360248f1900593d2e20780df020d06de24981b69e93028423f847d08f208ec0a9802c9e8f07a47a2c1b51e8701f47a0c6850ca71d6c3294f3f8a42152279ec1a30d0606da79dc7090ece198279cc6450dad3cde0fe81b49e6b11d423783688373068c01d81b89e67068c0dc47318e9a1cc2798c5f50aed193632687470aed3cbe2d4812f05853cb620680e1020d3cae24e81b89e530ce42a880e107f13c9e083865b8d121cd432d4f258242163c09e85b91e4719a438d87549e43147c2a44f1f8a42098a78ec11f0b220abc2dc86b50ece1d3a78dc5db08a9153619f8f1a8a8f151c30b854c9e37141405283989e3303a407381989e2f14ac1e7426186460982303c52b07a5181630286130c0d1b9e38c86e68dc31d9c39b46458c8a1b8220fc33b083d1a5e3ac86968007001c00184f704551c0632687008e5712b41af46498c921caa357c64d0d5d1b8e32486e28d5b0cec20d834c8d231a443ad86ac9e2b1d6c348441f894a107a1a7c33b09460d3a20fc41f06a10976191825c9e270cec1a8468f8eb21a3a788c33b069d3c3e094812d00593c36095812700593c2e042808700593a3e29e853b1ce1376e0d5802108fa07820dac1a30369307660e853b0a6a376260ecddb0a7a3a3a5aec06300ce06621a9c04b06a500c65ae8f0b006200d460e4f0b96ba2da401d8b5a96bb00cc01c803d16b9) (q (ReplayFast.packedGroup 6 0x25424584a3094a0c8c190846f03b6078c0f0805f063e11c400d823b08e6007414190af009e00441a6874721622c5a3a3ca9316ae2b6c209841b167e1d1c53750b1863e0c8c11d8aaf151e069c1bb84ad066a00d48588adf16b2104c27b8b45036a156482850b1834e12b419a90b1036e1a0c859c6450cfe1c6c27d84f707660e6459550b18aa615442098ad4a15f289c5118a11143e27e44ff8a0309ee0cd425681a30aa619fc34181b2a15b401426e50ab89ee19fa854c4790731429e23d8282812b2a7c1a580951e214296070855107ed2a1e22f80b90315196e06f865a812b426418f8321064600440098015005e0134023804b03b207840f1847908f612a425e8283012a2c5c5438a6f13ea294c554c49306ee014c7a24a8794360c7c1908283064608ec84d839b150e02345478aa906ee2d1a554c1a300a60cd418f832105062aa4322864306c2038406f8423080a2b52516c6830d16190c32e80a9020d025618f83230476292c51d89f1145a02541bb8053073206dc1d986830c8a1c6a851c7030d1542862ac867e95531a0c8354a8794c62c445548a15150e2b3c19a81a70116014c06f909f20d502565258a29147628cc51f89f1145a28c419a81a901be014c04a81b7213f003c345509d8c32118a84dc61f0322104c22a509986420c8c84bc4c700d6078284ac03d026e196a849c68d1e654246217836aa11f12b41ad508d885e422e030836aa11312941a547658abe162a3a3c553007a3ccc34186ab01be09d43448727081a1d1c2bb85750c561d922b5c31f064203de07b856b0505421e251907282e319bc0b84fa1820a3e842ba4fa79f4e415a32dc1050cb606da842c377095a014c1b05083807a041432d81b49f030dbc2568f80a10310bc200507f89760daa83ec55901ca0fda83dc4a508320d4283ccf3320ef15d483ac7270d1141ce0238f10a0e3154c2ba4f1d86420c8c02f81d887cb0f9478e506f8ba21c7a2b4c1ad0356097a2b2c5690ac941b62e885faa03f00b47ce901ea0d700f40d85069894a3eba833c64107ce118a832c26104c608cc0e68488a0c7163c090842ca0c3056c2f38454a0bf02ec05e802ca0bb02a40a0c14102dd416e0a182eb8ba20baa7c2c3171f0941662d382c6a0af166409282aea0ab04842c7842aa0a7066c3b150518d1a19f2827cdf306e2379a826c1ff19dd1d8e1848762a097412c8268d0703f63752826c20904063382825cbaf17b607f45c446bb86121aea824cf0d005a09ec161504784fe0bf27a6c09b035a3d322dac59105a216d2822c2d1023e1644157504389ae1d92820c4d1129540fe097843aa07b163c2db503b9ef640e63ae8ea107623b9281bc0f501e2066281ac91d12923fec45d50338026006c04446bf8a56031c1e844f18d7e1b2a277c4ef08de13c2818c0c503aa098a814c52b205140be2e785fa8d77142c3b1414b824e0afa085c14b021605ea308c6bb0c2140b67ce8262a0570d0419f8452a053031c131417d829e05f27bccf7902d13fbe7f786f4a04f19b437c502582aa0662811c67702dd1d8e0a185d10ec605ba810c6770bf1407e1188260a03b072412f825d0c42064c1624f55818e3d522f0c31f0bc1406e0c780d6a033011c1a650178bb205ba80ac10102d5404e196901182de403e33a86d09fd33fa41a346af8c76118a325c61d1fa5047608e811b04ea1abc3254ff982863fe20a6c14b029a00b27fcc3091ff1403608f813c8de71c3c379500b8c2a186c30150098c76177430145a18b42189a803c38b0a320ef22f0c5e105fa15962b28626a00b192434250039bca0e9c6fd50018bca0bfa7ffc143060a05ba7fec30b0c5e0cb21c2c6ed07093fee0a18ff98ba20bb27fbc64108c53fd6317832d1fe717ec7f8c7350d953fbe385842c9fdb012c1a64fd18c6a3f427f5c06f0376086a7f4c68d0dbd3f9e2ea838b08953f9604380af01b13dde1958f7702793f8e78682c49fc302e41df4fdf8bce11627eec0af015a00b27edc5991fb304942164fd7817a035a7eac51304ce3f427e9c22f04c13f467da87410a813ef6285862d028a173c1c585fb1f7a112a7e7c5d90cf51d8e2fd86778cee1d8a7e6c1470baa0bb27e5c23b04853f2605f8f829f8f017c0ee4fc58b52189a7e1c12102793f061fe84509f7f131c1b54fbd8d8e1d827ddc15b0bce115a7dcc10102d93ede33587169f6b06747d9c63506593ec605f82609f4712842764f938e76150a7c7c51106ae0efa7bfc3a902dd1d0636987409ef317643314f778cd21b427bac38b06ae3b027afc3570709148605f822f0a4209827aac52b04c13d2e28c82549e8f088405382429e7b128c1a546db8e021b6a224c5cf08913cde0fb8cee8cf31b7433c469b8d3619f202dc05b00ba0662795c18b0e453c7628f83d09dff126c7d14e138b9e1caa449cce5093633ca438c40918f51f462fc84950bf51dbe24d8f3c84b70c8c12d476d834e3e4a3b5c3231efd1da601a8f468ecf1274798476585a23c723afc45b1dfd1d761d48f768eb700dc7bc47599c261f423a9c3231f1d1d3643888928e8f068c7ba473d89f63d7a395c45b1ea91c6e19a872a8e3300f479541b7834606da012c33f00491c5601f8f4a8dab124c79b4273835209ca0d8c1a3036108a60d38228845b069c116422b834e08aa1adc33506b50d8619a8360838b) (ReplayFast.packedGroup 6 0x28c44ff90bb1506102c3ad8a1495072c8c1d28b40942b0c7c1908323013608ec2408283003a0054265803f03760d1c50a837901122a5c144821893ff0ccc2b58aad08161d6c1a389ff06f2033c5554a31808200fc0f581b70ad62cec34586dd066600fc25784cb063e0c84205875b068e0de45188283152e0a341448a82952f289c0678b389507007400a803f037608640448a0714160c945004a318a9e1584199803f034a1a0c33f84f716b1284601f81eb03661a2434287270c922c345088b0d007e12bc0f584db14622c3c146828915ee2b8c1928ab8946315ac58285b10aa22b8c142828715ee297c2068766943712b429a837309b91cb603e872d09b91b9629e84dc8dc328c485d8a3e8d0314dc26d4095895a137203fc55f1f1500fe54f83210646025401f86e104261b9454d8681150601fc020803713f101fe547849f06420c8c25e81e1009e1b840f18213213206d4345865514362aec5008ac906e201fc2df8a23859a0b5c4c04a1b893e0c8419186e103c606d434586551435285685d8a15074a288a50dca9706420c8c370821314352a5e5a79099152e0dc414b832515f12a5e1908323097a078402786e103c601f2541c68115361b9455c8b0f052e0c9457b4a0d890208ea340c6e506420c8c25e81e1009e1b840f182130d022a0c5068a97155312645864aa18b7e139a54bca831552297a530c03515411a0619083230dc2084c25e81e1009e078c84c8a8f093e010434089f5152e2982340c681026e286a340c041093e06d43458655162e286c1b88680955300d409b8aa1836a1a2c32a807a95372c1c1908323097a078402786e103c6084c84c849b151e286c58b8041152f0dc47a24653806e0d1c329807c8dcb0c8419186e104222bb2326c64d0dc92a360548642807f025401f8a85950a124c2488a82950b2c2c24f8a92807f025401f8a9e8e5f1cbc34681b294f703943214a77863e0c84529c0eb0505292e791813a8edf108c222468180a601fa1adca270b62281a01fc35b213200fc5808b0b15062c342568681141a0ddc1018035162206d2340d099160212b478e820f03c62ae457185370b6206cc2b8d00509b500fe1ad803f21862d2c5a38a8f0aa60c7c19083230ae2078c10181d903b63c74340801b08f213dc11d89fe807f0d6c5a38333213200fc5428acd163a068c020856b0ede2c540f18551081206d4341868b0d121b74393875b0aee43143a3c5090cfd00fe1b78a7b0ad61dbc0f1803f152e2d0402084090cf33fa40da403f8ede078c2b5836f095a0ccc18f8321064615c4546855108121d1c0f0847908f60a0c01180eb0476294c53b803f034e13dc33c83468e8f0dbc199831f06420c8c027801b003a017c14189f909021d6c11d86d714ee069c3a3476f863e0c8419181d903b6007485345718082068c1b784ad066606d43b7868b0d0a1b7432483471f0213742b885070cfd0d6e84c831f06420c8c5508a4b163629ec1ad801d00be0a0c23d856103b62c3c5908a271536078c01b8aa886b729ec190832303b207840f184a906b62a0c58681b316231a1432484dd142314dc55c435b863e0c8419181e108f60a0c07581d903c615ac84c8b1106b62a1458a8a1114c12c4654b8b4114e2284602081b708163fa236cc6dd068d0d6e18f83210646078423d828301d6008c254847903b2078c2b5835b151a294c205803f068e1b6432484dd0a6e29e21adc333034601040db86830d161a1485e86450dba19241d2834709ba2c442838399142219fc1d983ed06b529ee84c832106462b2c5668a7b15ba010459a81d903c606dc0f184ad0d0a192426e853715652cd6020805f1406080c5544b1b863e0c841918b1b161e2b2c2b08283051a008c00e81e108f208ec1204b1ba1320dbc1be8a85159a2c8458e83a5051a2c44537d0bb0481292e18f832116162c6c5498b5716a62b6c020856b0ac20a0c1478b3f0512036c5378aef08163ccc345865d0dba04141a383b1026e0db45258a1f019e2cd2550caa1168d42b604d823a95430c8419190c1151e43145508b0f141a2c3478e820f00be078c55c8ae303c214dc237847908f606cc34186870d0a1aac398864909b616b48568407082a10745828a5f0ab2039401e865b05a209d2856cb0d0b1617ac85b850d09ee2a92550d09906420c8c0208aa114462d6458e8f1d00be0dbc0f181e108de11ec0db868b0d0a1b7432483471f02101c2d690ad0b1542de18f832304760c6c04d8244a15b187c30c8aa78636180a550c041218a42641d28b11217642dc27b89ff1e3a2a8429b8aa706de078c8568f32a16f1a042a78559218d2c4602090c5213228545888f1d06de078c85b50c79422078c78e8a1a9423286c02090c521320c84191805f03c211bc0da86870d0a1cc43248a110a6e2b0a508c4dd09b614341b785ad0bd62c8458a84150b151a061d28041066643140d486810cfa1b8c3468a1103c606da508d09906420c8c0ec81db1e3a013c00d8479142228541cc836f07661c6a862d09906420c8c25484ad03c2017c50850c1a182080c54750c1a182430e84c8b16a18342fc54750bd806e42f285fc035155142f61bb80531e8542ee18f832321731414052823aa16f06d43428abd0c9214dc26e50b58dbe42ce34681b6a1631c3439150af806a06da3a3c4ad066a42ca04aca9f2132))) (q (ReplayFast.packedGroup 6 0x1c5408285770aea0a9415582e7033618ac0b785b90ea219ca0b8c49f00820ccc181803f034a0c7c19189e114ea154c7998a7114ae1a2434684f704921c9c33e8955063215dc25984b105ce0ba446285f10e3e05c2116c49f0ac1040e0728102844f127c0208f32837f0a4c01f832106462b5c57682a5129e05261248ac2820715641fc400d801a2bf205bca870e450036547828d001a28e45198a290082127c79986830d161a24343865d0e620a6452786ab0d2e277c05b83a50dc1038e1d28a4e801b2a3c146800d14be00f456589e9007e0a6414f8149161a126479986830d161a2434386850d2e1aac32e87310c9202dc55289f108e2120455c858b03ca16b42e08b0b095e1a0205bc6c50592037c01f82e309ee02dc13b8273045208b42f985ef0aaa0aa41248251049e024c39181030316066c071414994be17ac2c2857f161a00f44f484991e661a0c34486870d2e1aac3628731016e2a944f884f308f22ae428685370a5e139c58540b781be00fc17184f7045208b413b830d04e61434128824f012615542ab863502ca0aa4795400d85320a7c00680b70442090205bcaa321762b3c1d28adc801b010424f8f330d061aac34b856f016e06fc4f182e3029208a4113846b001a09da0a4ca11007d038e171819f0c5e0cbc36886c903161c7c07180930b9e05220dfc041093e3ccc34286490d121b14345865d0d061aac34b856f059200fc18f80df037e0b8c139827705520aac23584690a9e08a411681bd0492093c0498b4b0b86141c2c584a10c0617cc081819f065e1b3436886650ea2062c09e85b713da0df426f41038616040a301c30d0202226a283c61f0c32180a0dfc041093e3ccc3438731155e42ec4f884f308f211c42408b4b0a0e17ac0df45078a1a0e942978abd0b8614dc2738b28837f170c2c540b7893e01042838f3301be0ccc341868b0cba041c0b28161060a0b2401f81a5063e0c84191897712aa0aa415581bf037a190c48d80b705ba268431985b70eaa27ac0c54507807e0c7c191850714aa0b8c4aa8a118492295a4fac6330b6e0cbc399c6d30ead1cae39387328d671acc33e456b81da045a26ec1c508d209d2146ca8f051a127c554435b808206d44fa803e838700240e1428d960e0104395856b007e13740f3835b14d228a41468a75081215440da86890d0e295c39386a90aee284411e8a5514e2092450ac50b04d5284616482a0851b0a3452e832514ad278e52a8507a176298c1d28a7086b700fc26e81e7160e01041ad81b50d161a2432e86550e4e284452389e3007e01040f381b50d161954508850713cf033c84e4507859200fc0dd8321143e289c2df850693c715ac20789e3142e03842a8810505ae15d24f1c40f019e278c2a785750b5a279a4f1c40f063e0c8414180db13c604124f3c0cf0086103c2b581af063e0c843a6808513c6041406d80e105062cbc243839f005a027459149e3881e15ac16b85750aa22cbc1d58b4089bb2c1c020872b06b615ac50a84dd13be290c5148a3501220a2452844dd808215ac01f8a31146e13744f3840f036a1a0c344868f0e4e28ec50b805113c60a145a08afb0ece0e942348b23038e42ec1248aac947706d434186fd01c202442a8845d07ed279e1448b59074a2cb41428a6e89bb010401f81bb15de279c5758a0708160244028865315ea0dc42508ae50b7e12ec26e4a379462033c51b8ae707562bca51bc0410ad60a2451b89ed167e2d5c048c091036928c65188a5a946f085419085c905bd28c62b58a69051229d42a88409008229c40da86890e4e1d9c1428a5c942b00fc0f28a57007e079450a8ac905122ad250ac03f03ca01042b58f3313c72b044f180918aa210340708339007e0694341868b0d121bf432e872707ee0fe479681050aea15dc2c781210b9e05140cd862b0b723c943aa80510d8e062c321809108952846028813700f51d2e20685511e611cae53b848105161cac51c89f104811cae143803f00821cac3a5868d036a27d60f281e715691cae1458a770a9e0a3c2b5872b1486294451b84090ece293a395c28b050e29dc240872b13e22abc01f8321064627d45708ab7049227fe16782d7110127d6561832515d927c618f832321591cae2b5828f13e229dc2a7872a93e32d3c2048b3a8e5715d45a74507842e1d3226ec21709d90e462048aea86b715ac01f81a503d612bc508833300820e441478a770a9e0a1c0db86830d161a24342867f0caa1c9c32489f109ba0d6c028837d00f9137601f84af0e5613742838b4a86b7285c513835b081215d24f8ca4314a227c451a472b86f2132c30c86230b9600fc0dd82190e5527c620485b10ae91cae19080cf0e9a2b9a1c8c39114d515860208333007e07ac2b089f5216a1d6a2b0c041007e07ac0db868b0dba0d1c1bc80cf14c90e465088041066600fc25781eb0ad606940db86830d161a2432e86dd0e4e1584207875b068e0de41b789f10722285c0678b2e87231bf407085511e5a041433f83f707f215d42bb819b02420e442e7872b0b623edc09e49f18dfa00fc0d28a4313e2290451d80e10aa2018433f83f707f2108c1c88367078228fa2b0c041007e07ac0db868b0dba0ccc265856b03760c7c19089ff1486294420585610eb60a0c4f88015003a0a2410c808893ff010401f81eb036e1a2c36e83330ad6) (q (ReplayFast.packedGroup 6 0x3d6a32cc06106cd191e21683770b71180e2f3815b05fd17ce8018c308aaf155c2e882768be306ac10c45ef80d63efa2d7c3131f19141e02b81c68967424c382435b820a0d2a1a4c5db08a10b9e282839a85c7123450d9005036904160258047009a00bc009801107d212941a484a3020a0b8c7b88011002600bc171840d18b60044009802f05c6103469f8011002600bc17182e7081a3c1a173c011002600bc171840d1e0a080c24581b50d061a1c32286a9081a11c417383990766059c1d7847106b6382c29b826b048e11ae1218245061e08ea1adc1c31da90b9e1d48ee685c732fc5bd847108de308417182e708e2122c632835b195d11660a8845886b70e6410181b50d0619141d98167194e0ebc1e08cb485cf331c6338cb10aa2080c0b1839b07321a0c34584470766191437e865502ce32ac1b583c1084632e41fd837f001601f2171c3a9198106e631d85fe82c7080c8574105805e004c008835b020a058c6108cc108e2122c2378c65075e080c0da86830c8a06e465d83a919660e641e083b302ce32b20dcc1b9075232ba0dcc551040606d434186fd0c8a0e6c1cc844707660fe41f9800b08460dac2838ca682c711c42458b7f16d22e045ad855103721a0c34486fd0e4e15d43b385b116e22dbc1428b6d0206111c1cd83a916ed0416245802f00260044259810505ce2e4a082c55101c2122c2f7846b05c61544070848b08de0ce469e81630352041432e87031e5a191c02980a9001d058e1d7847119f2058c37f86e3075233dc1cc83c1076633d40b3c4ad06ee014c1af416387f2111c1cd83a919ed04163a485510aea16b408286590dfa180a082c7490aa215d42d785b10b5a34f42bb816701c20ce4796810502c604cc2f9870119f61ac40d482750c5617c4257850908d917c615785618d6a1b24195446b891611bc2f8846b03c6082c0fb865f1a12158466c465f83ee082c0f1848b02ce1a4432f86808d2311bc0ef868199960a1466641678e96059c3a4865d1e59197e158904a8c8f0fdc211836b1a4911ae237848b0be2154407086470e861d2437e865d07ee3cb4082842302ce11ac09b836b06ee33fc1428d0a8c8f122c2f885510aea16b42d886030e0a197c79681671a220a1468246038aa203842f9c76f07ed17c62a880e105c517be2a880e118520b8e10182e30369158615881de89670384245846f005e00442598c2b16ce080c2b08c330ab206d434186850dfa19241fb842306d6111462485ad0bdb12b41bb84de8ac303846158203212a30dc2aac285048912ce2598f068a9f3c5432344b3982a122c69f80e1005e0ce40d18203096606d2283c3770e3512ce345865d020a12cc14f8a2d00e60c6c06c89b907ce137628589b489671a2c32e8105145a01cc235c925048a0a1410f435b997e3c14245835a88cb068c382868d0e310d6e69d82e78aa203840d1871905c71a0c34486fd0e4e0fdc2ba84230b5a1112154c61b0c2a16142ff42738b5240fa0e1c47108de0f041b481bf80360e620b8c1c704d61aa4349408f83ca06d2006ca8f051a0034583808f053e2bf4020849f1e661a2c32e868315ae29ac355840701be041c20a8b3b0ab20c1413b408f960e0034547828d011e0a7424f804102e208f40df8a59038629520dfc273037e2b5a139c49f06b506fe06f803f0d061aac57682a504ea156420a8b3a82e300fc5198a29146a037c15281e7036a1a0c35582750ab21054521408f951e2c1c0068407051a023c5198a29037e0c0c24f8041007e05c4527408f951e2c1c006828d011d08b6319832b0e6616da047c23d0592127c0208333080e00fc0d28293011e29644f08a5514e229d427b85531e6608b434186890cfe1c9c25984b10aee15d42f685f1049f1c7c049c74f0b71023e149823d0606127c0208333080e00fc0d28ad701be093c55889ef16b23ccc341868b0cba041c082819b07562a5c02881330c86023c0498fcf20b9093e5a58303093e010401f81719e66154c06f8333034a1a0c34586890d56197439387150aee142433f84af049e05c2006c00d160d071624e8553036a09d435586828123024434181b508ce119413a86910389024634786ab09b900360068a8f051a024452341bf852629420a4c64f0d91024656b8091037e0524535840b081e2d3c5a38b3b0942157c2df831b0b15070e24f8041007e0a4c7998a5b14e2295c34182a503ce13dc12486970d1e070c115414994d600fc0f5849f0082103c0da86830d1e2d3c149803f095e2bb41528149038909460ce9012812302440dfc23d155d05c62a9827504ee15dc2ba82a505563fec2f885b90ea21b02048c49f008200fc0df817104a22b6c1398a0303d206d434586d9007e06fc1288adb04e6280c0f48a5915be279424f804106460dc45668ab30492240c14e82c905ba0244222842f15a909ce559803f064607941248903042a0a72128c49f00820ccc01f81eb036a1a2c36e83470eb60de450180cf15a105c60df849f00820ccc01f81a502e2037c12881eb095e196c0da86830d161a24355865d0dba1c9c08383470eb6066c1bc8a970aa615dc2ba867f04ee18ac27b876284a306fc0b8830304a206fc24f8041007e0c8c79986870d522d64564831b03ca092450a896c84a3127c020803f034a1c64127c55301be1a0c34586890d561974393827504ee) (ReplayFast.packedGroup 6 0xe62092c9c11396276409289909f1f3ae4782836f1da910b62688c111da20dc475a40978132025c0cc406580ca0da20c4c58f06ae06242164f8d9f2207827c2c2790b5e3e060c682c29ef713f46254f798046045a323c2d70c8d3dde16b8f268e3b1aa438e475d89a21d72795c05d026125e6315898512f2263422f8f2a9ee32dbc4c34f63835e0b1a5cecb9d03f6334a7adc35702423f8437a86650dda1c2c09c8383081610a279dc4b709d53cc600f83689c1706ac10b4733833a0c2c7b287331c153cae5bf858f0ba242c2534c47b090214b2323c1210b1e067c319830b1eca2b8c366870b0ea2191a392c45f14d217543924b1183362c441954f278202067c1858f6516231b3436886650cea2c42525c11f0b22292a791c6d102862a1a78ec19301ad3c560c980d49d8b120c2964ea7829e0c4413c82fc9d1f06ac0d782c096232c4409d47258e1e1c92741c4b709cd148e29385229c1718ac2b985b69b5f3c6408b4d719e462842049c09316fd346e16c81c91a352f9e2688be69a47012408b4d1b84fa0b02685c043011133fe2698bf499f7349c1b88d1c8127163c384809299f306b40d58fa897eb163c2dc4a5594aa08148254a6b97ea3b141be8e908de729a43798a6a981702e4092c125181519de33b816c99ef04845714cf583760862605c3570b32302a66cc3451d2533360fe81e5173d331e7308e4d06de38fa65dc62115760784033843a988b0ebc1d083ab1d4e312c6224cad995a34cc0f28d8699673f1c7d54cb18d4e1a12656c1fd03e2334a633c20903de07ec66b4a4b949616da624c2791e5d30de09782c68857049421546578cae01f2619c283053930ae1b68d1c91a7234c5b789888c2316643089056982f09e414f4c0b9fde0efa5ffc38b1d412fee16b82cd13212fde5168d3297e73cec09e4beb85b20a825f3c2cf15512f760e482d904312e9e6d7836f1b4d28b65168d1696ff04845bf4ba584f216ba5c7cd1d03f62fba5c0cb81041207f45c84b819a6607ec6044b7f86ae163c2164b7783363de409d4b7186ae278a5b7c345020232820c4c189077d2db61be83771a292da65c88d1706fa34ca596cb2d18152d9e079819896b73c8c09e4b5984d61a9c34281b296af2e9439e8bf496a712d41b14b4f8d5a104c65f80e11df52d1e60d89e916fd2d0609e8f230b6d2cfe394868f0a0d2cee1248d88967304bc1624b35808206d2597cc171d760dc476b4b2d9d5e0dc47664507896a141a594cda71b5e0dc45d3475d9ef61d747714b23833a2c861858f64963b11042774b1b8e1e1b2a58bc145204640ba58ace63019e2f72588c18502d92c3e1b480c504b92c3656f806b0a5628e2585c1531e152c1610381ed19ad2c063198ae295fb3a3c73185371cc12bee03381de95f321ec166891295ef045c14e4af3840a07b45c14aeb9ce22f741be8e4695cb22ac1ab88a295c7067c7bb4aa5954a34f256fc06b03b92b765c181f117292b060338ac08ac318cc0cf856095b7067c36c4ab397222acc68b4ad78242047c4c64ad197fe30641b78bf2959f01a421b836a959b14dc7574acb959614f429d8cc4959732e429b8cb69593017c02e82c695830adc0ef4ab7958214ec55b4ac19a8214f469a4abd874a2e3a55dc3c700d60da255cc6b720ad2ade29b8d32870b0e1437a4ab386e2348a558c0530ca51d3e1ab8f5f085a1c2437545618ac241120c1c74f0eae1ad436982af03060caa36cc32b0db21b32557c35708592ab60c980d095570ddc1be8e9a955316442dc4aa59a360e946964aa380c23802127c591049d2a7e2e484ee953709642964a97831e03421e1c3c318952a0e030836894ef15a480f4a279efa419250fca27143d278e09289e28cb700f432d4a758c6a3f52538c03b036929be01e81b494d702e48034a69828e3f9a532c3db1f1d28d60958a3494c70c2482d4a5f882e42023adc19d1ff90cce199875a8e7b069c39e471983461c621f2c0c107c929766dc82491b0d296e0c780d494b312b42578d7094af0dcc1bc8d1494ab412c0fc82071729294604584f70455293e25b84b90c4d0ab62c882ac8c0708bc3014a438136025c1304a4188fa11d42734a3b80d20d9a51cc4bf06d128de0328198946b073c1624a33840a082c8264a31881e32fa50dca311436289c1bb8a1e943728c450d8beb06e62fba518ca33144e28c450f4a3394362f9a518ca2706fe3a4a50fca1f1d59289e1bd8a26945b0dbc1bc8d22945312bc0e34a2786fa0dc47654a1f86fe0dd474c4a1b943630241b78bf694370de41b68bfa942f00fc0f581e715dd280601f81e903ca280250ac0c1033128460cf813a8f171e2c3c68488940739e41d28e828a47148c24449f18c2e18742fe49ef833a3ffa4f6c03d1e4e06d24f5c7090e9d27a60d187191ec61cf24f2c22f1f09278e7d384288aeb135c2ba49e1881a15d24efd075036919e602086788edf069c124873c8caf195c37446e5892607f43724769834e12348554767849205c23a5c0510ed11c5601d86d48e07039413b4701a04e0ef2370c05f0111109e2a9857686a3104c1a84425890210121dcc9d504ce25b21dbc427084a0ee41db8f2a8db31d442dc45f79fe217da32fc65f08411b067d780d08d271a4c19746b18e8214fa349cf930d9d1a461b383650d0300442378f1087ff03b41ff465f8682)))) (q (q (ReplayFast.packedGroup 6 0x33ac70381eb1a9d258e132896291bb23741ec88e49e6f0f8c7ae469b817e034227dc4fb0d361cf256ecadd1e6d43a649582d710e5439e43d826710dd439647d826712251d063a090a6a1c709e417d50e188263c4a54dc4c115353a8e1a284d107163a8a25fc10116210f1e25f83c70a59437e05f80d2a1bb1d047d94fe99baa37241be8bae96cb01e409e4b6196c20dbc5b24ed986fa0dc476c4ccd89ae13544e947418e8231fa633c1ad04812b766338ccd15b9326648182671271324e113849f00823fa24c1c1fb130532366468c990812324a5ccc1ff173103ae15080eb0535434e15082b1053d3bfe2048efe99af2edc4f48b6a973f127470f4b8399ae2e7c5ca8b8303ea2e225cfd0d30402079c5cf50d3a1a62f6a66bd0dd041607cc0ff8cd6a1bb437466581f71a0d437610181e91ac5436e24b84911a8143662498499093e3aea86bc39f1afd34ae69a83a51a55434e0f58b9a9cd3105c2b548939126127424f8dea9c933924207840b1cd13926724840d1c812f1e2a88553178d34e62058d389e6f3cdc5df90d3170d3cde86b8f371991435e10181e91aa5339e5df8201170d2ac66738ab119c94356643840d081e378a869c20303d62e6268cc5510aed317e68c8c5f081a3482864c1e921912a9e30e8617154d4346868826904ca1fca868c7cd04ce1eda867cf1d2036035c50a8064a09f09cc2224bb5a09e2efc5da836f1765413e827837706fa377247fc8ff04ce24a2674c39f19d1433649483d91245432e16f8285186d432602890c789322652399c1af0e65431601e8b72a18712640da50c1892e3afa6facde91bea0dc45e050bd87420eac6ef5095a17a42546f3836d1be542f66f08def06de381a85dc3dd07ae23aa85bc19d1f8d42d6663837906e638ea858c1010336292e1688a4aa15f0b3c16b8890a15713442a14e83833e0674432475d9d061d7265eccbd08123282853c635065d3a0e16b8e82a13315fc150407780ee04f263fc6350a8121c64388c7ea12b0dcc1bc8ddc8273067c09c40eb81d6045a623c371188d424e3858672a02b066c80a50818afe172a4d4c231015a090a33bc5d1028619da47cc22f062e090233bc6770bf521ae0cf819d10d51e4e117830f04811d763ae879291b723e4183830b11b523e647c8305135130ce61982a0a0eb06b411f5065a172090a81ec30f04892d6e0908b5b2079416e1c9909ea08b142c8364feb8b220b4436c84cb023e0b442b08feb16013e962b786008e671ccc016497b8c4a25ec7d281e098670c3c6194fcf8c3a18841878f8184f23e0417e4fc78b220b3c36c4fb786320a6a5a9c05716a51c0e2a987029f2b02c40a44f75863204240bc4125a0ce04923c6c787200e1e143c68f750f1d2c5e1858b169e470dbc04a4e83859e1e0244cc0cf0485201e18d82448ebb0b3440347338c4a03be0778b66824b3a0c092814986320912092ce83209a04941648fb6824b1d74741904d024a01bc121824506060c6c1878b0b023205245808869110e226445190451e462dc20a4c7331f8e27744d289cb12e2066c0a18f6508be02e40a44b0b8c4a25947e78f9482af055c5854fb7848613fc7db504d81820f8c06a475d9d06049403786250486091427f8303061e259485c8fcf0176066406a811907c63efc35d8fb720e60b2482d87330eba413282dcb011f8e066c09e86650d9a40fe31a832a9fab0b0c10782c69f9f02844b24fb79f7e14b426082189e8b06bc0798f0a9e87033c2314e83824a033c65dc61708c52dc6319832a95cb0c1c46a4adb9d1214dc7434abb81820f3236cc6330db12aa605e806c93c7014c4cac0351e89263e1678890931b18cc56d4983806a3d0c0d849818a16263a4bdc0671f4d25e62c78591131925be51a904892cb13fc11d494d89463a0a469c0b101a122ae25f8364825702f4095806c8e67416c45646bb88de3eda0c1c01f003600440e78f0d00d904968338625024a3c7480d80d7142a02f47df903e824b419c312850f07aa0f8c7628fbf19760fa47ea821b043e11e4238848509fe06ec55d82c90486090405380b101963ebc18190371fba019c0e78199027e0c6c18782910e6610f4092818311563f1c0cd86bb1f9e099c4b78b7112c91aee4ca897b0c5e1aea455c42d0ac22206133894c8307416c826863109a222042c88183155122061338880824b22ac4698125139602e44b848d38ac2264c4bc897e9157227c4558ae513c62242399c73313063f1c82d8f7102022ddc08f88d313013dc6133896a93073dc44c1842d1ff5260e216856113063ddc4be4f71885a4132399c7331f8e274c4e08b6f11591cce3998f710ac223427b8c5611ee225fa399c8a5115e224439988689977419c1f18fbf1faa086c10f847908e213fc16c8243048232ec7d7829305221084222505b84ce2222826c267110541160ce819f10d2099c430503f8436087c16c8fa6a03f163c3925013906e0f5c41450078f0a0f5c3c34281835e12241408fdca0070f9c2a34fff835a090a7eac52d1f7e3f527fec6330c6a27027fdc8e51187099c4614fef936a099c4ab49599376099c4ac4fe789fe090a7eac4c1043525764ae826713813f3e133895c9f8f232413388f49f7f189430e8617149e3a0c7dbc4710a593eae1d28e568e6716443994ec588fa3b127d3c6250c3a185c7c64f9389fa) (q (ReplayFast.packedGroup 6 0x1962697c2df0b52432c1224385870a310a595c30720d92a6e54d894689db307403084ed1a5d0e9e1d883a71655341e28182f304752c166b18b051a0d0e0e3768345070534be0448d0b207a3f2a60ecc1d00c2342c8264c1d888219624d3c7cb04ce1ed2140c2c1058a0a0478a41818632060247bc581094d236647b88d90616269a47bc30511ed097e8148f9304bd2fce2cc812117e63f6212fc54d04bd2b6e86c8fe11a3e123468e4acd95b614f45664adb9d5a14ec75d4a29a052153238acc1d15b508ae37290050e29002612484f714520024115497184ca25c2667cd2f199e07c468e4d2f83fa07946b54cd199a207f40f28d7c99a334bc0f88cd0a10b1204842512d818202ec1cc4d079ac6332c0f88d069ac707f46b14161848a026c12040dd82c203740834679893e19e2895c12117e6418a894c0bf04c50d6e1ad834c877b0f641de4c378b5230da893c2370bca0c02842c2330ed50fc602983390c8a190c1f89084a24b0f04882512385ce3d541cb50a988f611cc27341c383860f047888011002642a41b45121860a3ed288fc143061205ba7e5c01300863f2a806c2cd201942fe10190bea23b15941414fa18aa203847d042f185e20a0a301c30f0c0522b65fd88ac81db011407644398c621b3436787510e7610e42dc49f9807e27e40f78a7885fb063417e511b8c5e05141285045874a3792724c62d20893526248837d0ca52bee05f8fa904c206642948afa83d3079c0f48bae97332e646a44c8d9c923232821c1bd2085446619d903aa22f0c640bf427581ca09d288ac4930365408613290209cef39ec73b83731ce5444e23f847709cd0eb61d583aca223127c2498e44892f125c248849b1e1142ce16988aca12311bc1b5502388f211c42734b678642049c5b38d718b3e0b0a2a7c633024235c45fa41c78a9e071a1d6c3431e9e0eb462c4fa38b7e3e8a605c5191815408616581bd1a91069e0d3808b0c85277e24e89df1a310fe6070840d0aa20fe22f6c4930406058c80285ec9fe32b7c06391048a970c8c294862682ff02c40bf451b8a36152a7c1cf751f053de625d836482b305647bc4fdfa04617e2082c10520423f7a5b8c5f91fe22dc27efcfdf0209408620c91109fe7056c2f382fc9f7340847dc4fdfa112444226ec4dd13713de60aa802c96ab3fcc1954b43a01e0caa58fc3cb079a18840c9843a8bc7056c7ef45df8bbe178c2444ac781820f42539c0a30735286600b8029022d15d60098f78820b2d341d58b09169a04141d78f11009629221efc163152104165a8846f2222128c1ef810516aa2a641b9837f163e2894846804700c22d0c80c84070836443c53980890e0a00f40f190b2820b444c1bf837308de2b1c082857508260ebc5224a13882628622bac34d203200445099091143104162458105069a15d45484ac789163fb454885751fda104c59e4575880e154488787050dfa1a343a18575083629b22bac03d0ae90f7e888911509460f7c56383d50a8e14d488b4ac787be128c1ea8ac70a8e14f488bc45d137610f47f643df87be2a641d78a2e87bf29241ef83af158d4456888911389462d221efc45f0a7a0f7c38a511196120eac5a6510f88b611742a883f28aeb15d40db508f88be1174847510d840229ba36dc6db2211442e203834ca213116c22e80e107e903b6076802c8df7014c1ae43df87be1bec34342758ab209d2047c49f011d13ee0d384faa20f0c842cf862685cf0294173510580d64412881c59d0b9533ee5ae81e096db440c5b68cfaa20b131c1b45103972a2e2c1b78b8c89db11e423884eca0f3127483c51019c2e37ec1d48c308ac7159c2b186268187030c130455d897a077a2adc55d0ab6189a87fc2110a393d2e05c8f4a9e7f19041f38f3ea1fb0c0c1504c3d89ca087a21cc60f0a85020e21c806906d502060418001010107ae0f58c3d040207d466450f3a1e62492455c3651156130c31350fb949e139a87cd0f509dd43de2f782630a5622aa7cec569005a3e7402f82629ac707940fc8d629e2711bc789469d8a26150434e8254a15718c48554ca5994a32da87ac217097a139a798c47f1e61019623d80649903379470c840f190107ae6ea81eb19c143ce49d84d1127143c67078de70816320a7bac18f016205e47ba810f20bd43be2bf90ed8636181286dc4e50c7a152a84fc49f0816038484146c7a13e06c2225c211153d0ef61c585110c5a142c2e7853f0e7e1b1c37b844b030e0ef2458c8b104ce22ea85ac4b7154122ce18388b2994b327c1b78ca49233246418288b491ef0c1c47b4cc7998e42d4722836d1ca52a6e133890689ff13fc54d4fe1893e436a68dc5a31a35310e28c8fe094e312645384b398b522ce256fc4c715bd0f0e27e83c2876f117c1db470188be1c0208ec11f023930f66a981e719dd2c362608b0c83d707ac6a44c2f9bae37241d88c2e987730f462183ab075e0e8461d50eb874238f234ac015003a0222106c20d0d2a1b327b8c84b10a20fac4214c4f89fa0e52621cc4307460eb47524c4398860e7c6274d4f9ee2274a656ccad1a9d435605082f501e6057285dc017003e022269cc061147123fe47f826904ca256a643c36d06f23a0246ed0bb11b91b9e373874898d3255418288c498c7318c69c8c6898c710242078c6290e343544388c869ebb099413489689a9f) (ReplayFast.packedGroup 6 0x1fe442d85d30c621c8c38683d3109e0f8c58f45d38a32144c41c851f10b5116619f83410b9a175422c8854816f117c05b4533a07214ca2dbc0a71ac514ce1f78007108e057c015833b0032045c3ca8b6f1055145e5018e8c88db134c36c43efa1fa1abc1f7846d08570624003833b07c6290440e8835085620b2236c3ef08da001c1d9838b14820cec19e833f1d423b0c771836f1f96207a28ac0070f4d12fe31982d7097d13e6288872488db0fbc4288007107a062419d8a41104610ae1a284d11d690fbe1f386ae87a70fac21542d18a22144c8ab8e6f0fd50ab628885190fe506260038845055a06241f3851f106e001c4228487005611d419d8019067a0cfc1a082d110a643f478a858b1d62404c754840d022e327a168c18907ce147c41b833b067e0e2c8098e9e855b0d14414418983121abc003848708ea162c42b8007108a0cec1a0885d0a163bf475b84091e0d06260038845090e11d44148a410312162c15688531e2a00ac19d8019067a3e3c08b8eb2855b001c414884507c6044c41b418987c620dc87e88531052001c422811386760cfc1c583451d41024e5539128800f001c04990fd10a60cf419f863b08c60f8c21e8829106e16cc4264007a0ce001c049843d104243f4424884b14821344357833f07c620bc1c58ee280fb0cf419f9152800f001c40c877900fa1c2437880930f0a18ec19f8aa720ce118c7b5879107aa1e1c288818880fb024c87e878f028a161c19d83410cde108407d819d0c7605b418186010bba3e6c3c140079032024c87e833b068204842c380070f56066c03e8661084203ec16b813a80fb024c87e8819000e1eac0cd812108ba1ad4384807d0c9e04fc0a18813174a16bc401826d05a20ab203ec093000e02d42c390fd067a0cfc4118b7f106227c41e94007800e024c16b81210b1e11742f58407066218cc0cf813d168244ac79286610cca19a424784ad0e121b3482a832f07de34643a187450e4e1a3c324807d0226135c1b784f908da419c3bb44f980420cec00c833f0ba61c8427c851717d238f42838089041e3592089c4ad066202540f181130eea19fc2e987210a2a207203ec6330b1e117419884d10a661c8c2e9877508d9001e2c7845d012617ac20383310e36198433286690e121b343aa905520c60fbc02982d70c66067c19785b70b72082424784ad06ee19342bb87430e921d1432a864900fa025400385110cfe174c391471b8126161c090833b06820b5c50880fb08411936247864d0e352066049833b0682161c87247b181621a6a3d7c33d0682163c89f4113867a39bc1f290d08127024c0899067148235f43d887a30f5e13443d7850b1e0505f6188817c8f1b117422d88488ec30cec19e833f14d516ce1ab838b1d85044e049833b06821e5442e87b3022610842b7843d1056213c2d9875da0ce216a2d9c58f067a0cfc31884d10b661d543868b7f227220e2049c33b067a1d743ca885d03360b5c319906710b610f44158a41109e13447928093143e0f8c41c475d8616067419d833f087a40e43ae903b014e05bc09f8145103240ac89988490c8e214a3aec30b0c5e0cfc1a085d90cea1b2c3b08b230eba1e34817881905ae452a40cc33f068244d23c6c2c9067a0cfc1a0850b10320b5c3c887830a3e0f9c2f1878c9033206442b8fcf0c820f9c2a45039861640e42ec86750d961d845918e4920ce215c16b8790a0730cec19f903913dd455e19e83410ffa09cc417513f8b2244fa3f5c33d06821f6413987ea816f146405b5155994232bc1d28cc0962f067431a8b169b9b37246e683a51bad454e06083d28bf31d842fc515186ae310a8a7c63504ce150a807d00f1645453628988349c270e2c709514b9032178c42951499022178c4245147833a05140b644f189e2298a3acc2c905821d6259ac49f166941de59a840920ed0b062cf82c0a0a3053c17c43fb88ba116c1fd4f338346126427a90511e65451619e8e6f07ca1f7c1338826a2872a9c7d847c58f8a0d5c3e042fd84f20b0415f861b05f945060e48216a27f2024139884e83d72c140f5513d86760cfc2f9513b8b0e181228fc33d067e147c1f083caa2730f8c55d51378572077a89ac78f0bc61e0a899c33f0682202c2f18822a2633bcc755912f874a3b7287ec33f06820d22872c1130841432e13c829aa0db08bc11f4e6f8a560cf419f80c707a5399619d83411c8639942048e6e9d670cec1a0906d1d661034650506d867a0d04836836f1d9e102c653506d9df6102c65f4ff1867a0cfc28f83d29fc30cec1a083451fb22ffc418882f07d63aca5ffc34506760cfc1ab8bff10913f6619d833d1d2d3f2e19d833d067e0d0440e882307163b84750840908160fac7738caf10421104139875d052a396278ac15120553ab61a2833b067a399e75a8bed06ee3a5a3d3c7a71afb02c46b1c33b067e40ea303c0c70c0d34be13c8d7093d7163c16b905513d616da51ccff104c113b627680611a1602fc131904d2209098e8148a3904c5325e1498244983b0b6c6b84a9b992e39142058e668807158c201451b84f20b1a276c0610112011485d8d0b09da307456f806f067a358c826865906d234bc237847b16721d3428d90e7153635f4872451b87ce190428d4d7d823e16440cf863316822b8c2b790fc9ac7018468584ed183a2b7c5828d2f209a))) (q (ReplayFast.packedGroup 6 0xcec00c833f0682009c41687e304ce087c2df88710be602c408b4027800e0b3409c84430592087c2df80270fd61f9c1ab825387a63f62013c1390592085c0dd85b70a5e0ab4013807d090608ec003819f03c6110413382e5026a094a1dbc0070056006410f88d30b7e2bda172c26706760f6c05c8f4b0d4619c437b8a870d921cdc1df8a651f66453c1bb836f10220b945d143878c7a13942e543859e3a147a168c63d0a8904e616881390032008404482cd070a2f7479f8804870b001c22185b7088218fc168813905920064010808900fa08640cf806f08fa07842cf83ef0b9615bc1c283b7109620d442187f3055a0e1a1dbc13920050e1e1eb8f5a870b16dc0038441033e202c4158821028e1f7c40e862f060e17440908a870bf10b4609c82c900320084044807d000e0b3410c81bb007e067c243802709060cec23e833d0a5e18d431f85b708860e1c11d81e11d8a0e142cf862707aa0fbc2e585cd0bd215bc78a82d111ba099c12090950606202c415881f028e3ee21c3c007088616dc220848700560cc419d833d067e0d045ee82830ff61dcc40087fd0ffe0d5c1a28e951d223a6471283ed071a133426786b304e90e1600384430b6e110431f86350a5e00640108089043206ec01f819f090e009c241833b08fa0cf419f834104760784762859f0c4e0fbc2e585cd0bd215bc78a82d104ce226484a8e031bde37e44058821028e0edc40e42d1833e1f743fc87e70f3a0c1c0a18fb882730b2403e8007059a006401080890426067c16984cb09ca16fc21486350056110c09c880b0ff6147c0c682d117d6445c08b42d1867e0c6c18c882b22321e8c28580a70ec504e600384430b6e11041648635059a01bc1c28801107620bc168851f07b604641a283870dde1bb43358739027214fc07d850b05420c6c4274385800e110c2db82c900de04841c2882d07ba0d141c386ef0cd604e407d810105420c643d2438582420b2431a806f00fa0cc419d83db0a220d5c3a78f5f070a182c2c985950dd61bbc37686bd0de219ac39c8a65077604e42a1853f030e03ec19290c1054213ec18c82ed101e04043cf4429800e01bc198833b067a0cfc1a08827100a1ddc139851f109604642db8443106a210c1ab83d7068a0e143a78ddd1a2a3a4474e85930b2a09ac1c6849d0e390fbe31b9080877b0b3416987b8865b07a45cc4253800e16b419d834117762ecc5e18b871126154483b4147828e050c4118f150f45057e204907880fb0d0419f85e3059a057c401845b05a601f40cf831f0592001c01580210b6e1ff412980bf0a422014220813110021fec0cc812114ca04fc81342538f72001c010847d03c2094c40284e50431094e2db87fd000e110440087fb02420d5c53286f50e160ef4214415f80fa0b4c129815f000e0b242cf863f04f20b040e481bb1f0a16dc41c87e308c618bc2db83d507ce20d4133850b0d39057e16480070b3e3e14697807d08860cf41a0827302be1e9c1d98341067e178c6b180b11fc21e8a0afc11906820cfc2f1878d033e057c0a286510e160cb4427884710560fac1ab8428865b067c08c81450cf61c3c709415f805600640af811706820cfc2f182e1067a10ac41e913302020d5c6534253800e0b2413c82c1067a0d04139833f0bc60b841f787c904a639bc23a847d00323cfc37087bf09d60cb2129c0071cde1f040e48279058101f612982cd033e0b4c03e8e6f0ffa0d0419f85e31006001c19e87fb088216cc40043bd88860fac3ff4253859a067c169807d1cde0b240038279058207247c38f3f067a0d04139800704f20b040e4833f0bc61f242cf8f850faa39bc00c82530dc21efc196c7c507161d82129c7cd09960ef203ec2c9000e14cc2cf8f850a660b2403e8253000e174c19687b68ba702d47f8800701721f04196c3e71f9e436a129c2c9000e14cc1a0833f0bc60cf42db82ad04a61f8c3f787eb08861f7c3f3835707d63b3a129c62f000e061c1a0833f0bc602e44189157106a34bc13c844304ce0634160882d03760fac22487130e2e1a843698253065a088418182f88b6f0cfc19e913880fb1fe405c88391f9e01f2299c33d067e1f6405c91390ff9147e2cf82c488570cfc1a0914887df3e243dd82790eb10f4e19e834107a6102476743d3867a3b52089c0531305001e8338007022610ac41a4113800e0d0419f83d3102e178c42883ef0226209a215c3b3067e0cf42158aba800f001c27c451586760d0470c8e0d0812379227cc33b067e116670b81b9a08a37ea0c4c5dd062606e2003c3ef07a60624003848708ea0cfc1a084590b16099c27c85e30a2a206a27cc48708ea001c2c583ef031213e428ac5730a163c1a27cc7f910aa39bc41c8113105511661e990fd062e204c1f783d303120cec19f82670fba39bc520880b1d4620321f7c3d3000e203c1f78847062f0c5c80443ef8a2a001c1e9880f07de0d0419f85e3107a16dc8338b1710850fbe285906710850f4e1e980070a661e9a1e9c3d3031215cc2438475000e0fbc2c5833b067e3b9c75c83a51e0d0ab6156914d0fc50f4e1f7833d06820f4c139884f0312001c423845910aa1d7c1f587110e1641543ca445987de14cc78a87b287a70fbc29987b31e2a21540c48007108e116440483d310721ebc3ae863109f10f4e22d87af067a0cfc1a08e6f0a3e) (q (ReplayFast.packedGroup 6 0x1df40cf8b5482b7056c3fb823f06160c1c3cd83150fb508fe0d682fb0f360c64058823e86770b043eb42fb8fe2056c3fb856f0c6a067419d87ed028a173c17d433b833a1fc40ad87f70ade18d401387db0286174417dc2fb1fbd0c560d781ad062a41420adc31b02b50bee0538ffe82b70cc43cd81af035a0bec3ed81430fe20cec31a823f014e1df40ce815b02d21764365832b05ae15fc3fa4331863a0cc219dc1af035a0c0c17d87db060a1e6c198c0b120e9056e08085870fc9009e0ad8026860306bc0d6831305f5026600380c1064204bc2d48fd5142a3d1404c80d485a30d5c3788709077e183c557425594523ea2129c0071f0506f62958f92828f166c26441399c0a37ec1cf8de481133bf462a83a91dc100ae5e38bcd0ab2303a013c1af035a179c18040218c6a1a4a00cc01917be0ddc73d401986e20dbc5f24007867a11f419d848308ea121c0038027004213e41348019088616dc3c287870ef61e2416e8345088202243c54019827200ac00c8f15000e16dc220802109f209a4013833b0682051c41787c110620d1416e83eb1c81051e09c802b00323c54003844117fe051c2e18252828f009c19e8e50805716dc00384430882008427c8269004e0cf441d882d0f860d5c16e8e50803300ac00384430032045c2db84410272008427c8269004e0cec19e8341028e1ea43d2879906ae0b746478e4f081638ea0a3c139004e3c9c08085b7000e11040a390fd1fc1051e2db80070882008427c8269004e0cf441c884f0faa0d5c16e8c8e8273008427c8269004e001c015833b00320d043df844305ba207c09c81170f463234793857f105504e627c80070886207c8a28f151f9502261ab8e3a80fb126c1a3407186ee38ea010c02100e2001c16e807d011208641688dda8113001c01082dd00e2087c3c88441076d01c600380210b7e0b740138e65000e00842728443108500860108019011201f40388331028e04e4010847d03be11d42758adc8273008423e81df1e3e099409c87de828f051c1988071004201f423e81df037a04e6010801907ce022409c41bd804e001c19e87fb07ca3c7c40e87df017214640de82550d3e1adc82b84411041051e23a847d09d6209c010833b00320cf40a34139804e001c19d833d143617245e7813917a10cc603887cd067a0f943e0800700420cec00c87bf01120f9c50d85c9070901c603e802706760cf419f807107a60cc41da802108fa077c78f836107da0cf41f2800708821f121b0c02706760cf46af83711ab90cc6010847d03be3c7c3df87fb20421f7a038c02100fa11f40ef8007067a170c2e483bd104e1efc3c287fb1e3e01d403887df037a0cc46bb82091a990cc64138f1f0fbe0cf41f2881d00fa1fec0de877506760cc41c38d6b091e0d821c3c07d0ff606f400385ad0682126c1b083871b150d860de8027000e16b425684d904121ca47a586450d3e2ae41b04331800e16b4198833b067e0d046c08d8f1b2a35bc1c6838f095a124426c872907e219fa1dec06f000e172419d833d14360f9c1de43ed80f21dfc0de8780877b1e4403c87cc80fb001c16d807d077a0f4e3e68791004e008423a833b08fa006419e8827011213ac03c82ad179d0ef603e8007077a147c79f8f88877b0064010808907ce3c721dace3b1c960e9472a43878aa23bfa1c2c027067a0cfc5e88bd3076a2f5203ec3850f220cf41a08273076e0cf41a082731096009c003802b0676006422185b7104e210c41a807d06ae3dc41c38e3a876f212c090819f004e001c19e833f068201bc09e88270cc21c2422185b7106a0d5c5578e4f0c123dc457185e31e2a43f446c43879e2a102c08b8c94870b001c2729002855b2f441b78bda82bf0dc41be8e5282730db45ea407d804e0cec19e83411c9e39041b88bd6804f0e1c1568385004e033c09c913c804f01f401387910272001c2d6833b067a0cfc1a08abb212a1e1c2df83db1bee33ac7018de10aa201040af4385800e0e142df8139004e001c22185150f110e1e09c807d004211d419d847d00320cf4044838709d62ed21c3c0270ef60b2c3c0807d067a0d04139848308fa11d4243878b00320084044813906760cfc6fa83e50f0e0d5c6f683a51bb90e1609c807d06760cf45da42ad827201f4003833b067a13941f39094828f02245da4139804e04e40a3877b04ca1dfa0a3c139004e3cfc3bd82690f2104e609c800700fa009c243847509060cec23e833d067e051c7378787055a1e441ed844108861e2c3c48357068a3a4c172c0cf20750ab6003863d09ca15120a3c07d004e0b24003848708ea120c19d847d067a0d043bf82670f220f9427287870432376c139859f0f160e1c1ab85830f120f9c8038cd88273009c1648007027230f43c841398592001c01384870056099c3bf80bf042e07243c9828308860eda03ec785004f009c03e82d30f7d01f60138139000e110c23a847d00fa13ac1698ead0f8501f60138139000e0b2479f83e71f120e141de402782720b24013807d000e209c2db88350882212c1ab84431086087c2df825280fb30f40034027800e067c16685b7088204e403e82c9004e202c3fd8821103a051c090851122821f7c13380b9150e1a8c12a81bb042d009e0038139088601f416484870056009c05f914105060eda013c0070272110c2db82c90056) (ReplayFast.packedGroup 6 0x66407982c68f9304c40cc47c582b229ca2b8c571036d1f063e08e148f870b34487470980b61c222fdc5fb20951f065de83771be11efe09081f28dd711d416f41f783ee1baa3c1c6e10f05162e237847b0b151eee7668eaf06de3bda2cac0330b291ee66c490d71ad91ede6b383a51af11e0e81984750f051bc62528f1080d301a437881988d031c4c88188aa85ef0c8409785a903320bdc31341d983b61a040ec47b586fa2f023d9cce31bb2080c5d847af86e22eda3d5c59b10d91ea651188a1059e22323d3c499173d1e960648f1908511e8e06f879f979638ac1b88e288937126c24f90c11a851e7625e8cfa84b3096410b479b850a0a4407c40ed81da003481b47998b5213ea086c10d00591e5613d84d88f233e7c2e5859f03c103de07b8420847f08fc5fb8c2b1a4d04c600d81308f1f158c7c5478d832e03423c5cb5d03b11e263c2809702b91e1e88282c68f0b032c0cc47798ef22d841be8c468f070b1414282c68f0341343bfc54d20751df602386e08ef70b3448b4779987231041bb8b5e8e8b1d1478345a58c82103c48a45a18b4216941f845e58bca0fc23bbc5630eeb40dc7c547738ac616aa3b8c8a5059a261a3b6c76d19462df41b88ca88edb1db41be836f16e91db65b9837719391dae6538ca106e22dea3b0cbd51cc20ddc726475f82b2115a3aec5010c4d1d6631f84628e9f165c14e474997e242fc74d4745881e3ada098c02302611d0e78c829c8b8f16f42e38626834325fc4e081a1113d1c5e633847d0e2d1d0606b8197219d1ce61b38a83086e3d240cc473792a20b344444733960e282c1be8afe8e5b39dc6438e8706de39f2394c42b14751c965d38db88deb2cbc5558bf106de2ff200cc0190dea39ca0bcca9702f11c8e2a68c3a8e3f1c5c30d83ee8e3b131489b471b837600fc0cc847519f51c5e2bf86370bfd1c4e30d86130b951c465b4871117160dfc68e471186f20dec5ca470f80c24414131455b8ab6159414f47098262066237ace8106fa2f82378c43706cd1bbe16c90968dd70144257872c8d8f2cec70446b588fa17f213fc31f04fe025c01646b382b21152351c19701a91a8629984508d3f2fec4c788ac8d3b1274537444f889e0f9a34cc20d065d1a4e29984568cef0bdc11d466b873e37a2328c12701f119365868a3915bd190665e8cc28c7b02840cc461199e638741018bc289f70b6427d460f87320e5c28084548c1718842618f6906d1182624c81b28bf70b245198a5519cd17e60ce830516863e6a2f1c47b08e613aa2efc4b50cfd025634286490129175e2a887688a9315241f845d5854a09d2212c4bd09d50e76212839c884f127421345d389a2135445e45cf95ca23a22dbc34d0696004479a45b3833e3faa0faca1703e9166e185830710c5165e2c0857907e1094e18c82528b2b04dc7d0459381c2102c1fb45618ade0a721c4c389023e1c02034c069146d05360a6817a86270c6c89d42a9862608dc15483f0889305142248b1b1645152623f84bd097601b4016454583461b1a1f5c3eb13d5001e003902c8a87001c84240ed800e03b2299c0070bbd056600381588a5f001c7ce414d800e0532291c0071ee914860038fe28a2b001c3994157800e055a0c1c007030513ee003896e89f3001c29144e5800e29da26cc00720bd133e0038a26899b001c82444c1800e3d32244c0071ef9121e0038fdc8907001c3b5447d800e175a23ac0071e1910ae0038f0e8853001c785402d800e00b21f8c0070911030e2a69123189e030a1f6c1ab15ba078c85d42c1835e06ac16d82c083eb00fc54981f514fd0f9e0c8862687cb18bc59540ff81fe269a1f0c30b22350eb61ea83ac83d307940f443d38bb617f2047c041011d0efe25090b4877b28044fc42f181e60bc21dbc49322190ed620c9088871f0f847fb438d8626438a1c3c10514cd0e160828abe86c304145814341820a2cda19fc10516650cf60828a9c867704145694331820a2ba218ac10515150c260828b3085f7041458942a7861219da08ec1a902390a0616b898c84e318cc5f3426f88ba184211fca57145907ce16b8b00838313044bd41a1859a15820adc32d199233840f98b8681ff0994007408b8c763d5a013c5110e81008626a819f05a6008200fc477035611fc27585c9042d003e67c8c670606003c32083e706361fdc18787db000e1744317800f004e1e6c0ce801f08ee12140d5847f1ffe3c842a480a70fc2188428789ef08be19bc2ec86bd0e3e1b2c531832b05920a9c14087d6804f0c64633400f801e009c198879a804f003c18087db02b61fc431a81af033a050c182831b053e0a6c07d82c906561b4433a808a801f1fdc11f879b061606740ad81af05f62c843688675001e0a7c07d80ff0fb6009c8a387ec81ff0c2c0ce8143011705a40539074801f1fdc11f879b05f6056c3f8830f0fb60c543be819d16421b343a88635035e06ac00787d7186e0b6c16c87e90fea33fc3da400f833a2c8436486bd1ff2298c2e881430d961cd436886750d9a1adc18586350ee206841378271023e0cec07f816f0bf61f440458a510eda1a642cb800f03820aba19dc19d16421b4433a8f9a862b067459086d10cea06bc14e80fb1f350bee0d781ab05921df416b82cd06761fd211fc15b035e08fc1648fb6847f1fdc18a87db0ba20c1c3f886350a16))))) (q (q (q (ReplayFast.packedGroup 6 0x6620f4cceb177207fc6e7415b82b60cb40f48af2858b2ce41b28a3b09860b122a1d00107e1057633c8b868037006c0ae8b5c8a5f03bc14144b59e32348a08ac19f214d043608a810c876739845ea82031a050eb62ac87d683cf3d3c1d681e686bf20dc1858305134507ae1878c1683cf3adc1d78c3e82e7318c62f405d82b21fa202dc8491a160184067805b0c4a2b1c190832320ce017447f817303ce20bc4238ae682e7016c42480cf06421d6416f405d9586016e02e88491a16016c0b987e1083601744248d0b00b605cc3f0844320ce07ac4248d0b06be016c02e817300c2033c27784b50f061d34663435f9092342c02e852f00b605cc22187e083d701744248d0b00b605cc3f0844306be01744248d0b00b605cc3f084070086018406790670dc213bc84a87d503d637221afc52f0b922124685804300ba14bc02d817300c21f842d6829511260a1c203804f019e1b8481990950272149c1cc83b306be324c676452f80ba21246858287019e0b7c2a18ac880bb2124067875900b912d64249067019e010c37088ff1f52242412a823d101624a448c871480bb419c2778849019e010c3708695206601bc05884b500ba3fb43738b050d5e10f42318617109e14bc39446e7909201747d784710dcd017625a884920ce13bc6858061019e010c370805d0f061d3466388ff04aa20a43f5885c8f072124067804310ae150e30a846280bb21246859067019e13bc25a82df0162017403080430dc242ec37384630a86185431d88ff0f06146c396880f101912d642480cf00861a5425a8faf20d211c423986e708c6185442b8c328dcf2124685805b00ba033c02186e10d2a40cc85d82df08c6185430b87830a3614bc3208240896b212483384ef1a16018406790950faa206c4248d0b00ba010c37082df019e40cc85d813904be118c30a878310450d7e6ee8d4b1bd6370425a835f0dce41c2484c22f1f5124166338177143123f629a8e1682eb05d40cc414b864203bc0a548fb807a1f5a132d0e704d2099444348f581de00b20f5c1eb0cf233822e5c6230c32172a46bc77f048522fe0fe8678916713f41ca415582aa114a201c44f0805222627e839a90df379470b83b118611d764448eb48b8f12f489444fd89fa1d72012cf930049149e27e85010b8d0f3632c908b0a4e3da212dc54b1582096a1e5c96510a5064e1e683cb0d7e064c585484da05211aa424c86f20e611cc23880470d2a40cc80c841b20f62134122846b10920b7c61948b1875e0e8462648ad96de1fb2455c26711f91e063c0824290df21bc819846b0486141481d486fa066090c119904d073240ea417c3dd07ae24c2394c7ed105e21bc43d8729128d2256268891e911b1744402488994623c12417c7ed105e21be133890710de241432389088c1b18347fa487985a60b2c44a4847908e2be2438c25f109521b681e90b8804b009431347ed8fda09a4458486386ae2444166887890bb2bf4663892885eb0bd450682828fbf08cc3ef44cd8b3e133241ac85d106a21ea42ec2d5216513ae23c847109d5216e2a68fb090af40cc370852090ab0a4412248538c4e44a468348519eba3262427d0330d2a14bc47f484d88864062425c2e71fe642e2424c695206633e429786210f05211e133884591f60b34437484390ea0b34486481784ce24220f6c81703d920f648d8307127920ee49e830b117120e66e48c790816374207fccf901fd20de46b830711e1174e2e988f509ae22ea27cc4f907a120d616b89468fab1f548744831a0621392417c7ed061625cc13289488fdb22c413288c68e5318cc394893e8fbf075c1f84595881a1652394c2d719ed0fae31983ea8ad33cc439440078ad2001a2a1c4710a85153e16b854e899f33e4267448399f2120a0f3c1e70fd9071e0dd87de834b06940e3482d86462bea00fc01f2225133674784cc905710543b2482990520eac7d548299cb60e7c7314827824a04e2395c72b0a19208e28d90b90481206e40d8dce90432f540fd8d02872f0e541cb847900360772177c24305de091240fc54d048518ae3158b708a433a3c290481d9f5a087a40dcdd70756372240cceb91daa0dc460a42398472090a3e1ce431cda0e9472c41ed8f8621da0f3c03f03ce07b453c481785a60b2c44747ed8fda00fa3f5c7eb1b91204645a830b125908ae256822a8ecf01442578766901b204440648139baa0de46e4477b8ef621fa408c30b060a2482407c23f195a07f40f28ccf06da35da406c8b3117d202e6568cd1073e333a404c153090d20160ce88038c5e2d52400c1570c8117de31785f71ec903de07b829e8ff71fec5f147ff860a266a320c0a10475169648a85a51f3219023fed037090d1fee7458d110bda39fa201d03708051fe60fd8d3a8fef234c291c3190a451fd6755837d1de11fce7008aa31fad1fc606681988b431684313405f837600fc02f901b16b91fbe3ca82c6865b07a46708b8903de332a0f4c32d03d207ec0fc8b9a8fdb2ad40f28a7e8fd733f40f28d5c8fd3028c1cb47e796ba07723f2c19d065d043e084810f00591f8e1ba8d148fc3011434a811683b706ec0ed87df807e3e423ecca3b0fb11f76319901e8fb711e47a947d995be41641b247d7866e3cca3eac2d305aa22820fbc48f03ed1f460ac84528f9b34445f182031d1503ce1908475005a) (q (ReplayFast.packedGroup 6 0x5a446741418cea04ec0a089ec8ff335046df8f09198a27a4774406786ee019c13586a70d0a06cc3b941d38342074c2278537091f2ea45ca8c0316fa27a460c444f972e30145a38baa83a705544ca8d3d0a6e123a0aac0531da2019e29b87f91a523b1c65589e91b61006e10d890f05ba0b6406582c9003606ac14280ef00ce090200dc46104360f8c88280b1019606ec0f1829f06060c6c1878155009e00745ae81d30036113c3cbc7c10f2e2ef44ca8cec8ca732040ae8653132a3392227c44708c20f8c0f1812512de113c4b9843d1fda125c5b685ff0eda16940d986830dfa3ca44804973827e029c1ea8445080e10847d7848b12e606cc34186fd12f224040818bc892f306cc34186fd14c21f4c4bc89011e0a3ca465f4979a0ce14dc1bb88c315ae2ddc4808f291da925ce5c987739a760ddc692444f889e10c43b9496fa0ce20a40d0850b0fa5068683381a08ee71dcc227496588c2032c1ea90671fda206c222832d0b4905560d5848703c23e3481b8f6f0a020552033c2f500ce121a4afc6790ca62af46a08d29172e014c6a447498e9214dc74c8bef13c634723a4cebb0e92347a4a8cf051c66304465f8d3b00660712493c61d047a3ec2490c3a5109d245e29b826a922b0ea4614490f8d36243a488ccb104d5243e10d82d9152e034467d80bb08f211aa486c4330ee9206e26e881b11bd242627e912c8cbf406c32f49019d9e303477d90bf1a6d07960f28b9c91eb02ec23544f988e213e2479cd0d0742344a3fecd2b1a2d0ac667c82b103aa1ff42b6480f8476203a455cde51d6a14dc75b4677915624722f0cbb50bc22142050c0a107ce140c33b436786ce0d940088f128ba7174c45a88e709a623923c7c191031e1e3a438d0f3199a21c2457cc911c7e102c72e48959de2301c76490bf1a6121664be88df216e26da24dc49b1d7d1e3e81b878e904706ac035802c90432aa4079448f891e125469d899518211fe66a18c1b217e3b6a3e9cc131a7a3b4c85f8f0287230e4457a47c98d763cea3c7c77514d21e3a2d0c745198110ee2d0843a81e73d8c07947c7847a0a623cac0ef05311c8e66d8cd3049233aa262c5ef1ef2086a15fc723057e0b0c2628cb28e4706bc3ca439d8e46090a051c0a3089a0e723d3ce6b17b20ddc728420b906e082a247cc151a7e431c783448d8926123c2468d428f2f1e9c678848d19dd1b8662b8f0307523b8a21cc4d108711a062438aac8c8324a4285892c8bdb08f455644c997422e1c66b8bc285eb066407782f48807248c4948403116911262e98779033a3d9436486bd206a3fe444a43ed87da1e5c3e384490fa50ece6f4867919e108de11b82408477208c5c741e983d21b84410420b8ff2304204fc23b0c82027c3e442018c4e132429941ff8bda37520f8c3b303e230241008b9083e3082c0ff8d3283df07bc340400983e200221bdc37b15650bd605082f4899b0b6c266483f85b2016a419d06710b11eb683387ac904b419c4194815a0ce20523e5d06710491d9e833883e8e73419c3e5471b80c21ce2076c02901d91a0629b87668b97172c340427f835e09fa180c1ab0e350aa618082a882a3054423984008c630c847e245a18c2a168229fc6310a7d21a6457830b10d123ae4ed830b11e52346221834a918f2dac641837718f91f86244827b000d11ee23d8039007a309a23dcc610076307a1ffcedd1a6236dc77a89e9196905461ff815108f513960e584e4892f1f8424b8d21091e3472461c8c711a223cc60588ea865b10cc218832c834b02340d2489b9bce19e4677489385ba049243cc30b11860f42438c9b509a626da42ec2dd00b513b60078267104912762768d3920520492213c49d03661a243938d19084e38c203dc03500f5215e0329096909f3a84771836f1d8507762ae81dc818f30dc3ec40659eaa0192062d0f7018a031c1b3406580ca44142378b0e90930c7c1de880c83cb07bc0f28b90832742e40c94845945242e232fccfb043503de07b8fbb0cbd20de10481fd172520a64e1826712bd208e10481fd171505760ae8bb29037255c53a89b48c0f3d541738606901f33946f382031765095e0dd803f035a095c0e5823111e91bbe3778ade89073a5c85f8bec88f710041ff847b0d2501967aa91050906019412e480b837600fa3ffcb8119d6381c1018bb88ff733b470a82031779173e2e7830b0ffd0f464e1830b11c9018e03183d08fd703bc88e465f8cbe0a7a2ccc979132216644ec45138a26144448047e9887204523f1c61308c51f8624b849d09263af23bcd04112911c5640687fa8c7b3c1475a84091df5168630d86210c461682280c501189517fe5688ed91d3a0ddc75e45e1868a399a2a1c5e10e2a150a2d8cde5177a0dc46f8447d88fa17fa2cac09f0c79150e2f0854286f70dec3f18b8a86f70db41bd8b8c876316c42478594855b1bd43bc83b11ccd06fe1b2836708f206fa0afc44106cd01c6038815f05591f5e16689888f5f37d48228ddf0f5e37b23d5c60f0f851e0e052887080e339140388bce8ef7390c61a83b11cd91ca64218c4310891c5611b83f08dcf0a6c52982a08dc307e41028b908d2b00441b545eb8bd61432312c8291c8e43ac71f459b8b361eac182889a8abb007400d44c390f21dea201c92d1f7a249a0e3c1c70fcd0b1688282c482b715740ad432d8806) (ReplayFast.packedGroup 6 0x110c16f407b9b8a2eb41018cde80cf2d7438e402b805602c418c81788057019c015824480cf02b4057802b00ce01ec63380190dd61e140578c67015a1bac16f829f048207ac15a8b0b08c2028203dc01905be09140578c67053e129c869827d0fc1019e015829f00ce155400c8faf048211c485681eb05bd019e14f8019017e1e4c4d48241048a0b7c0578fed21a609ec15982b5108a44a43c488210c3a3f04062402b80ce00ac00c82c904860c3c85c822106360c0c54b8fff20ce3cdc089847908e21f9c56e86930806112437040678d3600ae00c82df06360c3c1428303015e032c056802b094e019c1ea801920ce028c096807b0bc104b647f8c811035031e56f80c68147032c05382a300320b24833840708420fa481b814107fa0f8c3ec812d15ba203c15b8785014605745da8c931549057647f89210de904b6833815d11fe1fb413286770eda03f40cd812d12a1019e11e8cf9124e3ea47d882b905621222015c0ad015e006416f831b061e0a141818067005505063c483ed08e900ae00c802b00f72b7c09c80c6805700647d784770dd61e14238846f05460b2403d802b1f5e11dc0ac804f02821fec3cb4141a0ce23fc132814100f220dc6084141a0ce09943f6819b027e029c33b812d12a2046c07e8b76825b1de407bd00f223d00ae15190671ea61e240ee915301b630dc56e84030f8200ac3e9407ba0ce04e435d4067847a02b406580af00320b7c151831b061e0a141818cf9124e3ea47d886eb03aa0ae41588785090e12240ac80db1fda122c7d883c30a1e3d5412380a700ca10f4833806700f61f040b4840309a6068203dce1d1bfa320c67789e91b39019e8338067080609a44e089bb135e26f43ee899880cf01ec3fc844f0412019a03dc02b106e123c0fd87728057419c015887b128e22ec4a48647127d00ae29b895080330b7400c401b8f6a37a200cc01b10aa006403d802b0482419c811812c80f70064015824105b2050423c812c8033006c0658f19050e0b640158c6700920b2483380b1090e045c00c84cb04223eb4811849b027202c402482410a9a101c02780fb03c639a421e84c51552046403d8381154901ee09c84c50c0a126c2a680b107aa078c28b807b215a0b8455281b30d061aac07b9067118621a4475830b0a9e277207bc0f70a163c1c3cf87031df903de213881880f7419c3c9912911b2236c2cd850f1422153c33386690e761d5429f82711301006609c80b1009202b4120854d01963c6408b840718ce121c02781e30436208c83386ad1cd2125c302807b0032145c1e8895f0e91006600c85ff0dea2db42fa842680570a4400dc01b0b9203dc015824481ef006c01590670482408c07b812da03602bc6338f5908c6035c8568613208e136207bc01b20ce408c09c8c4b019600ac7d682412152319c16c829f01de121c141879305ea04b407b8444846b090c83382ef046a08bc893852d10a5074e316905280570c6c015413981820f8c06b402b80360b7401590672046044e068869b11e900ae11e8319078e006c78e901b20ce0b748118fad05b20c0c10884cb0592035c50a912d0fe600ac09c8fa920ce044c4148859226216840e985731889044e8338457165a2ca43db824907fd00ae09c849b03c610e40158e97154a044c5f6443983c6419c1bd81b30d061a5c347843908af0f5c1ee8985139616cc451443983c62cb459487b704921cf42838ec0878f006c16e82d906060844164830f063208f4065825d015a02bc22b906720460f8c62583d51f5a42a48898461088a10ac2b68c8110360f5483384390b6210bc1e344399346275c4ea88f1087244821e3caa50f0a04fc24d80a720ce16c431783c709920944477456d888a1184833902307c6312c0658fad093642a4092832d12ca16941dc8aa51a9e132626581e320ce132422885cd0ada06744028fc70a16261a2b6c8cd0b66219a264c4cb0f1217a406d801d0c4e38042c6876b0502420a22bd06720460f8c62580cb04ba0f547d6849b014e42a488984cb03c610f42108f79206e121c202804f00da063422b85cd09921ebc32944c983c61324552802b13062fb2264d067099215b4591819d0da2200c33a850b223e166436c89a48adb419c4618267119223042d988608993419c2648267139a264c60589da8993222c4a985b312e90f868488f1084ff14f447e41419eb2197a00dc14100363d6413f43818cf226545f6427f850a0b641208f1d01b2086c7f2865f00be09fc23c90ac83a7228479388e68343239c4df83e1138905a647289bd07c2270a0aecc81092e01ea0aac98713a616cc4524141853e006c7ac821b0dde006c0dd81ab1e3a406c7f282dd05b2078c32f80d708de13643cd830321c2125c50d81a1112a050429d87d28283320403d41338b6e10f4348407b976a226c0ae8ab10cf242fc6ee402b880e19e4552401b85ba0b6448780cb043606ec0d581e3059202c41f191050036091c0e5848701b640dc077829f060608f44938fb10c420f0c2b684890916129c1a18fed080e0f5421e802b09921f04676899500a637c2015c0a703a601ec015844f091e245c35286a70d2e1a145ab81b3066a12b43b48b8480f7019c3fc8773036600d434586870caa1aa413581550a7201ec0cf832b0d9a1b4433286ed0cea0e0419a8545028206140998121023e))) (q (ReplayFast.packedGroup 6 0x10a4077829e863f00a406c42ff967e0e9a17ec1bd1f610b3e633859f05fa432c7c081d10b0215e42f24197845e098412e81cb0c3a41b440482fe81db20bc86640e39782386c70f8e1107623212051c0a305ae0b3c44740a38fae229a036c4990926386a01fc6890e4e1002006c00d007e41cc5a5800d00da00fc84d8471213a0f8c1ca80cf164a0ea4523403f8146003401f81bb032e086c25186c08147016c1918ac3003a01b400681970642035c3c68fad08860f8c05180ed02661e9a036c00d00da016c7f6878c80db01b4006803f0376406410d406d9e7a003603680a7001901b6583831f06464194071400d80da0032232c55f14bd01fe217807e889318d43f2443ba0ce21ea21cd06709de00aa20fc77912590fbe70e85531b890f8606080d687a712543958576866b0cd42ef43cb85b6147a1a8c35108de42321c9cc57075e013c77881c31da10d6624c84b281d3039c691404f9a7612640d18ee307520e9427a83371d6a315c0258fed0d5a101c2098419169e32fc77d8f05007a1c641e385510d060e4c33f86fd0c860fdc027842306b20f8476840e781d2039a1e3c46507f10ef603687a48723115c659409f8afe027a160c2c10721042619c8108874f124479141dd833e0772033c62300cd0dd60cb8908864b01b426042a58c760f4a14dcc670a850a360d68800804b06b43ef401d9f2a419c47f829b10520a3400e895d05ae3ff40cf80251ff63d942d98f770d9a3fbc3a882a5064a0b6410f84cb087a2fd44ac4325910225fa152d067051a3ddc7f7806f0f7e10f44ac429ba1da161c83388ff0562007414d82950b0a06dc2628806836f419c0db429ba0ce0a341588ffb1fde0404844831b19360c9464a828922aa212c120409f85ba0c6c1414025a0ce21e4414401d813e16fc14d9067013e00a409c88ff09c613842768217037600fc15280af015a0dd480d84410722078400e85bb031a02b405780b10c7e419c221802501d61e3c18786a10f110e462cf84fa86eb06ec01f8cfb16ba1332152c1bb007e00a409c863f01a22a5c05d8cfb0b3e00942218f3d20750a6e2e4809fa0ce23fc16e809e851b220c133889e813f110431f906711fe087c04282190f22419c47f8087010a18fc276823908f207447a181bb007e0914121830f013d08e62cb81e1099a02b411c42138426394c1ba8bda84270dcc1bf8bd083eb00a415241b7a1ea087a0d4c035007a2de20cac1e300b50646020849303fa06dc8028f2282ef080c4f14151885610ea08bceb718260dc47694109835229ea04dcfaf176901b654786ad160e07d401f81bb032a0c7c0cb86190092026c63383bd022e05dc16e885d08821724221819104263d440848463107a0a341e5815109020274625802d078201b2146cb07007e3dcc1d3863c84271ab4583809b022e05dc42e85c903220b740fa82131091064601f8a0b074e2bfa0bbc31f0646419c08b832105be00fc0dd89e70436408c856809b0481045e04d80a70d5a0a340fa829a813705dc05386ad051a2c1c0fa803f03760c8402483bd166a1a0c355809b022e110c1488aed0e9a132410c4117809205dc3568e69007e06ec0c883210aea0a442628217027207b43d5409b807e101c2b5811705220e4406d809b1c6a17545a2409b808200fc204809b15a90ef60f1805b077907d624d844901da160c14a83c70c460fbc14b81f5007e0c7c058880d091e107c54087330872282a224c297078e126c14a81f5063e2bbc57080b1101a107c2c38b07091e11241be8a06878f126c2df83c6893700fc0dd849b052a1326014821689370a5424d44c58052123a24dccf5007d125e249872f0dc9122601484890fe1123e06484b50913202c152447d8836406222bc0bf01ad113e06286be889300fc53f8a0708732a143a544278032087a0e7c0ef0a5e073c15d8096882f04c42ca44038c961d4a200c55113c10a0e141871e841b01e40cf863509aa08340ee43ff853e161426743fd890e013c4ca408184060edc09b808087db128455043e98b8213ba1e5c41708010f1e83384ee81033d0404043b38066080c4ef43a7893e0df43a540958926080c0b1837701290e062f78f2f10ad0c76107805a85eb319c3fb428398ce18dc27084e308f9073e01681cf050509ce2d4878704e506e60dc8df507650bbe251851c856f0d2c1a6846f0d2908d62c38234856b24340cc42b1863a02c412242a58432016a073c0e70f0909f638985fc846b15fc222421583c6016c2fd42138c32187c30042098672175a0f5c52b1e2e0b9c13041e583ca314a0eec26905a60cba0d0c19f0b1e0b5c4fa417982422d920aec2d70fd10506042805a825b016c06c40d780b6035a076c3210e99038e1d380e3147d026e15281c4805300a41f19087019e1dfc44c80298052026c1214029815a016c10a9067005210a40d79113088616fc482829c8053016c10a82130192052c01480a70136021404381e320ce421c07684630c26185c31f86b320463d4c7b48aa320ce1f0c55287a90d3e0f747558b350d061a3c8978ecd1b761ee436385068137427402d812d019206b404d823d042a3c643ca412d80b606b404d80230426413452d8f670d4604b4270863f0b76091411a83ca825b419c8118f6711ea035204dc08709b210a404d80d482270eac1d28ec080c7425c03181e08147) (q (ReplayFast.packedGroup 6 0xbd403e832b07ca28ac1538f3d203228bc52689f302c61a0c32286fd02ce28f41a6834b002211bc1b583f9085e2912153c2f5065601f415382f506560f945158b5108b60d72195c07d065601f47d68fed08260d7c59e8b51221e1c1434683df16910d7e1f28a6d00fa3fb41af80cf067d0d7e03e8b5108b60d7c50943e58d5a01f2138c45f08ba1bea03ec3e5161201bc19f82f516a22d3403e840904e2292459e80490196103a03ec037067e2d441dc83a501962c9c0348b1906e2014c79c807c881f234c73443ff8b9217921f3c43d127d0f9619f83cb8772033c50e43b985ea29221afc3c713f50d761e38a2e8657101c7f642f5867e0bd459380a707c6207a17ac3a916990b2e22f845d16a50a9e2098a4484e3103c536425986de423a029c45f08ba014c1b8835c832314dc0c8425780b608e618c82f4841b419c16982cb112107b65b38183090d05760278ef6801f2144123800e8147003c4ab800f0146419c4288239110a25a40f6896b09a60f740ae41ed801e028c8338851047222141698969022a1b34332819f12ae01e4106813d09ca06ec08c83cb129d003e051800f0042024e8a18093154e23e418d80bf00b6234c34d863b011612d42ad855d090e03bc14c829f03bf16142bf802505bd008611c80a3001e008402d80bf11a60c0c264835e8043016c7ac83d5017e234c83381ed04c2077c28788df11da219c134802083db1a6c7f681390a9a08f428b41dfa0ce02fc02d82570d3602bc05680a704ba077c0f6847503aa05640cc41ed833a419c0f6882d027e05bc2ec86cb207e3d944ea41df817e0984294825d00b6019434d80af015a234c2ae81df090e13342a9904e84af016c11783e7061e097413c81ed0f9a112c71c42398146419c481893910ee02fc31a819f00b6234c45c823902721a6c49780a704ae24f42858fbd0ec624dc301891a84af016c05f88d30d363fb411c81390636450c2a68516847322e441d830511f2246a0a9c51107b63f42051c15301460c0c0cb80bf1f2a0d7c1228093015a02bc0e680eb0642084421341cd8b0a15ec267418f817e44a4259825c8147054c05f8f950146450c049831b154e0914057863b096a095c2ad83fe8147054c0078f9509820964833818f02aa028c0e688a910ce225c285888c839b067c81f86cd0d961d4439a81cd047209c44bb8e49131508e626e899707ca26e20e6c9a11c92275a0c7c0bf05ba12441198495096603bc2a181cd2251054e833800f110a25a431a8153031e0a9c31f82dd0882087c10c896700de021404381210f222b8c166894f03a208e2153d067054e063c0a983031f2a0b744628245043e1314185843507710a9e2f4832b031e0c2c153432b910a067c83389691f661b3c39d895707ba0cac63f851112c20f8c704432b831e419c4b4850b054f027c4b641b7a0c600cc29a418f836e25ac833896912ae1344442818f02ba04940a982a71dee142c35783b8854f419c4b4895709a222140ae815308c20a9c285804f07720cac2c6900b06060a02195c53f0bb61702153d06712d2255c11bc4d11e0506de4b5906712d2255c268818f02a60f8c778418f92ae419c1ee896882a700a4265906712d218d4442819f001e06dc16482dd05b200644b5894f0ade128414482930b6a1d5c369811506563e5412288c518d202b4057830b077215ec2d78237031a063c0a98548836f00a415382b10636027c12280af01d616140db42a7805204e4442896d0bfa0b344a782c5110a25b42fe82d712d6255c014813912c20b344a7844112ce0d5c83389690c6a067c7ca82cf118a255428582a7026e2ff22fed06712d200a409c89610a22132c31a8f95118a0f6428586b1164517a67ca88c48bcb419c014801909dd096605f81c905b22f74894825d0052096229ac1670873014c32b40959b96375c6e78baf1baa338429a8094801b003421c40e7801a039a2f0c00d1b5d105e0068416839f00340e74427801a109a2cac00d0b2900660068018896b003425a402b801a00aa100c00d04010cb6006832c8bbf00343f541c7801a071a2aec00d0ab9175e006888881df00340774527801a149a2eac00d0ee905d6006817489fb003427e45c1801a22ca2dbc00d0fe1168600687088ab700342ad459b801a1e722cbc00d0f0915e6006878a8aef00345ae4575801a1c6a2b6c00d142915ae00690fa812f003404b4565801a40922b1c00d149d155600685648aa7003481b454f801a3e5a2a1c00d1e3114fe0068626833300340cc452f801a1dda109c2130ec10ad600682b48a57003431c85db149d141e7c584ed801a29a42b14177918e317463e8c8316d601b40bb4377a0ae1ae438686691fb60ddc7e144e5833e403226ac269102d100e1de805a81d3003407440238026008c20144c9845e0902260c30f032d12ce833852b09fe09640148218893715ec2c283f0832f02fc67c8196892b08c467c84290d36096405784028923003405f825d03963ec4292852919f2165c12189a9015e121c28a8742839b07343a7414b817e33e480e81c9029608c4894842904b110d618d90988807139400343e7861e100a190c00d18ce0ef40648320859f0b7418782ce80d300341e183c1037e1404034843508c20f9a0dfc3c1037d123e0f1805b15b9002634b868f00110e9e1b889e28647128c7d782448643) (ReplayFast.packedGroup 6 0x186055847502e901462218fec808f013c7814031996a397c7758c071de20ec477a400b8266002c7f6843d05da04e2005c03100160ed462c8d3d1e0e3bf41ad8551080e106c16a8cc11e060384023842307ee1c1434681630d3a0654609404781c20ce469e803b034617bc1768d9315ba304c028869d0d061bf40d3864307f236f4046844705ce3b92018c42f08260ada005c3b501a600c4839901908fa01841a882ed08de11c423b840706d2108c21b843f02de011c0d481c300fa0ea4165800b195e00f41ac41a9806211f480c806120e611dc1da80d306a20bb4238846f06d210dc21f804702de108c203847b1a623bd462883a90aa20d640fe404780b6018402380cf0ada1f1478b8f69024a38120b7c03120320d4406982f1019e07aa018c0d300623fb41ad834b08de0d34008836b085e0bc2018c3b502de34fc069816f059613d416a8d3b082634dc2a8840719da14dc0188d110bea0f4a018c16f19da2e4c16a8d3b00620ed411e842719ba19340f78cd482df0ed406984070826106c16a803102de0f8c099416f9dd63ebc24580a706aa06a47788c071dea32d410181b50766154407089ed0d061a242fa908303361bf439383f907ee10040a29063212605ba018c41301a600c4178cc551dd60ea40e18ee080630ed41aa82d50726123420d8031080e034c19c843d0bde2b7417883a90596068c53886830d161a3432e82f5095e0bec0e18c071dea32d4796805101c22a3217dc1a3067232bc6008ee707661544284867c85eb36140e18d7a85e30ce40188c5116c6308462d8c29185a070c0b180e103460f1c028905b18990b2e69881c31a5907f600583f70386038465a407d9852308462d80e1007a01f2069c1fd05960f5421e81330182034c176d07308de422a0fec2cb1f5e11bc21e8133211604e2095c2cb05aa104c1ea83b5025607ac69b83d50a8e383429d8efb181a07f41bf8427125107ae7d7846f159e11dc238804b0826018402d908b150610fc064856d013205643e281eb1ed2425c24e8e0c82570b2c209812a85ab128c25d834f00a6004421f907e85973fb41a5834d06b611bc008836b085e04ae1d78c54824f04ac0938680856b35847368d0521922f620c9c6bf0325060e162818281eb050c07a86c305d90a9e0fe84930ae10a3e6848d010752308a138c537009d096613582470039052683383ec81670c640a48161016613ea127c2d505ae21fa0f6c9ff0e6d041680b8104803f419c12783e3096e419c147801f220a0d9458e80290043006410b401f851e0ffc14789f104b202bc06580b120ce007c27785e30042110c220800f0bc217542d2401f851e419c014801f04b202b405780cb07c612dc10b81ed039609c428a80e7053907b612c80af20ce0f8c058828f015a00a410b84ff0482007c06584b714d23efc18081ed08860bc42f0829c8043096405780cb01620a3c1f1906709de1f2422182470bc23204010425987c612dc014906704b10a3e83383be84e3419c24382598d363f9c296424f929a128c46841d583aa1332113c53f0a66175a01ac035218908766d68da9081a31d20f8ccf107563392002c005049d062e002906e82cf00143904105800a19ea07ac005031503c6002864e811f001433640819c2e37941d58e0480fb15441ac83f680173b9c77090a5195d0016005800500fa01fe25084bb0b7e014e83384e6800b001458c400b800a2c64078834100fe059c1b0837d062a023c198806f020a07c403e800b0612119404083868017014c1c3800b166a428c15340f196922a4417a808f00fe01bc22f837d040603c459383a5169903c61e09125043a248a047c2f5169201f414a85c300fe023c59e805314d9023e07a807c80ff089c03f8a1d00fa023c078828f0612170c07ac415085e1112078c3b9000a033c17d408f800a2c641dc807d00c20a3c18a8d0b052a083c1c38385067a0cac851808e80ff0ee403f8a09019e0cc203fca1d04b2089c002807d051e0bec18a8271070e0edc34186fd06560c2420a842f00fe196407880f50ad909c61dc805b00fa107448284c501560ef212cc3b90682033c5104227877201f4113907b019e0d82113c3b900fa41a4507405388161b6c1994005867e001417a83710795001602980051679014e0b38b09067e0ee40678227143a00dc21c8052844f01f420a822704b209c43b2845f08b6078c15a8fa309de14ac1c789ac856b09645108a9503f62b12138c07d0b8616fc578827114421ba434682b5040a2b1215acb351529096612c833f051f033c1dc4259943a0964374868d07bd089e113807d09422d22113c2590dd21a34147822715310a3e12c86e90d1a0e94147822715110a3e03e8471082a157c19f83b91ea6312c22683c5056900161dc800500961bc403e400596120014205828f06ba0a9a005c00b00f90a3e536807d051e2b62005c28f0675001600286d70dbe191434682ca800b01f422f845b08ba0d7488482a707ea0fcc002800b08ce11a41a3836306e21ba4346835f13ee0a3c502435f94da01f402d828f03c62cd453e435d8e0a1bfc34686e30597096416580290772033c1a042cb8596014c4fe835d14420dbc138435d80fa12842df851d144a27ec0f1804121850cae205910885eb059c5844271a11e09c451042a78ab203941fd4167876a01f622f845b16a2)))) (q (q (ReplayFast.packedGroup 6 0x425402d820f0192419c24981e3008602b404987bb0f6e14dc30486830d0e002435487310e4a245c0d6823d048e10ac3968199051a055c27985eb11b10136265802b005e016c067804503c6024c3dd804d0d061822049c37906e63a441d08e9a809b02b406784cb212a012410780850192419c24981e300de1eec52c87b70a6e002439281ad02d208f42438ca50e5a036c01e82a70b5a111419084070d5e0c9c19488eb0ade2d6c841404580b6132c015802f019e012410780850192010c1e6860b008a04bc04b80f2808b016c265802b005e033c024804d1ed23cc45418085041e032413180cf079a419c24981e3008602b42438569077a154c0cc8f490482445434186850c9201140498e051bbe0e846f4409385260c0c25484cb03c62b3426d85ad087a16940aa40458d2e0de470280450f6e0e940048db2809b016c265802b005e033c02480850192033c1078263079a11044134049810a331c10c83cd220a3da478b80991f4d01166c48dbb0ede3b7a017c02b00b600bc02280490cd6016c015802f008a012406781e3073e18941078d6d095e125a024c0cf00de381458a80cf041e00747d48023047a3a22022c02f019e3b7c017805b005601141078e5a808b016c04280c903c637fc29e801d048e098c7528d7f05fe3b1a017c0cf019200ac02d802f008a18941d590bd041e00747d48023047a39d2022c0851cae3a7c702820f032200741318112805f033c02d8085019200ac1d08e050a6e18941d287cb090e083c2a9854301de359c7548c9f1c4e12bc01e83ac80230124008804d10dd005e162874c8023052c00880170026043c0868045009a012401780fb20ce0914556828b052e02a40f18a55012635c427740a9848a0c3c1818aad20ce1a6c00e815b0fda19dc00782650336050c0688345016a05b475c86730cde1c1c0788411067215440548e21026a2f12054c11f0236071408e80a91849056e10b821f097a07846b8805308d5024e0f180928297012442a409382b6295201dc22f003900e601c803d0076308201ccc2900723192045c0cd03ea03bc86a84890576168203ac0750046022a03ad067116a01d41f4814b091d01d603a83030f42090411785cf00f744ec0494075a0ce239445a826900b601d454f87b280eb419c03a8a9f05be232c83388e50c6a219445a81dd0d9a1adc164848f0376415c22088e080eb419c47288b504d2016c43282a305220a1418d82db11d2239c2f285d30c2201ec5df83ef190615cc03a8f608297419c47288b504d2052c1818241045e173c2bd81de8297016c833814b03ae13a414987b28297170c16f408b8116052c11e8fa90422083c14984268297052c107869a8297022c05f82c920ce2394741903f0d921af431a825d22520884117850f11aa3f344718293054a23a416e818b05b2239c2c888ca8117052c0cb88d520ce2394741903f0d921af412280ad048208847e688e3011623a428585d10bee15bc1908018804702fc18181970b9e0b7455381cd048a17940118321084d052e43282c9059a052c4654175a0ce2be4423890b0a26210c1ea874d0592110431f8175098618b428585410e7e1bdc431872882eb08d413e4127824e147a0b7c59f0a4105a62a18325085203420b1c4fd0a9e0e620acc85d107e16aa099c3d5006500fe01f869c81c707942e482ee81af10a406480ee81a733846e488390cf1030e004868280a711e423880528157171c029404ba0ce012a046c56300a5012e251834b0886012a03ec5c50b76089a030c6330c5e2772025c04b09463c440098fad0b92014c87f84b720ce44a419182431a0e11842b5404b894641cc87c4033a0ce012c015800b087a110c03084630d5e18a430b8ac711ba023403e89af1382227c4dd83d11d060b5c19781a10242163c571828116221b24037803303ee19c486f8f4b12b501f61ec89b3135622744d8875b061604842c7819b05ae1b345718281162211b438581b68097012c030c41b00560602025c04b00560c7a025c4130056002c025906100fa018440f407d8fc61142030c1930485012e20c843d088643b42a3802b0096413404a404b8056002c00e8607018622c402583a31dc63b0c1158d2c80973164015c00b014e012c7d686f1005611f480c8faf082611c423b80b100c2419c02d80cf010a1f4403e84630d5e185c05580d3003a290c7d8823d0641034e0b4827f1c2902ae01580cf2032002c02584131f5e11c423b80b100c22aec7d686f108fa01f4357843d00a2419c04ac8dd011b0f741eb89c91396228c32389cc80fb05747758ec91dba3bcc6988ef5196a154425688fa80c33d4c02d80cf00fa02140ac402b9f5a012c37884270056014400580ab00c23c7406b808d057e1d32046c213003a0252030c0ab011a00ac7d685fb00961bc421380510272419c00586ad1f5e3fb4065847108ee104c1508c4b00c239b406987a7125101862fd842720ce012c053874d106a0a74030827901a6038c13284d50fda074c33b40d38a16107c02740ab8056012c37881390d5a3ebc7f684710826312c0558451054202fc02580b1015a08f47d88fa90f260a742ae85148157249c150408d80961bc4876407d88aa114c30e809d158e183a015c04b0de20064028802b1e3a0b7c06b804b1f5e118c23784770c2a0e443f7402b80961bc47d686ad0055) (q (ReplayFast.packedGroup 6 0x11c4839803108c22e0c022848508e211e483386b50151030e833844309de0ed4015800b00b60364833805b07c62e0c022803f072a0a94054c0a90faa20d4127850b046d02a63d382b4807f01148338047007e0b5c728828f217e2f6204bc34d002a0d2c239835b005611047c58088812705fc38a40918c76118c02d84430b0e44ec148800c810709a41338045098225d203dcb2306164042036d067087622ec7bb894880cf0b6c0984063895a12bc6ba4007805a072c003406185220a4c210405980ce0162001c00300b5010631a8060806b010401a405d835e073a02cc25b038d0126196852e808b419c02c8049008a0c6c833894700b2099c4838049008a1f3c03d405980da018c02c892b00ba24ec1a28e7921121812036c063056222f402c83052012247a031d06704ae011202cd06700b2251c181831b129621f40cf850b0c1a437202ec92b0d5e419c4a382b1117a3ed436886f70cea21ac02c83e3087a24cc4a0851114ca0d5c0a981871efe0eea02cd067128e0f5449583db07c224ca02ac38d0b4e168c1544049928e099c483805b0f61011643e88bd1296251c495830b07ba142c53a8907008a0f8c22b40459256251c1ee830b0a1629d448380bf0c5e067c4998fbd128a016c06880a70ec6180c48f403f90f621f4268887280230a8400880ea806738140199018807b016c00082c9005217c401f803d015a0ef201fc2c9005217c404280c901de121a01ec0ad00020b243e3805b00020b2401485f1008600f423a82c30c2a3d0a01ec0cf00b60004164802f005208641c08abb007a010c2f8808520ce078c0f0846f08f212a47888151007e2b6c18d81b30d0a192402a80590b5a011426f8048808b024c0224059812a1ea202ac1e31c0a057400e87bb0a6e42bc26d403f85920a6201ec001019e032401e8cbb04c100f616487c6805f010c04e80290192021406780030be2086401683bd005e0b9c2a680990aca04a4227402f870200bc0de8260805f00bc23c8481060213e402e402f805a0e643e28ac70ca20702000c05b008600bc04e80c9010a033c031820f04be000c04c8241007a0a44000403d813a154c243847f090a11dc1cd83991e2211340cc8083158e224c0404003835e035a000c02f013a016c031820f04be033c01481e3013209040008e0500da000c01f8c731b3e365c6cd803d14de0eac17186830152034c6cc403f80da010c01f8d5518d6351c6a8803d14de0b8c3418d4d0dfa0eac04b910b1a9500fe03684af00aa29bc01f86831b86371c10483ab1c6a41a46e04055990a0eac0158c7a807f12bc04e81a314de1a0c37e803f1c220ce42ac867f09e60e6c2238103080e102c80c8de8807f29bc34184af034613dc1d5802b1bc60ce4850400380da068c70d8d9d1aa637147078c8320d613dc2ac8683066a1bf46f98097080e40648784001805e027402d8063041e097c04c8241060600a483381e300de007401f83dd0006000471b8c8b1ab6369424c8a6f04922442000c3dd06f20154000802b1b4101560158d56800700bc02d809d00c6083c12f801d007e0f7404c8241060600a483381e3034601bc04880c309260dcc1bc800101be0ce407285590006092c02a803d14de1a0c355827504ee088c11281090cfe048c02c84ab0d720aba02ac02b18d9000e13586a50d4e1a5c34281b514de000c6384001895e09240b88887000201540f982a681bf35cc6c6812b1ad1030e04e825f003a0f740618f011b1612641248b588187027412f801d01862cd41b683ab068a1a0c76b80d38dfa025a061c01d07ba030c0158ca2818700f40d886870d5209ac124802b1ad50246017805b013a018c107825f007e026401480911b7e0eac0158daa812300bc02d809d00c6083c12f801d0482078c1b983790122030c0158c748187124c03780df14de1a0c35586fd04ea02a44f6865b20fa06745f940a9880e4064149821c812300ac6d4403f805e0274067805b00c6083c12f809904820c0c01481e3015200fc6dd8db91a8a31dc6da84990a6e12bc01e8a6f054e1a0c3558275005616cc84f8da6807f00bc01480cf00b60274031820f04be0264054801d03c6068c037803f1dda361c77b8cb714ba0ce40708559093213dc01e8a6f01221a0c34382ab0d2e1bf419a867f0d5208a476584b104d60ba404b85390706059a01fc02f0052033c02d809d00c6083c12f8099015209040f18493036600bc067805b00c6083c341803f19720024637403f8d0e1aa4249802f00b60274031820f04be007406781e301861b1c777826b09a200fc1498ef88187037c34387310d521a0c37e86ab0a6e13dc00489170a1a360c126862f0aae156413a826f20fa164c20390191acd02a66448e2d1ab238bc6d1803d01861b5204cc23d1095025e83e81030846111c3ed908a80c7033c04280c9005202740f180430be2086401680d7077a06ec06d8553012e00ac0318e611c7e22bc72e8e23192a444453786830dfa41f445f868b0cba1aac01e909f020e09d40cd837680c732548888a6f0d0e1aa404c8cc707ba17bc2639105079209ac797824700c5026664a911114de1a1c35482590a7a391454d8678812f078c702802b1026034a017c02b005e033c0148048809b3ea400e404982ba01160278ee9073e3aea017c05b099600ac01780cf0092011402680cf0996) (ReplayFast.packedGroup 6 0x23c0348070811f419c41a850b04820c6c26a408d9c3639c400e874d058a1bd2045c0af015a0f8c02e839908e23c4400b9067000e13bc01a808b011a023c00887d51bad023e00e826909a20112046d067000e13bc10a80548117001c833801709de0f8c01a808b003a14dc02a84d712e1022e1cc84711e2200443ea8dd280bb00ac833800709de0f8c01a805d0f861d343ea8835058a09c437a405da0ce13bc00887d51b99005e1f183c310b500465da80171fd1001e01a80070032001410d83e320ce001c01a8019052609042a682dd220a41a400280b1019600443c981cd0a2e008c46d842d11b10046834803508b2007455286f5009e213c1d28482800f00d440e8e0b015e02b405880cb07c6419c230821f042e007c00291050022110c854805318960174073810d000e060c3e1869f0f5207b413385b08107142c08b405d85420a74187805c802303a4008829d061e155402e407f8d5a3aaa03cc1fb1c09018e0f18eab032a1ffc07181e88013002435240018592000202bc0b1005202142f8803c8083242c1fe827b183900860148005004100e629b889e806b226401c80350d5a0f8c2a682e48073033402d808707c601e42a68461035a0104042802920ce154c214859508663cac01c84051a3613b201cc1ad0ebe186c30e85030ace012420984a707e207441004035819e06b402d8085010e05341f1854d019a1f4401c843d006a03bc86a808b0b420acc2db40358082033c02d808707c6153401c84211e2206b404287d1010600d47b682f3053d00e61a6903a806b0f8c02d808708c20104833843d08423c442378473011a0c7416c81590a7e1aec12381ad00b6021c0428417005a036c06780cd07c601e42a681e3005200e48808047006a09ac3538685036234b448a8d3c806b018c03f85371da63b9462c805700690236020829c8107033c403407f9b2614dc6c840798e1e15d2020d07b019e0f8c46b4035866e0692002c5bf094201fc0a4847f097a00a403c82950512001418f8f1d20362aa4357882b01f2121a002c5bf20ce13bc03c82d905120a54164808f03c6052425b84a1015600a423f8053097a12e403f83b509960f5412280af047209040b08783215a454c170831708c220ac2c5808d0142054420385cd0b2e04640dc8aa50a2e455400e803503621a2c34486870cba1b1435480dd000a0c3446181070a161e8a002c165022e010418580050b3209ac05b89cc800b01042988267010600144a940798b7e01e2047c5bf052601e683384a1005243e203bc07900ee084418d8283048a09040298189215901e683380770422072447c807921520c6c3734079813e01de83390ef09dd01ce05a807903c6023c4ea862f114a067c05989b510823e5416e88ed06162c8c36686d10cca19d482e80b9139e04847e18b1100ee01cc07e85451a0902e622080b5888a02d403c80b3011e275416c8f951e5e3124476826d133e13c459140b580f2023c4ea8f9511da0c2c0aa4079811e275431788a5033e02cc4da80a3001e015419780790d9a1b2433287510d7a05e44e780b513a621c4821813d0d3216e44c38119030a06ec2c6851b186e267c13680c2816b26d404789d50166003c02a88a5033e18bc19786cd0cca05e406f40b38592023c45282d305ae1dc402a89d3016a02cc47640b593aa22940cf830b016a0b3c4cf40b593aa17444528441139e04842cf8a3501461d9c07080b501722d9c4e38487209903860a180f51e8e0412047c9b5056223b4452819f0146039435783e3138e02e407589cf0242454460586f9130e038404740eb814602e428c863b154e22940cf80eb13a2176c29f84310b523c6c1a48987027e0e22075c0a30172146455388a5033e05141c586f30e02267c08f81210bba261c31889ce81cb0f5435740e1827e050c5d2899e81bf11044e740b38ece1dc445282d305ae01544e9859f0165034e10587fa8153118402440a588b2312c437406d814a1414426405580da0154189893880db252403688bb00aa24e421d80a9008a24a432383e680db1ce402a89390162042c02d8a9711a605ec08884d880ab01b448980a9008a015415889490ae610ec39c80d3123a3a9c188814f04f2184c30e85e705f2250c1f5893f0a460bda069c0a9008a015415889490ae610ec41a819f0ba20c1c315406d8152011402a82b1129215cc21d8633106a067c2c88a4b045a03ec183817d1239015621d80a9008a18cc41a88bb00da040431d85f9097e24741818aa70bba14fc02a89131f4a42c2061c30705d502a6054844308821d6402d893f127224a421d83e312620d5c1a280c315f20b145fc8e97026e1ab465340c39ca20d9c72140a980b60b2421d819f0272110449f80a9125210ec090893101da3e5445d81010276198433182d10bb202d40c3816b014e0342054c4431271025e84a8a1b00b6025c2f8808504a608fc0f3803d8192121c2a9803c812f286c42e8a1b047e02a435f80968153286c02d8125158e08fc04bc2c9073a00fe0588000806300ac00580311e7a0d2c1a6901908e2004c79b82150732025c01f40318d5a0ed483381330826110c27780a901861df401840c3a0ce110c2778215015200ac02d869b03b211841f19067088613bc35683b5001600fc1cb829d057a0aec0b140a9a0ce110c277841302661ab41da800b0186))) (q (ReplayFast.packedGroup 6 0xd1489d800e8013007448c89e51021000600380011d56002400b90190826001c7559073094a122c80c8407210e002c779800700c601fc23d8d31036a1a0c0d18eeb1de23bd4764833913be154425687468013001c00a80018686005c00d804300b603240a080ad000200240d5820f005a154c01740098686065400d8001015a000c0038e0500b600a412f809904320b2401f8d3319a61c8c66d8d350012245a000c0070162016c014801f0ffa000410c401f8162050400381ab007a1ff200dc3430f0100663cc85ee802f001c603401580563aaa009c0071a620e9c7644011800e3812006c037068d001e0068007006a00440688e0b0176004c00f801509c61384025807d2075005601a800700260344029912d0029004e01a80170023001c1f19067002213bc025863f003216ec220801320750066833801109de00d4003863f0b3e00641ba80d0803300440038015809640ea008c00d00620054008800d000e0f8c01a80190e9a0b1415640198022001c01a82ad0882001c0df903a802b003400380310ef5004600a801b006a001c008801d0032014c068912d0be5006e00c8015001a001c01a821f0faa1dea00cc00d006200d40258017801a087a00ac5ad00220074006800707c600d406880bd02be00546178ce1175e372c02581fe802b001c1f1803501a202f4556863f00220074006881f0be6012c1da8791043e147c485400d800e00d40068c970031004e2e084fd073204c42a7400d801a18fc008800707c6419c2208443002e0d2c1ad834d08e2004c00a83990a0e022200bc00d0b7a110431f800707c640ec29385c10732019c2a7400d801a001c122400d85220a4c0064011800e00d434d40078056001c00b80af015a419c07f8011019600d4012859708ea1bac31f801b007617b401391291fa615dc2ef83250b860a7a013c0250b2e001c00b8035007617b400d8011004e02bc83380ff015a1bac23a88f70c7e16b41f185690af2123c0a3829b0e2e024a01dc01b0022001c00b80af20ce03fc05680250b2e1bac0588fb10482007413287ed05222dbc01cc443001d006e0038017015e419c07f8011015a00942cb86eb0c7e0f8c2b48027006a18745538059091e015401c8fa90036013201cc00720ce009c00b80af01fe004405680250b2e1bac31f861d00b2123c02a8aa707c615a401a8039007608bc00d4039804a165c0038017006a17b401380af20ce03fc00880ad0dd618fc30e8059091e2a9c2d683e30ad2024a012c0070162419c00883e3031a0094148828701d2090422182df007218840234039800e004400b906701fe02c406580250a8603a41f182910482110c16f8487050e063405780351062031c554846105720282012c039008a063401c8049000e0044013801707c600d4833858305be15f414982890b1209042a68025003a031c37a804f0a6e034c02a4025804a44a2024c00700220f8c02284430c42419c16f829305120904023c4ff058d01162218011000e003601a800c807304fc0138007002e02c40089067001e011431086170c3a0f0c023854b0a4a012403a80510eba45543a281010071014600b8011000e02c40238075004e419c07f82c9014e00d40698e8300f6126c4964049a0ce005c003800f004e00d41a2823b11560152023d067003a22b41324045808a001c0c6801101960f8c23085c300920b7c222828904e501168338017000e003c06580a90b49009e0039067153e004200dc08309a9005e008800720ce2a7c01a80d3006a006c03480110592001c1f183d520ce015443980170c820ac404888b501d22494080817680370044164800707c6419c882848f00aa02c4013885f10ea006c224402787c602bc05685690b2e04fc058800720ce4414247805500220b240538635033e04543688675003622dc03d893504a24054181913b125d006e367873b0da21bdc1ea83e3014e001c00882c906aa441424780b1015e02b42b48597027e00d48338055002e006c2888c4321560114221801101623fb407480a30b86320200dd06700aa22d443989230c8218d408a82510da20c0c33a86f72276405462180a2802f386c00b88731246067c01340178056006a008c007006a419c00880470996014402e80ff015a02bc0458017040e015429b86f5003a242c0ea8126802f022c02e8011008e132c028803500e2007400b87c28117001c02e8011008e132c028844107c600d483382c5220a0314247801d00aa05d429b8aea80bb00d41f180070022011c2658dd30c7e0174034890b0b3e00ac05284fd08b101a60158bb480bb110431f85cb06ca41a423c80a4808f004402e804700d2013c70d4069808e004402e804b08b1011e008805d008e012c3e183e3000e0044045801f015e02b4034801d12160754894408b88823de2034c04b20ce001c2f180af015a02c400880cb088201a40b784250b02110c2ea800f01d21692034c04b20ce001c008803500d2020c106820503f2142c5cb408381060152034d0ef0985017631f800707c600d483383c3013a14041cc801709fa441c23884eb088616740ed8353037e123c02e801d02ea01c202ec09b12163752008c00707c600d483384ef015a02bc02e839908e23c44045806900221f546ea4069806a0f8c003906709de017400b80af015a0e642388f11011602342a680cb003a) (q (ReplayFast.packedGroup 5 0x15c2f88ce5090e154c0178ce8801b41ec3c0400b800a001c0194005800a001c7b38005000e33e405680af001640a47aa8f170d7e113c035823308561f142b6400b800a02fc003800d1eb200a4387802b012d00160038005025a000406c8087048621b481d8133069900160028139015a000400683dd000a02c400587ad001d002e002802920ce0044000800d07ba015405680a700160c3c18d8013001f100c0074013833a17c44198815059203da007d0670022000400683dd00aa002c11e80ad000600a406080070852154c0078219005e0e0455d400f8182419c0088001001a0f7402a80ad0852154c0588085007a002c015829302e60184039400b815a000c01480c1000e00346338321080641a414c8097063a0b7424e82410f060f3a002d0670022000400683dd00aa0f5c05780ad0162029c00388dd104a001401480c90806035c005829f20d209042ba809680170674181830f063626744e681430ba218bc03d800b1fbd0016003901b001a000483383dd07ae2094058801100aa02bc0568015001e441404b80050b3601dc160879901290046833800d03c6016c00083d707ba04e44b1400d803a001c00681e308ad00360068245001a00740038011002600040038fc918ce419c814825501da3d640118085007a23ca008c01d0002419c0089029031e03b2008c011001a00741188c67017e001c7ac845700be0c9406b829880270c747ac400d801a004600e800719763ec2006c01d017e001c11e80d480170b242b04009a032087a000c007000201bc06c80071c0a002c056800100de419c004823d001a1ffc55b8055001e1c443fe82fd003900360058007000201bc004823d1c0a02b47d687fd05fa003400e4009801200140038e05002200747d6800b1a1e02c412087fd045e095403b85ce8023001c0048fad00160004037800d86f612ec3a04009800e002c6878e050162000403787ff001200ac3884009800e406c00e80090046087a005c001000e01e405680af000201bc003800b047a00340078eab093e0e9c0088013002a06ac00c9096802b008410d4013800201bc003800d001e3aac24f80128023001c0328fb11eaa3b347bd8112801b001c7029067001a3eb42778eab00220d1401c4011800e00040378e051eb20072006d06700aa0004037800700163c7470280b100563aac86c8b350d161b7400888730f7a22d4006810115960a4457e80410fa9004600387f50001002e0038e850002002c037800f0482001c89885050272312a007d0691f5a109a005c01100560904058800720ce0154005880d045e13542858ef28017419c0588007000201bc80d80091d56) (ReplayFast.packedGroup 2 0x1000e03640158005000e0202000c00100b6002c0018243041e40ec036854c8003003402d8001005204cc004400d800a21bc001c05b015a000c0068029001e17c4201829c801f00ac00282c9007e07c4000400d800200140069069001e0b2401f81f0801f003402d90690282032400080050052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23861 : (runProg 6 (evenMask 217) (s23861,get4 s23861 0) p23861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h72 h76 h82 h86 h88 h90 h100 h102 h108 h110 h112 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u72 Z793 72) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s23861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4448,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,(R Z5974 u88 88),Z985,Z985⟩,⟨Z2133,(R (R Z6859 u46 46) u110 110),Z2133,Z2133⟩,⟨(R Z3226 u110 110),(R Z7545 u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z166 u8 8),(R Z4953 u76 76),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1277,(R Z6190 u82 82),Z1277,Z1277⟩,⟨(R u113 Z2534 113),(R (R (R Z7091 u46 46) u88 88) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,Z7702,Z3467,Z3467⟩⟩,⟨⟨Z472,Z5214,Z472,Z472⟩,⟨Z1499,Z6534,Z1499,Z1499⟩,⟨(R u113 Z2743 113),(R Z7230 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3703,(R Z7840 u118 118),Z3703,Z3703⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z5615 u100 100),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R Z1839 u44 44),Z6747,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u90 Z3006 90),Z7376,(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4568 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z6019,Z1023,Z1023⟩,⟨(R Z2187 u110 110),(R (R Z6897 u46 46) u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3257 127),Z7568,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5019 u76 76) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z6294 u88 88),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u113 Z2569 113),(R (R Z7133 u46 46) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3540,(R (R Z7744 u46 46) u110 110),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z519 15),Z5257,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6598,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2841 127),(R Z7256 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3769⟩,⟨⟨Z811,Z5691,Z811,Z811⟩,⟨(R u38 Z1927 38),(R Z6779 u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z3056 127),Z7413,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4150 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4663,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z6074,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6998,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7646,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z5089,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1389,(R Z6378 u88 88),Z1389,Z1389⟩,⟨(R u113 Z2633 113),(R (R (R Z7168 u46 46) u110 110) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3593,Z7769,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z620 15),Z5301,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6666 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2883,(R (R Z7290 u82 82) u118 118),Z2883,Z2883⟩,Z3832⟩,⟨⟨Z937,(R Z5786 u100 100),Z937,Z937⟩,⟨Z2004,(R (R Z6804 u88 88) u118 118),Z2004,Z2004⟩,⟨Z3112,(R Z7491 u88 88),Z3112,Z3112⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4906 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1179 u88 88),Z6134,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z7046 u82 82),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3432,Z7670,Z3432,Z3432⟩⟩,⟨⟨(R u1 Z415 1),(R Z5151 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,Z6450,Z1447,Z1447⟩,⟨Z2682,(R (R Z7203 u82 82) u88 88),Z2682,Z2682⟩,⟨Z3642,(R (R Z7804 u46 46) u110 110),Z3642,Z3642⟩⟩,⟨⟨Z677,Z5481,Z677,Z677⟩,⟨Z1789,Z6722,Z1789,Z1789⟩,⟨(R u113 Z2947 113),(R (R Z7339 u46 46) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3878⟩,⟨⟨Z969,Z5883,Z969,Z969⟩,⟨(R u112 Z2064 112),Z6830,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u127 Z3163 127),(R Z7524 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4468,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z989,Z5983,Z989,Z989⟩,⟨Z2144,Z6866,Z2144,Z2144⟩,⟨(R u63 Z3233 63),(R (R Z7550 u88 88) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4964 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u90 Z1318 90),(R Z6203 u82 82),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2540 113),Z7100,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R Z7716 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u90 Z491 90),Z5221,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1510,(R (R Z6555 u46 46) u110 110),Z1510,Z1510⟩,⟨(R u38 Z2761 38),(R (R Z7236 u82 82) u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3716,(R Z7852 u118 118),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z735 15),Z5636,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,(R Z6752 u82 82),Z1871,Z1871⟩,⟨(R u90 Z3011 90),(R Z7381 u118 118),(R u90 Z3011 90),(R u90 Z3011 90)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4584 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1045 u22 22),Z6030,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2211 u44 44),(R (R (R Z6913 u46 46) u82 82) u110 110),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3264,(R Z7595 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u38 Z256 38),(R Z5041 u76 76),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1355,Z6318,Z1355,Z1355⟩,⟨Z2594,Z7142,Z2594,Z2594⟩,⟨Z3547,Z7748,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z551 79),(R Z5274 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1621 32),Z6618,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u127 Z2850 127),(R (R Z7263 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5707,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1934 38),Z6790,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z3063 127),Z7447,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4676,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1130,(R (R Z6087 u46 46) u110 110),Z1130,Z1130⟩,⟨(R Z2318 u46 46),Z7008,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3320,Z7651,Z3320,Z3320⟩⟩,⟨⟨(R u72 Z380 72),Z5100,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1394,(R Z6398 u88 88),Z1394,Z1394⟩,⟨Z2645,(R (R Z7174 u82 82) u88 88),Z2645,Z2645⟩,⟨Z3614,(R (R Z7778 u46 46) u110 110),Z3614,Z3614⟩⟩,⟨⟨Z643,Z5311,Z643,Z643⟩,⟨Z1758,(R (R Z6691 u46 46) u110 110),Z1758,Z1758⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7308 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3848⟩,⟨⟨Z948,Z5825,Z948,Z948⟩,⟨Z2015,(R (R Z6814 u46 46) u110 110),Z2015,Z2015⟩,⟨(R u108 Z3117 108),(R Z7502 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4918 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1200 32),Z6146,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u49 Z2515 49),(R Z7052 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,Z7677,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z437 65),(R Z5156 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1465,Z6467,Z1465,Z1465⟩,⟨Z2695,(R (R Z7207 u82 82) u88 88),Z2695,Z2695⟩,⟨Z3651,(R Z7815 u118 118),Z3651,Z3651⟩⟩,⟨⟨Z692,Z5491,Z692,Z692⟩,⟨(R Z1814 u100 100),(R Z6731 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2956 113),Z7356,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3882⟩,⟨⟨Z973,Z5915,Z973,Z973⟩,⟨Z2083,Z6840,Z2083,Z2083⟩,⟨Z3175,(R (R Z7529 u88 88) u118 118),Z3175,Z3175⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4492,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,Z5994,Z1005,Z1005⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z6878 u46 46) u110 110),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7555 u88 88) u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4988 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1326 90),(R (R (R Z6219 u46 46) u82 82) u110 110),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u49 Z2544 49),Z7111,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,Z7733,Z3500,Z3500⟩⟩,⟨⟨Z503,Z5241,Z503,Z503⟩,⟨(R u90 Z1532 90),Z6570,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 Z2814 63),(R (R (R Z7244 u46 46) u82 82) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3737⟩,⟨⟨(R u79 Z749 79),Z5650,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1879 38),(R Z6757 u82 82),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z3025 63),(R (R Z7392 u46 46) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1052 86),Z6042,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2218 108),(R (R (R Z6955 u46 46) u88 88) u110 110),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3269 63),(R (R Z7619 u46 46) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z5058,(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1369,Z6346,Z1369,Z1369⟩,⟨(R u49 Z2607 49),(R Z7150 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3560,Z7753,Z3560,Z3560⟩⟩,⟨⟨(R Z562 u76 76),Z5289,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1659,Z6631,Z1659,Z1659⟩,⟨Z2863,(R (R (R Z7274 u46 46) u82 82) u110 110),Z2863,Z2863⟩,Z3813⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5766 u100 100),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u38 Z1943 38),(R Z6795 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3086,(R Z7459 u118 118),Z3086,Z3086⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4700,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,Z6098,Z1142,Z1142⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7018 u46 46) u110 110),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3347,(R (R Z7656 u46 46) u110 110),Z3347,Z3347⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5124,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1404,Z6422,Z1404,Z1404⟩,⟨Z2664,(R Z7180 u82 82),Z2664,Z2664⟩,⟨Z3618,(R (R Z7791 u46 46) u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z648 79),Z5441,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1762 u100 100),(R (R Z6699 u46 46) u110 110),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2920 49),(R Z7314 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3860⟩,⟨⟨Z952,Z5844,Z952,Z952⟩,⟨(R Z2028 u111 111),Z6820,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u63 Z3128 63),(R Z7506 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4248⟩⟩,⟨⟨⟨Z149,(R Z4924 u76 76),Z149,Z149⟩,⟨Z1248,(R Z6162 u118 118),Z1248,Z1248⟩,⟨(R u113 Z2526 113),(R Z7066 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R Z7685 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z447 65),Z5177,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1479,Z6483,Z1479,Z1479⟩,⟨(R Z2699 u100 100),(R (R (R Z7213 u82 82) u88 88) u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3680,(R (R Z7827 u46 46) u110 110),Z3680,Z3680⟩⟩,⟨⟨(R Z696 u46 46),Z5506,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1822,Z6737,Z1822,Z1822⟩,⟨Z2968,Z7363,Z2968,Z2968⟩,Z3915⟩,⟨⟨Z977,Z5954,Z977,Z977⟩,⟨Z2099,(R Z6846 u118 118),Z2099,Z2099⟩,⟨Z3188,(R (R (R Z7535 u46 46) u88 88) u110 110),Z3188,Z3188⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z6007,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u108 Z2176 108),Z6882,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3252 127),(R (R (R Z7563 u46 46) u88 88) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4999 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z6227 u82 82) u118 118),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u49 Z2548 49),Z7117,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3524,Z7738,Z3524,Z3524⟩⟩,⟨⟨Z512,(R Z5248 u100 100),Z512,Z512⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z6587 u46 46) u110 110),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u63 Z2826 63),(R Z7251 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3756⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z5669 u100 100),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1920 u102 102),(R Z6765 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3037 63),(R Z7402 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4648,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1059 86),Z6062,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2230,Z6992,Z2230,Z2230⟩,⟨(R u127 Z3292 127),(R (R Z7639 u46 46) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z320 15),Z5066,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,(R Z6362 u88 88),Z1376,Z1376⟩,⟨(R u113 Z2622 113),(R Z7156 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3578,(R (R Z7765 u46 46) u110 110),Z3578,Z3578⟩⟩,⟨⟨(R Z587 u44 44),Z5295,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6650,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2874,(R Z7282 u82 82),Z2874,Z2874⟩,Z3828⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5773 u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1990,(R Z6799 u88 88),Z1990,Z1990⟩,⟨(R Z3096 u44 44),Z7471,(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4204⟩⟩,⟨⟨⟨Z113,Z4726,Z113,Z113⟩,⟨Z1168,Z6118,Z1168,Z1168⟩,⟨(R Z2347 u111 111),(R (R (R Z7032 u46 46) u110 110) u118 118),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3412,(R (R Z7663 u46 46) u110 110),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z5135,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u90 Z1422 90),(R (R Z6435 u46 46) u110 110),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2668,(R (R Z7186 u82 82) u118 118),Z2668,Z2668⟩,⟨Z3633,Z7795,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z659 79),(R Z5467 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1785,(R Z6710 u118 118),Z1785,Z1785⟩,⟨(R u49 Z2932 49),Z7325,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3866⟩,⟨⟨Z964,Z5860,Z964,Z964⟩,⟨(R u38 Z2033 38),(R (R Z6825 u46 46) u110 110),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3152 127),(R Z7519 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4320⟩⟩,⟨⟨⟨Z161,(R Z4931 u76 76),Z161,Z161⟩,⟨(R u90 Z1262 90),(R (R Z6178 u82 82) u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2530 113),(R Z7083 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R (R Z7693 u46 46) u110 110),Z3460,Z3460⟩⟩,⟨⟨Z455,Z5192,Z455,Z455⟩,⟨Z1494,Z6498,Z1494,Z1494⟩,⟨(R u49 Z2712 49),(R Z7220 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3688,(R Z7832 u118 118),Z3688,Z3688⟩⟩,⟨⟨(R Z718 u80 80),Z5595,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1830,Z6741,Z1830,Z1830⟩,⟨(R u90 Z2995 90),Z7370,(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z4052 u76 76)⟩,⟨⟨Z981,(R Z5962 u82 82),Z981,Z981⟩,⟨Z2108,(R (R Z6852 u46 46) u110 110),Z2108,Z2108⟩,⟨(R Z3200 u46 46),(R Z7539 u88 88),(R Z3200 u46 46),(R Z3200 u46 46)⟩,Z4368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4452,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,Z5978,Z986,Z986⟩,⟨Z2134,Z6860,Z2134,Z2134⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7546 u88 88),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z4956 u76 76) u100 100),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1287,(R Z6194 u82 82),Z1287,Z1287⟩,⟨(R u113 Z2535 113),(R Z7092 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,(R (R Z7708 u46 46) u110 110),Z3488,Z3488⟩⟩,⟨⟨(R Z480 u26 26),Z5215,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1500,Z6543,Z1500,Z1500⟩,⟨(R u113 Z2744 113),(R Z7231 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3704,(R (R (R Z7849 u46 46) u110 110) u118 118),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z727 15),(R Z5616 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1840 u44 44),(R Z6748 u82 82),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u90 Z3007 90),Z7377,(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4572 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1037,(R Z6022 u118 118),Z1037,Z1037⟩,⟨Z2189,(R Z6905 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3259 127),Z7571,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z5033 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,Z6298,Z1341,Z1341⟩,⟨(R u113 Z2570 113),Z7134,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3542,Z7745,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z529 15),(R Z5269 u100 100),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6606,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2846 127),(R Z7258 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5692,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1928 38),Z6783,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z3057 127),Z7416,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4664,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z6078,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6999 u118 118),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3317,(R (R Z7648 u46 46) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z340 79),(R Z5092 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,(R (R (R Z6386 u46 46) u88 88) u110 110),Z1390,Z1390⟩,⟨(R u113 Z2634 113),(R (R Z7169 u46 46) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3595,(R (R Z7772 u46 46) u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z621 15),Z5304,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R Z6667 u118 118),Z1712,Z1712⟩,⟨Z2884,(R (R Z7292 u82 82) u118 118),Z2884,Z2884⟩,Z3842⟩,⟨⟨Z938,(R Z5787 u100 100),Z938,Z938⟩,⟨Z2006,(R Z6805 u88 88),Z2006,Z2006⟩,⟨(R u108 Z3113 108),(R Z7495 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4909 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),Z6138,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112),(R Z7047 u82 82),(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112)⟩,⟨Z3433,(R Z7671 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z423 1),(R Z5152 u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1452,Z6454,Z1452,Z1452⟩,⟨Z2688,(R (R Z7204 u82 82) u88 88),Z2688,Z2688⟩,⟨Z3644,(R (R Z7812 u46 46) u110 110),Z3644,Z3644⟩⟩,⟨⟨Z682,Z5485,Z682,Z682⟩,⟨Z1791,(R (R Z6727 u46 46) u110 110),Z1791,Z1791⟩,⟨(R u113 Z2952 113),Z7340,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3879⟩,⟨⟨Z970,(R Z5899 u88 88),Z970,Z970⟩,⟨(R u112 (R u72 Z2065 72) 112),(R (R Z6835 u46 46) u110 110),(R u112 (R u72 Z2065 72) 112),(R u112 (R u72 Z2065 72) 112)⟩,⟨(R u127 Z3164 127),(R Z7525 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4476 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z990,Z5986,Z990,Z990⟩,⟨Z2145,(R Z6867 u118 118),Z2145,Z2145⟩,⟨(R u63 Z3237 63),(R Z7551 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4965 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1320 90),(R Z6207 u82 82),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2541,Z7104,Z2541,Z2541⟩,⟨Z3495,(R (R Z7727 u46 46) u110 110),Z3495,Z3495⟩⟩,⟨⟨Z492,(R Z5237 u100 100),Z492,Z492⟩,⟨(R u32 Z1516 32),Z6558,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u38 Z2767 38),(R Z7239 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3719⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5637,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1873 38),(R Z6754 u82 82),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3012,Z7385,Z3012,Z3012⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4588 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),Z6031,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2212 u44 44),(R Z6916 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3265 63),(R Z7603 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u72 Z275 72),(R Z5044 u76 76),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1356,Z6322,Z1356,Z1356⟩,⟨(R u49 Z2596 49),(R Z7143 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3553,(R (R Z7750 u46 46) u110 110),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z555 79),(R Z5275 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6622 u118 118),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u127 Z2852 127),(R Z7265 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5762 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1936 38),(R Z6791 u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z3068,Z7450,Z3068,Z3068⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1132,Z6090,Z1132,Z1132⟩,⟨(R Z2319 u46 46),Z7009,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3323,Z7652,Z3323,Z3323⟩⟩,⟨⟨(R u72 Z383 72),(R Z5117 u100 100),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u32 Z1399 32),Z6410,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2647,(R Z7176 u82 82),Z2647,Z2647⟩,⟨Z3615,Z7779,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z645 79),Z5312,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z6694 u46 46) u110 110) u118 118),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2910 u88 88),(R Z7310 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3849⟩,⟨⟨Z949,Z5835,Z949,Z949⟩,⟨(R Z2024 u111 111),(R Z6816 u118 118),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3119,(R Z7503 u88 88),Z3119,Z3119⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4919 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1205 u8 8) u22 22),(R (R Z6154 u46 46) u110 110),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨(R u49 Z2518 49),(R Z7054 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3439,(R (R Z7682 u46 46) u110 110),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z440 65),Z5169,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1470 u31 31),Z6470,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2696 u100 100),(R (R Z7208 u82 82) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3652,(R (R Z7819 u46 46) u110 110),Z3652,Z3652⟩⟩,⟨⟨(R Z693 u46 46),Z5492,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1815 u100 100),(R Z6734 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2958 113),Z7359,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3883⟩,⟨⟨Z974,(R (R Z5939 u46 46) u110 110),Z974,Z974⟩,⟨Z2084,Z6841,Z2084,Z2084⟩,⟨Z3177,(R Z7530 u88 88),Z3177,Z3177⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4496,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,Z5995,Z1006,Z1006⟩,⟨(R u108 Z2164 108),(R (R (R Z6879 u46 46) u110 110) u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3248 127),(R Z7556 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4989 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1327 90),(R Z6222 u82 82),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u49 Z2545 49),Z7112,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3501,Z7734,Z3501,Z3501⟩⟩,⟨⟨(R u90 Z504 90),Z5244,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1533 90),Z6575,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 Z2815 63),(R (R Z7246 u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3738⟩,⟨⟨(R u79 Z751 79),Z5651,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1880 38),(R (R (R Z6760 u46 46) u82 82) u110 110),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z3030 63),(R (R (R Z7393 u46 46) u110 110) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4638,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1053 86),Z6050,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2219 108),Z6970,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7627 u46 46) u110 110),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u86 Z290 86),Z5061,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1370,(R Z6350 u88 88),Z1370,Z1370⟩,⟨(R u49 Z2609 49),Z7151,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3561,(R (R Z7755 u46 46) u110 110),Z3561,Z3561⟩⟩,⟨⟨Z567,Z5290,Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6639 u46 46) u110 110),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2866,(R Z7275 u82 82),Z2866,Z2866⟩,Z3814⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5767 u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1977,(R Z6796 u88 88),Z1977,Z1977⟩,⟨(R Z3092 u44 44),Z7461,(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4704,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1151 u31 31),(R Z6102 u82 82),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z7020 u118 118),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3352,Z7657,Z3352,Z3352⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5125,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u32 Z1411 32),Z6423,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2665,(R Z7181 u82 82),Z2665,Z2665⟩,⟨Z3619,(R (R (R Z7792 u46 46) u110 110) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z656 79),Z5442,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1763 u102 102),(R Z6702 u118 118),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2921 49),(R Z7317 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3861⟩,⟨⟨Z953,Z5850,Z953,Z953⟩,⟨(R Z2029 u111 111),Z6821,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3138 63),(R (R (R Z7508 u46 46) u88 88) u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4250⟩⟩,⟨⟨⟨Z150,(R (R Z4927 u76 76) u100 100),Z150,Z150⟩,⟨(R Z1256 u26 26),(R Z6163 u118 118),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2527 113),(R Z7068 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,Z7688,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z449 65),Z5180,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1482,(R Z6486 u118 118),Z1482,Z1482⟩,⟨Z2700,(R (R Z7214 u82 82) u88 88),Z2700,Z2700⟩,⟨Z3682,(R (R (R Z7828 u46 46) u110 110) u118 118),Z3682,Z3682⟩⟩,⟨⟨Z702,Z5507,Z702,Z702⟩,⟨Z1824,Z6738,Z1824,Z1824⟩,⟨Z2977,Z7364,Z2977,Z2977⟩,Z3922⟩,⟨⟨Z978,Z5955,Z978,Z978⟩,⟨Z2104,Z6847,Z2104,Z2104⟩,⟨Z3192,(R Z7536 u88 88),Z3192,Z3192⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4512,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z6014 u46 46) u110 110),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u108 Z2177 108),(R Z6883 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3253 127),(R (R Z7564 u88 88) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z5001 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z6230 u82 82),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u49 Z2549 49),(R (R Z7124 u46 46) u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,(R Z7739 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z513 15),Z5251,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6590,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 Z2834 127),(R (R (R Z7253 u46 46) u82 82) u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩,⟨⟨(R u15 Z759 15),(R Z5671 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1922 u102 102),Z6767,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3049 127),(R Z7405 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4652,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,Z6066,Z1075,Z1075⟩,⟨(R Z2241 u111 111),Z6993,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7643,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z5070,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1381,(R Z6366 u88 88),Z1381,Z1381⟩,⟨(R u113 Z2623 113),Z7157,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3579,(R Z7766 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R Z588 u44 44),Z5296,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6658 u46 46) u110 110),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2875,(R (R (R Z7287 u46 46) u82 82) u110 110),Z2875,Z2875⟩,Z3829⟩,⟨⟨Z917,(R Z5776 u100 100),Z917,Z917⟩,⟨Z1998,(R Z6800 u88 88),Z1998,Z1998⟩,⟨(R u108 Z3105 108),(R Z7472 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4728,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1174,Z6122,Z1174,Z1174⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7033 u46 46) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R Z7665 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z406,Z5136,Z406,Z406⟩,⟨(R u90 Z1424 90),Z6438,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2669,(R Z7195 u82 82),Z2669,Z2669⟩,⟨Z3637,(R Z7796 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z660 79),(R Z5470 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,Z6713,Z1786,Z1786⟩,⟨(R u113 Z2940 113),Z7329,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3868⟩,⟨⟨Z965,Z5861,Z965,Z965⟩,⟨Z2036,Z6826,Z2036,Z2036⟩,⟨(R u127 Z3153 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4322⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4934 u76 76),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u90 Z1264 90),(R Z6182 u82 82),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2531 113),(R Z7085 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,Z7694,Z3462,Z3462⟩⟩,⟨⟨Z459,Z5209,Z459,Z459⟩,⟨Z1495,Z6510,Z1495,Z1495⟩,⟨(R u49 Z2719 49),(R (R (R Z7223 u46 46) u82 82) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3691,(R (R Z7837 u46 46) u110 110),Z3691,Z3691⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z5596,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1831,(R (R Z6744 u46 46) u110 110),Z1831,Z1831⟩,⟨(R u90 Z2998 90),(R (R Z7373 u46 46) u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z4056 u76 76)⟩,⟨⟨Z982,(R Z5963 u82 82),Z982,Z982⟩,⟨Z2109,Z6853,Z2109,Z2109⟩,⟨(R Z3201 u46 46),(R (R (R Z7542 u46 46) u88 88) u110 110),(R Z3201 u46 46),(R Z3201 u46 46)⟩,(R Z4432 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4460,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z987,Z5979,Z987,Z987⟩,⟨Z2135,(R Z6861 u118 118),Z2135,Z2135⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R (R Z7548 u46 46) u88 88) u110 110),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4959 u76 76),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u90 Z1315 90),(R Z6198 u82 82),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u113 Z2536 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,(R (R Z7714 u46 46) u110 110),Z3489,Z3489⟩⟩,⟨⟨(R Z483 u26 26),Z5216,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u32 Z1503 32),Z6546,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2745 113),(R (R (R Z7234 u46 46) u82 82) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3706,(R (R Z7850 u46 46) u110 110),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z731 15),Z5629,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1843 u44 44),(R Z6749 u82 82),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u90 Z3009 90),(R (R Z7379 u46 46) u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4578 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,(R Z6023 u118 118),Z1038,Z1038⟩,⟨Z2203,(R Z6907 u82 82),Z2203,Z2203⟩,⟨(R u127 Z3261 127),Z7588,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z5039 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,Z6310,Z1343,Z1343⟩,⟨(R u113 Z2575 113),Z7138,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3545,(R Z7746 u118 118),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z531 15),(R Z5270 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1617 32),(R (R Z6614 u46 46) u110 110),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u127 Z2847 127),(R (R (R Z7261 u46 46) u82 82) u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5705,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1930 38),Z6784,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z3061 127),Z7420,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z6079,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z7000,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3318,Z7649,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z343 79),Z5095,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,(R Z6391 u88 88),Z1392,Z1392⟩,⟨(R u113 Z2635 113),(R Z7170 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3602,Z7773,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z622 15),Z5305,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1723 38),Z6670,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2907 u88 88) u118 118),Z7300,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3843⟩,⟨⟨Z939,(R Z5788 u100 100),Z939,Z939⟩,⟨Z2007,Z6808,Z2007,Z2007⟩,⟨(R u108 Z3114 108),(R Z7498 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4911 u76 76) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1187 32),Z6142,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u49 Z2509 49),(R (R (R Z7049 u46 46) u82 82) u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,(R (R Z7674 u46 46) u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z426 1),(R Z5154 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1455,Z6458,Z1455,Z1455⟩,⟨Z2691,(R (R Z7205 u82 82) u88 88),Z2691,Z2691⟩,⟨Z3647,(R (R (R Z7813 u46 46) u110 110) u118 118),Z3647,Z3647⟩⟩,⟨⟨Z683,Z5486,Z683,Z683⟩,⟨(R Z1812 u100 100),Z6728,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2953 113),Z7354,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3880⟩,⟨⟨Z971,Z5903,Z971,Z971⟩,⟨(R u72 Z2066 72),Z6836,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u127 Z3165 127),(R (R (R Z7527 u46 46) u88 88) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4484,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z995,Z5990,Z995,Z995⟩,⟨Z2146,(R (R Z6870 u46 46) u110 110),Z2146,Z2146⟩,⟨(R u63 Z3238 63),(R (R (R Z7553 u46 46) u88 88) u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4981 u76 76) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1321 90),(R Z6210 u82 82),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2542 49),Z7108,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,(R (R (R Z7728 u46 46) u110 110) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u90 Z495 90),Z5239,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6562 u118 118),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2775 u22 22),(R Z7240 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3722⟩,⟨⟨(R u79 Z747 79),Z5640,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1874 38),(R Z6755 u82 82),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z3018,(R Z7386 u118 118),Z3018,Z3018⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4624,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),(R Z6034 u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2214 u44 44),(R (R Z6928 u46 46) u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3266 63),Z7615,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),(R Z5054 u76 76),(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨(R Z1364 u31 31),Z6326,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2597 49),Z7144,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3555,Z7751,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z556 79),(R Z5276 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z6626,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2855,(R (R (R Z7268 u46 46) u82 82) u110 110),Z2855,Z2855⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5763 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1937 38),(R Z6793 u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3071,Z7452,Z3071,Z3071⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4688,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1133,Z6091,Z1133,Z1133⟩,⟨Z2339,(R (R Z7012 u46 46) u110 110),Z2339,Z2339⟩,⟨Z3324,Z7653,Z3324,Z3324⟩⟩,⟨⟨(R u72 Z386 72),Z5120,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u32 Z1400 32),Z6414,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2653,(R Z7177 u82 82),Z2653,Z2653⟩,⟨Z3616,(R Z7780 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z646 79),(R Z5433 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z6695 u46 46) u110 110) u118 118),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7311 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3854⟩,⟨⟨Z950,Z5836,Z950,Z950⟩,⟨(R Z2025 u111 111),Z6817,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3124,(R Z7504 u88 88),Z3124,Z3124⟩,Z4244⟩⟩,⟨⟨⟨Z139,(R Z4920 u76 76),Z139,Z139⟩,⟨Z1235,(R (R Z6155 u46 46) u110 110),Z1235,Z1235⟩,⟨(R u49 Z2524 49),Z7058,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3446,(R (R (R Z7683 u46 46) u110 110) u118 118),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z441 65),Z5175,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1471 u31 31),(R (R Z6478 u46 46) u110 110),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2697 u100 100),(R (R (R (R Z7211 u46 46) u82 82) u88 88) u110 110),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3654,Z7820,Z3654,Z3654⟩⟩,⟨⟨(R Z694 u46 46),Z5493,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1819,Z6735,Z1819,Z1819⟩,⟨Z2961,(R Z7360 u118 118),Z2961,Z2961⟩,Z3885⟩,⟨⟨Z975,Z5943,Z975,Z975⟩,⟨Z2086,(R (R Z6844 u46 46) u110 110),Z2086,Z2086⟩,⟨Z3182,(R Z7531 u88 88),Z3182,Z3182⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4502,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,Z5998,Z1016,Z1016⟩,⟨(R u108 Z2165 108),(R (R Z6880 u46 46) u110 110),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3249 127),(R (R (R Z7561 u46 46) u88 88) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4990 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1330 90),(R Z6223 u82 82),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2546 49),(R (R Z7114 u46 46) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3510,Z7735,Z3510,Z3510⟩⟩,⟨⟨(R u90 Z505 90),Z5245,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u86 Z1534 86),Z6578,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u63 Z2820 63),(R Z7248 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3739⟩,⟨⟨(R u79 Z752 79),Z5652,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1918 u102 102),(R Z6761 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z3035 63),Z7396,(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4640,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1057 86),Z6054,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2223 108),(R (R Z6978 u46 46) u110 110),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7629 u46 46) u110 110),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z300,(R Z5063 u100 100),Z300,Z300⟩,⟨Z1371,(R Z6354 u88 88),Z1371,Z1371⟩,⟨(R u49 Z2610 49),(R (R Z7154 u46 46) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R (R Z7763 u46 46) u110 110),Z3572,Z3572⟩⟩,⟨⟨Z573,Z5291,Z573,Z573⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6642,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2871,(R (R Z7276 u82 82) u118 118),Z2871,Z2871⟩,Z3823⟩,⟨⟨(R Z887 u22 22),(R Z5771 u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1978,(R Z6797 u88 88),Z1978,Z1978⟩,⟨Z3093,Z7468,Z3093,Z3093⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4708,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1154 u31 31),Z6110,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7023 u46 46) u110 110),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3357,(R Z7658 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z5128 u100 100),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u32 Z1412 32),Z6426,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2666,(R (R (R Z7184 u46 46) u82 82) u110 110),Z2666,Z2666⟩,⟨Z3620,(R (R Z7793 u46 46) u110 110),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z657 79),Z5447,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z6703 u118 118),Z1765,Z1765⟩,⟨(R u49 Z2927 49),(R (R Z7318 u88 88) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3863⟩,⟨⟨Z960,Z5851,Z960,Z960⟩,⟨Z2030,Z6822,Z2030,Z2030⟩,⟨(R u63 Z3140 63),(R Z7509 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4252⟩⟩,⟨⟨⟨Z155,(R Z4929 u76 76),Z155,Z155⟩,⟨(R Z1259 u26 26),Z6166,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2528 113),Z7072,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,Z7689,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z450 65),Z5190,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,Z6490,Z1490,Z1490⟩,⟨(R u49 Z2706 49),(R Z7218 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3683,(R (R Z7829 u46 46) u110 110),Z3683,Z3683⟩⟩,⟨⟨Z705,Z5508,Z705,Z705⟩,⟨Z1825,Z6739,Z1825,Z1825⟩,⟨(R Z2989 u26 26),(R (R Z7366 u46 46) u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z3934 u100 100)⟩,⟨⟨Z979,Z5958,Z979,Z979⟩,⟨Z2105,Z6848,Z2105,Z2105⟩,⟨Z3195,(R (R Z7537 u88 88) u118 118),Z3195,Z3195⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4560 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1020 u82 82),(R (R Z6015 u46 46) u110 110),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u108 Z2178 108),(R Z6884 u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3254 127),(R Z7565 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5013 u76 76) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6267,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2550 49),Z7128,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,Z7740,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z517 15),Z5255,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u86 Z1546 86),(R Z6594 u118 118),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 Z2837 127),(R Z7254 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3765⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5684,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1923,Z6772,Z1923,Z1923⟩,⟨(R u127 Z3050 127),(R Z7408 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1110 86),Z6067,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6994,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u127 Z3295 127),Z7644,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z5071,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1382,(R Z6370 u88 88),Z1382,Z1382⟩,⟨(R u113 Z2624 113),(R (R Z7159 u46 46) u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,Z7767,Z3589,Z3589⟩⟩,⟨⟨(R Z590 u44 44),Z5297,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6659 u46 46) u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2878,(R (R (R (R Z7288 u46 46) u82 82) u110 110) u118 118),Z2878,Z2878⟩,Z3830⟩,⟨⟨Z922,(R Z5780 u100 100),Z922,Z922⟩,⟨Z2001,(R (R (R Z6802 u46 46) u88 88) u110 110),Z2001,Z2001⟩,⟨(R u108 Z3107 108),(R (R (R Z7484 u46 46) u110 110) u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4214 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4732,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1176 u88 88),Z6126,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7039 u82 82) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,Z7667,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z411 1),(R Z5149 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1435 90),(R Z6442 u118 118),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2670,(R (R (R Z7198 u46 46) u82 82) u110 110),Z2670,Z2670⟩,⟨Z3639,(R (R Z7799 u46 46) u110 110),Z3639,Z3639⟩⟩,⟨⟨Z669,(R Z5471 u100 100),Z669,Z669⟩,⟨Z1787,(R Z6714 u82 82),Z1787,Z1787⟩,⟨(R u113 Z2943 113),Z7333,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩,⟨⟨Z966,Z5872,Z966,Z966⟩,⟨(R u38 Z2042 38),(R Z6827 u118 118),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z3154 127),(R Z7522 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4324⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4935 u76 76),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u90 Z1265 90),(R Z6183 u82 82),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2532 113),(R Z7086 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,Z7698,Z3463,Z3463⟩⟩,⟨⟨Z460,Z5210,Z460,Z460⟩,⟨Z1496,(R (R Z6518 u46 46) u110 110),Z1496,Z1496⟩,⟨(R u113 Z2738 113),(R Z7228 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3697,(R (R (R Z7838 u46 46) u110 110) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z5610 u100 100),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1834,Z6745,Z1834,Z1834⟩,⟨(R u90 Z3001 90),Z7374,(R u90 Z3001 90),(R u90 Z3001 90)⟩,(R Z4062 u76 76)⟩,⟨⟨Z983,Z5967,Z983,Z983⟩,⟨Z2110,(R Z6854 u118 118),Z2110,Z2110⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7543 u88 88),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,Z4440⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4464,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z988,Z5982,Z988,Z988⟩,⟨Z2136,(R (R Z6865 u46 46) u110 110),Z2136,Z2136⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7549 u88 88),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4963 u76 76),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u90 Z1317 90),(R Z6202 u82 82),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2537 113),(R Z7094 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,Z7715,Z3491,Z3491⟩⟩,⟨⟨(R Z484 u26 26),Z5220,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u32 Z1504 32),(R (R Z6554 u46 46) u110 110),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u38 Z2756 38),(R Z7235 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3710,(R (R (R Z7851 u46 46) u110 110) u118 118),Z3710,Z3710⟩⟩,⟨⟨(R u15 Z732 15),Z5635,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1844 u44 44),(R (R Z6750 u82 82) u88 88),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u90 Z3010 90),Z7380,(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4580 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1044 u22 22),Z6026,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2204,(R Z6910 u82 82),Z2204,Z2204⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7590,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z247,(R Z5040 u76 76),Z247,Z247⟩,⟨Z1345,Z6314,Z1345,Z1345⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7141 u46 46) u110 110),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3546,Z7747,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z550 79),(R Z5272 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1620 32),(R (R Z6615 u46 46) u110 110),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u127 Z2849 127),(R Z7262 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3774⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5706,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1931 38),Z6786,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z3062 127),Z7446,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R (R Z6086 u46 46) u110 110),Z1129,Z1129⟩,⟨Z2295,Z7006,Z2295,Z2295⟩,⟨Z3319,(R Z7650 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z346 79),Z5099,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,(R (R Z6395 u88 88) u118 118),Z1393,Z1393⟩,⟨(R u113 Z2636 113),(R Z7172 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,(R Z7774 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z634 15),Z5310,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1736,(R (R Z6690 u46 46) u110 110),Z1736,Z1736⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7307 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3847⟩,⟨⟨Z940,Z5820,Z940,Z940⟩,⟨Z2009,Z6812,Z2009,Z2009⟩,⟨(R u108 Z3116 108),(R (R Z7499 u88 88) u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4914 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1191 32),Z6143,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u49 Z2511 49),(R (R Z7051 u82 82) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3436,Z7675,Z3436,Z3436⟩⟩,⟨⟨(R u65 Z434 65),(R Z5155 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1464,Z6466,Z1464,Z1464⟩,⟨(R Z2694 u100 100),(R (R Z7206 u82 82) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3649,(R (R Z7814 u46 46) u110 110),Z3649,Z3649⟩⟩,⟨⟨Z688,Z5488,Z688,Z688⟩,⟨(R Z1813 u100 100),Z6730,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2955 113),Z7355,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩,⟨⟨Z972,Z5907,Z972,Z972⟩,⟨(R u112 (R u72 Z2076 72) 112),Z6839,(R u112 (R u72 Z2076 72) 112),(R u112 (R u72 Z2076 72) 112)⟩,⟨(R u127 Z3166 127),(R Z7528 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,Z5991,Z1004,Z1004⟩,⟨Z2156,Z6873,Z2156,Z2156⟩,⟨(R u63 Z3241 63),(R Z7554 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4984 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1324 90),(R (R (R Z6218 u46 46) u82 82) u110 110),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2543 49),Z7109,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,(R Z7730 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u90 Z502 90),Z5240,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6566,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2806,(R Z7241 u82 82),Z2806,Z2806⟩,Z3735⟩,⟨⟨(R u79 Z748 79),Z5642,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1875 38),(R Z6756 u82 82),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z3024 63),Z7387,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨Z35,Z4628,Z35,Z35⟩,⟨(R u86 Z1051 86),(R Z6035 u82 82),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2217 108),(R Z6947 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7616 u118 118),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),(R Z5055 u76 76),(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨(R Z1366 u31 31),(R (R Z6334 u46 46) u110 110),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2598 49),(R (R Z7148 u46 46) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3559,(R Z7752 u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z557 79),Z5285,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z6630,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2859,(R Z7269 u82 82),Z2859,Z2859⟩,Z3800⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5765 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1940 38),(R Z6794 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z3073,Z7454,Z3073,Z3073⟩,Z4180⟩⟩,⟨⟨⟨Z88,Z4692,Z88,Z88⟩,⟨Z1141,(R Z6094 u118 118),Z1141,Z1141⟩,⟨Z2340,(R Z7014 u118 118),Z2340,Z2340⟩,⟨Z3325,Z7654,Z3325,Z3325⟩⟩,⟨⟨(R u72 Z392 72),Z5121,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u32 Z1401 32),Z6418,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2659,(R Z7178 u82 82),Z2659,Z2659⟩,⟨Z3617,(R (R Z7783 u46 46) u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z647 79),Z5436,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6698 u46 46) u110 110),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2912,(R Z7313 u88 88),Z2912,Z2912⟩,Z3858⟩,⟨⟨Z951,Z5840,Z951,Z951⟩,⟨(R Z2027 u111 111),Z6819,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u63 Z3127 63),(R Z7505 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4246⟩⟩,⟨⟨⟨Z141,(R Z4922 u76 76),Z141,Z141⟩,⟨Z1247,Z6158,Z1247,Z1247⟩,⟨(R u113 Z2525 113),Z7061,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R (R Z7684 u46 46) u110 110),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z446 65),Z5176,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1478,Z6482,Z1478,Z1478⟩,⟨(R Z2698 u100 100),(R (R Z7212 u82 82) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3660,(R Z7821 u118 118),Z3660,Z3660⟩⟩,⟨⟨(R Z695 u46 46),Z5497,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1821,Z6736,Z1821,Z1821⟩,⟨Z2965,Z7361,Z2965,Z2965⟩,Z3886⟩,⟨⟨Z976,Z5951,Z976,Z976⟩,⟨Z2095,Z6845,Z2095,Z2095⟩,⟨Z3186,(R Z7532 u88 88),Z3186,Z3186⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4504,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6006,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u108 Z2166 108),(R Z6881 u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3250 127),(R (R (R (R Z7562 u46 46) u88 88) u110 110) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4995 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1333 90),(R (R Z6226 u82 82) u118 118),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2547 49),Z7115,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,(R (R Z7737 u46 46) u110 110),Z3517,Z3517⟩⟩,⟨⟨(R Z507 u76 76),Z5246,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u86 Z1535 86),(R (R Z6586 u46 46) u110 110),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u63 Z2821 63),(R Z7250 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3741⟩,⟨⟨(R u79 Z754 79),(R Z5665 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1919 u102 102),(R (R Z6762 u82 82) u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z3036 63),(R Z7398 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1058 86),Z6058,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2224 108),Z6981,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3291 127),(R Z7630 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z314 15),Z5065,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1375,(R Z6358 u88 88),Z1375,Z1375⟩,⟨(R u113 Z2621 113),Z7155,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3575,(R (R (R Z7764 u46 46) u110 110) u118 118),Z3575,Z3575⟩⟩,⟨⟨Z579,Z5293,Z579,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6643,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2872,(R (R (R Z7279 u46 46) u82 82) u110 110),Z2872,Z2872⟩,Z3826⟩,⟨⟨(R Z888 u26 26),(R Z5772 u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1989,(R Z6798 u88 88),Z1989,Z1989⟩,⟨(R Z3094 u44 44),(R (R Z7470 u46 46) u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4724,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R Z6114 u88 88),Z1167,Z1167⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z7031 u46 46) u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3359,Z7660,Z3359,Z3359⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5131,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u32 Z1413 32),(R (R Z6434 u46 46) u110 110),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2667,(R Z7185 u82 82),Z2667,Z2667⟩,⟨Z3632,(R Z7794 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z658 79),(R Z5466 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1770,Z6706,Z1770,Z1770⟩,⟨(R u49 Z2930 49),Z7322,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3864⟩,⟨⟨Z961,Z5852,Z961,Z961⟩,⟨(R u38 Z2031 38),Z6823,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z3151 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4318⟩⟩,⟨⟨⟨Z156,(R Z4930 u76 76),Z156,Z156⟩,⟨(R Z1260 u26 26),(R Z6174 u82 82),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2529 113),Z7075,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z7690,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z452 65),Z5191,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,Z6494,Z1493,Z1493⟩,⟨(R u49 Z2707 49),(R Z7219 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3686,(R Z7830 u118 118),Z3686,Z3686⟩⟩,⟨⟨Z714,Z5591,Z714,Z714⟩,⟨Z1828,Z6740,Z1828,Z1828⟩,⟨(R Z2990 u26 26),Z7367,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3962⟩,⟨⟨Z980,Z5959,Z980,Z980⟩,⟨Z2107,Z6849,Z2107,Z2107⟩,⟨Z3199,(R Z7538 u88 88),Z3199,Z3199⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4564 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z6018,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2182,Z6894,Z2182,Z2182⟩,⟨(R u127 Z3256 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5018 u76 76) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z6278 u46 46) u110 110),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u49 Z2551 49),Z7130,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3539,Z7741,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z518 15),Z5256,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6595 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2840 127),(R (R Z7255 u82 82) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3767⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5690,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1925 38),Z6776,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z3051 127),(R (R Z7409 u88 88) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4662,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6070,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 Z2271 108),(R (R Z6997 u46 46) u110 110),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7645,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z5072,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1388,(R Z6375 u88 88),Z1388,Z1388⟩,⟨(R u113 Z2632 113),(R (R Z7167 u46 46) u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,(R Z7768 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z618,Z5300,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6662,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2880,(R (R (R Z7289 u46 46) u82 82) u110 110),Z2880,Z2880⟩,Z3831⟩,⟨⟨Z934,(R Z5781 u100 100),Z934,Z934⟩,⟨Z2002,(R Z6803 u88 88),Z2002,Z2002⟩,⟨(R u108 Z3111 108),(R Z7486 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩,(R Z4216 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4904 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1177 u88 88),Z6130,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7043 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R (R Z7669 u46 46) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z414 1),(R Z5150 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6446,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2671,(R (R Z7202 u82 82) u88 88),Z2671,Z2671⟩,⟨Z3641,(R Z7801 u118 118),Z3641,Z3641⟩⟩,⟨⟨Z671,(R Z5472 u100 100),Z671,Z671⟩,⟨Z1788,Z6721,Z1788,Z1788⟩,⟨(R u113 Z2946 113),Z7334,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩,⟨⟨Z967,Z5879,Z967,Z967⟩,⟨(R (R Z2055 u8 8) u48 48),Z6829,(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨(R u127 Z3162 127),(R Z7523 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨Z165,(R Z4936 u76 76),Z165,Z165⟩,⟨(R u90 Z1267 90),(R Z6186 u82 82),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2533 113),(R Z7089 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,(R (R Z7701 u46 46) u110 110),Z3465,Z3465⟩⟩,⟨⟨Z470,(R Z5212 u100 100),Z470,Z470⟩,⟨Z1497,Z6522,Z1497,Z1497⟩,⟨(R u113 Z2739 113),(R Z7229 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3699,(R (R Z7839 u46 46) u110 110),Z3699,Z3699⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z5614 u100 100),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1837,(R Z6746 u118 118),Z1837,Z1837⟩,⟨(R u90 Z3004 90),(R Z7375 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R Z4064 u76 76)⟩,⟨⟨Z984,Z5970,Z984,Z984⟩,⟨Z2131,Z6855,Z2131,Z2131⟩,⟨(R Z3225 u118 118),(R (R Z7544 u88 88) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4444⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23861 ok23861)
