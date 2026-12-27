import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s31120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 1044942872669356092) (lf 57349)) (node (lf 1466531) (lf 864776895462899740) (lf 1466531) (lf 1466531)) (node (lf 1695889) (lf 860288693293219852) (lf 1695889) (lf 1695889)) (node (lf 2040051) (lf 666607514862911496) (lf 2040051) (lf 2040051))) (node (node (lf 11342520455) (lf 1135007172595253302) (lf 11342520455) (lf 11342520455)) (node (lf 855780147877691534) (lf 7822284274044454305838) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 189124053745688) (lf 14965669924) (lf 189124053745688) (lf 189124053745688)) (node (lf 14020102025498287898684) (lf 828739301008506892) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 9731956877) (lf 9150404794865009737744) (lf 9731956877) (lf 9731956877)) (node (lf 16711688377) (lf 954868679756578880) (lf 16711688377) (lf 16711688377)) (node (lf 7315726437) (lf 945849386612178986) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 8560172037099036901396) (lf 3326221) (lf 3326221))) (node (node (lf 12550627467) (lf 102259682131992) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 138554572243056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772246187) (lf 909834889686761540) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 990883183661121574) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 89619861536784) (lf 8560280149878373056580) (lf 1335435)) (node (lf 100617059360903) (lf 119857237147676) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092925651) (lf 1004423672578670604) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 74770817613832) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 1597516) (lf 13624270987) (lf 13624270987)) (node (lf 11289920815357025861650) (lf 136351119769646) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810525) (lf 115461539381284) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 7748461250260765179916) (lf 909407) (lf 909407))) (node (node (lf 12013756563) (lf 1134986279256686608) (lf 12013756563) (lf 12013756563)) (node (lf 855786745484361882) (lf 119859653066816) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7449927751) (lf 122609103093808) (lf 7449927751) (lf 7449927751)) (node (lf 3440925) (lf 97859890708516) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230797) (lf 622616) (lf 121506572230797) (lf 121506572230797)) (node (lf 15503777927) (lf 860278797419986952) (lf 15503777927) (lf 15503777927)) (node (lf 1957999) (lf 909835982755938374) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 108856349261872) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 136350381572120) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468488) (lf 1135009371954053178) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995624981) (lf 122605479002132) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259417144) (lf 7453313342881852227592) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537246853) (lf 16913031292) (lf 10537246853) (lf 10537246853)) (node (lf 31339772796967) (lf 1080963973643862070) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135028616763703452) (lf 860285396503117862) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1827007) (lf 1044916484390027284) (lf 1827007) (lf 1827007))) (node (node (lf 117108525670547) (lf 837755296490422296) (lf 117108525670547) (lf 117108525670547)) (node (lf 516151) (lf 14362001484) (lf 516151) (lf 516151)) (node (lf 1621357445551800420) (lf 1004423675128807474) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3211559) (lf 909828284765110308) (lf 3211559) (lf 3211559))) (node (node (lf 1319067) (lf 1135024762163740696) (lf 1319067) (lf 1319067)) (node (lf 43435877294091) (lf 891817738707189768) (lf 43435877294091) (lf 43435877294091)) (node (lf 70926084186217) (lf 1004418179181199434) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342681) (lf 1062960569982206000) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11208351879) (lf 100066833752118) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 1117009267095699540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 990909030104334484) (lf 1004413777510744084) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980598971) (lf 8707745983091911983112) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706443) (lf 783718703803252752) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 9150449853951027707962) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 990883183862710310) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 7305739396888977145876) (lf 3162371) (lf 3162371))) (node (node (lf 31337759285257) (lf 119858042454040) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922720) (lf 9298122900026426048596) (lf 140750441922720) (lf 140750441922720)) (node (lf 136905372803241) (lf 1044936275599810616) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326259) (lf 1062957271447273508) (lf 3326259) (lf 3326259))) (node (node (lf 2214830105) (lf 6862972507520915324956) (lf 2214830105) (lf 2214830105)) (node (lf 59929625469003) (lf 1062924286098661384) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986896979) (lf 1044956072647655516) (lf 7986896979) (lf 7986896979)) (node (lf 3228009) (lf 7305793459875714990136) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 155655) (lf 3391869) (lf 990902974870536252) (lf 155655)) (node (lf 1315106069256880132) (lf 9150449837458353291292) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1728595) (lf 1004410478438940684) (lf 1728595) (lf 1728595)) (node (lf 16980582629) (lf 7453151213295266594824) (lf 16980582629) (lf 16980582629))) (node (node (lf 11342585993) (lf 13087752250) (lf 11342585993) (lf 11342585993)) (node (lf 8781505959233624260750) (lf 9298023799943902789678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357895706) (lf 101161445556260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050861) (lf 990868890009763852) (lf 17249050861) (lf 17249050861))) (node (node (lf 720655664502898824) (lf 864770298393133072) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33539064487979) (lf 1080969471202000960) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 105015306240048) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 8707754996888236507156) (lf 3490065) (lf 3490065))) (node (node (lf 1286173) (lf 1135009369000722456) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 105014501302310) (lf 1630279) (lf 1630279)) (node (lf 62129722662989) (lf 945863680263340100) (lf 62129722662989) (lf 62129722662989)) (node (lf 3195205) (lf 97860561813552) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 10939924496) (lf 8560199086184591867974) (lf 1089541)) (node (lf 6715398561535624495238) (lf 9298239962830412316700) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953375891) (lf 1062954524816015372) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 945830694041813000) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944059559947) (lf 14228414548) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550824083) (lf 837769591349788726) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 120952655151140) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 909804095509331980) (lf 2105583) (lf 2105583))) (node (node (lf 1220629) (lf 8855391997673941401616) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 9150666030031676768320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577798375) (lf 120952655151152) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 108856349163556) (lf 3359007) (lf 3359007))) (node (node (lf 121506572181645) (lf 963883575726948376) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637995717) (lf 105012487651336) (lf 15637995717) (lf 15637995717)) (node (lf 16175194347) (lf 1004418178912763974) (lf 16175194347) (lf 16175194347)) (node (lf 3408207) (lf 909834881834975280) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221666949) (lf 819744752848519196) (lf 13221666949) (lf 13221666949)) (node (lf 32438747488267) (lf 1080969474960392256) (lf 32438747488267) (lf 32438747488267)) (node (lf 5704818709) (lf 828743701672427540) (lf 5704818709) (lf 5704818709)) (node (lf 17249018089) (lf 8707691939896383438856) (lf 17249018089) (lf 17249018089))) (node (node (lf 1140973575) (lf 783705503086870544) (lf 1140973575) (lf 1140973575)) (node (lf 65424633258007) (lf 116560447045686) (lf 65424633258007) (lf 65424633258007)) (node (lf 778319) (lf 105014501015590) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 828743699055116308) (lf 8658067569) (lf 8658067569))) (node (node (lf 14295408773) (lf 963856087935844376) (lf 14295408773) (lf 14295408773)) (node (lf 1564855) (lf 16107044940) (lf 1564855) (lf 1564855)) (node (lf 136905372803303) (lf 882810542673657912) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244331) (lf 1062950674377408548) (lf 3244331) (lf 3244331))) (node (node (lf 1826977) (lf 16107044888) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 909801897895477256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111225898279995991999184944) (lf 1044946177043005514) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3473755) (lf 1044956066809086000) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13356032135) (lf 11275624524) (lf 13356032135) (lf 13356032135)) (node (lf 15839084684) (lf 16644374648) (lf 15839084684) (lf 15839084684)) (node (lf 118211661586583) (lf 990873288258060308) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 8117513223126915891208) (lf 16846250171) (lf 16846250171))) (node (node (lf 7600842263877932630150) (lf 1080956279210246160) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 1080966172667117626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 1062954526560845862) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 8560117993903508357140) (lf 3285391) (lf 3285391))) (node (node (lf 84626873552489231146975240) (lf 138549740404760) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 581699) (lf 138552693194836) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 107758515421244) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 1044946171204288548) (lf 3506487) (lf 3506487))) (node (node (lf 4362346521) (lf 95667980976156) (lf 4362346521) (lf 4362346521)) (node (lf 51132458639373) (lf 1004384090159480844) (lf 51132458639373) (lf 51132458639373)) (node (lf 7718199347) (lf 1062972122370768988) (lf 7718199347) (lf 7718199347)) (node (lf 3285391) (lf 8560172056890246201400) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1044956066809086012) (lf 1138821)) (node (lf 10847144907794593103878) (lf 10469605404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63228026216531) (lf 909832137485139980) (lf 63228026216531) (lf 63228026216531)) (node (lf 2040037) (lf 74770012209160) (lf 2040037) (lf 2040037))) (node (node (lf 5033271307) (lf 12886237248) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446929) (lf 116559910174766) (lf 62126769446929) (lf 62126769446929)) (node (lf 138003542139083) (lf 107758515421220) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 891789696731316236) (lf 1056891) (lf 1056891))) (node (node (lf 3422773267) (lf 8855301925681393827856) (lf 3422773267) (lf 3422773267)) (node (lf 32439015923739) (lf 7896161332227578953792) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638241477) (lf 6375833648) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 8707809040083765051412) (lf 3277077) (lf 3277077))) (node (node (lf 51129237020685) (lf 12885426200) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 630578720997998600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429734148749317144652) (lf 1004423676336767044) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3342661) (lf 1062947375842476080) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 1134996725959720976) (lf 8560280153176907939914) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 11678318638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929188018558074372242) (lf 81370236092436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 6789203534629336137736) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887797105876965343236) (lf 14362894422) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133603213598867) (lf 7822284278442500816950) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718491165) (lf 127558314950692) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 8560172032700990390284) (lf 2056431) (lf 2056431))) (node (node (lf 46731190542357) (lf 9150548910053085855760) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723839311901) (lf 13825065036) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 882803389875388466) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 127550328537124) (lf 3522847) (lf 3522847))) (node (node (lf 990879889489084556) (lf 963886874261880856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15637995657) (lf 860288693024784392) (lf 15637995657) (lf 15637995657)) (node (lf 16040943823) (lf 1044943978019749958) (lf 16040943823) (lf 16040943823)) (node (lf 3162451) (lf 1062957271447273520) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1543577607) (lf 981874339434151964) (lf 1543577607) (lf 1543577607)) (node (lf 10994736881380117200906) (lf 1376332) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510330785941) (lf 882810540257738772) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315186360) (lf 990866690986704904) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5301723147) (lf 954842291477086224) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 131953610063926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 1004411579695415334) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 909808493555744788) (lf 8657969217) (lf 8657969217))) (node (node (lf 5838675991) (lf 1134992876326060056) (lf 5838675991) (lf 5838675991)) (node (lf 70922862567473) (lf 1135039055815114828) (lf 70922862567473) (lf 70922862567473)) (node (lf 136904835915945) (lf 891813887665029176) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522863) (lf 120952453562404) (lf 3522863) (lf 3522863))) (node (node (lf 1826971) (lf 1135043453861691416) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212802) (lf 1004418174752014344) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194349) (lf 990907373118521426) (lf 16175194349) (lf 16175194349)) (node (lf 3318163) (lf 990889780730888242) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 138549740724348) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941189349415) (lf 100067235512366) (lf 26941189349415) (lf 26941189349415)) (node (lf 1108007568553853078) (lf 1044957719029415956) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727732019261) (lf 666609713080860684) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 26939175837705) (lf 7895990169053459496976) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524279136281) (lf 9298113878533520130106) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 882798991828877354) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 909808493555843092) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 1080959575597105176) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 131955757547606) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 122608834625596) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 1062977062656868388) (lf 3440955) (lf 3440955))) (node (node (lf 12953329809) (lf 819740899189112860) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 860278797688422412) (lf 1695823) (lf 1695823)) (node (lf 1990835) (lf 5460866824533992112136) (lf 1990835) (lf 1990835)) (node (lf 3482023) (lf 8707773031077955321912) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 8560181070686570725444) (lf 1138823)) (node (lf 127005338443943) (lf 113260167282716) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438002440724053245970) (lf 945832893937762316) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2072789) (lf 6789149491433807593480) (lf 2072789) (lf 2072789))) (node (node (lf 10403029131) (lf 1135012670153392192) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 117659421818926) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 122608834625572) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 1062926485121531916) (lf 1007727) (lf 1007727))) (node (node (lf 12013707411) (lf 963849490866470928) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 9298113881832055013440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 122608700391472) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 91262686642212) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280084) (lf 113254932774936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15503843527) (lf 1004384089891045384) (lf 15503843527) (lf 15503843527)) (node (lf 16175177957) (lf 1062957277017636932) (lf 16175177957) (lf 16175177957)) (node (lf 3260743) (lf 990893079265738800) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 107214597963800) (lf 8707908158857985982556) (lf 2483200005)) (node (lf 128105521160329) (lf 1116992774421282870) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241820755) (lf 860280997248581652) (lf 6241820755) (lf 6241820755)) (node (lf 9150697582724241866934) (lf 8707664918298619166728) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537246859) (lf 16107724912) (lf 10537246859) (lf 10537246859)) (node (lf 1466517) (lf 9298023804341949300790) (lf 1466517) (lf 1466517)) (node (lf 139103053717661) (lf 860280998456541222) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023647) (lf 81367081975828) (lf 2023647) (lf 2023647))) (node (node (lf 10182981044251920580612) (lf 138548129792016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1423205656265465884) (lf 14227767372) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 9076870068535266164902) (lf 909832140035276850) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 909824986230177828) (lf 3260709) (lf 3260709))) (node (node (lf 778273) (lf 1135023662652096536) (lf 778273) (lf 778273)) (node (lf 1908873) (lf 74773166522376) (lf 1908873) (lf 1908873)) (node (lf 16040714415) (lf 1062958370959122502) (lf 16040714415) (lf 16040714415)) (node (lf 3342675) (lf 1044943972181000240) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9597689991) (lf 1116982328255512604) (lf 9597689991) (lf 9597689991)) (node (lf 12550758539) (lf 13825802318) (lf 12550758539) (lf 12550758539)) (node (lf 14832804037) (lf 891794096455729172) (lf 14832804037) (lf 14832804037)) (node (lf 8255135803) (lf 7453367386077380771848) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956875) (lf 1116971880478343184) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 864793388137316410) (lf 135802102669479) (lf 135802102669479)) (node (lf 876647) (lf 945860936248999974) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 1062930883168043028) (lf 17249018097) (lf 17249018097))) (node (node (lf 12282159239) (lf 105564391079960) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268019740704) (lf 136353267253326) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16712016101) (lf 1004418177973239864) (lf 16712016101) (lf 16712016101)) (node (lf 3195187) (lf 909834881834975268) (lf 3195187) (lf 3195187))) (node (node (lf 1564815) (lf 92369446338588) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 1044940126038065160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952557) (lf 1044957723190165586) (lf 17248952557) (lf 17248952557)) (node (lf 3309923) (lf 8707908135768241799218) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1188963496839159814) (lf 12215148598) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 91277957943850287122137102) (lf 7822257252446690033710) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120885273) (lf 105014500835364) (lf 8120885273) (lf 8120885273)) (node (lf 14020102025499227553852) (lf 8117234002149041668108) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10035244966473436872716) (lf 819734302119346192) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16711622839) (lf 138550948364346) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 909832139498405930) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 1062930883168141332) (lf 3326217) (lf 3326217))) (node (node (lf 12550643867) (lf 954863182198259736) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565911115702338) (lf 131956025983066) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040943819) (lf 127558314950716) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 891803990382477350) (lf 3375425) (lf 3375425))) (node (node (lf 352291) (lf 7822257242551085383708) (lf 352291) (lf 352291)) (node (lf 13893197967) (lf 765688908842614796) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 630578718649188360) (lf 16846315699) (lf 16846315699)) (node (lf 3408249) (lf 891820483057057852) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 1062957271447273532) (lf 90117)) (node (lf 160531180961796) (lf 7822284264148849655836) (lf 160531180961796) (lf 160531180961796)) (node (lf 16174932113) (lf 1004403881369075724) (lf 16174932113) (lf 16174932113)) (node (lf 16980533461) (lf 6789068426640514777096) (lf 16980533461) (lf 16980533461))) (node (node (lf 92918464454789) (lf 864793393975787578) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664260774) (lf 7896071250339426730030) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 105015306240036) (lf 1794139) (lf 1794139)) (node (lf 16980599021) (lf 882782497342259212) (lf 16980599021) (lf 16980599021))) (node (node (lf 88520417976457) (lf 7084387473004291375120) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711622825) (lf 963875879145537600) (lf 16711622825) (lf 16711622825)) (node (lf 7047258181) (lf 1004418177033715754) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 8707745989688981749780) (lf 3375377) (lf 3375377))) (node (node (lf 14698111115) (lf 981886979388424216) (lf 14698111115) (lf 14698111115)) (node (lf 15369674949) (lf 138555109113976) (lf 15369674949) (lf 15369674949)) (node (lf 9224444023324234301610) (lf 909834883244310596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 8560172046994641551398) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 92369916657680) (lf 8707854102468317904964) (lf 1597579)) (node (lf 127005875364007) (lf 131951865233436) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211795902611) (lf 1044940126306500620) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 882780298319101960) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 13825761358) (lf 11476885643) (lf 11476885643)) (node (lf 12550856883) (lf 138550143057966) (lf 12550856883) (lf 12550856883)) (node (lf 68725718605909) (lf 115455096930340) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 8117396131735627300876) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161240211) (lf 113259361976336) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078634) (lf 131954281152576) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7986798663) (lf 115461539381296) (lf 7986798663) (lf 7986798663)) (node (lf 3473693) (lf 101158828245028) (lf 3473693) (lf 3473693))) (node (node (lf 88521223348365) (lf 131948912148504) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 1004393985495842824) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 120952453562416) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 136352529055768) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468488) (lf 105564391178304) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 46734814781461) (lf 860285395295158292) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130793) (lf 7748461248061741924360) (lf 16712130793) (lf 16712130793))) (node (node (lf 702640716170477700) (lf 1135043456478969976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 65424767508531) (lf 1116992771199696950) (lf 65424767508531) (lf 65424767508531)) (node (lf 138553297895580) (lf 1004400584578973734) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445859000902036996286) (lf 1062930883167944724) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14295408787) (lf 864776894657298456) (lf 14295408787) (lf 14295408787)) (node (lf 516143) (lf 1080981565829988428) (lf 516143) (lf 516143)) (node (lf 1621361843598311524) (lf 1044940128856637490) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309863) (lf 945857082320945188) (lf 3309863) (lf 3309863))) (node (node (lf 1319063) (lf 14630469656) (lf 1319063) (lf 1319063)) (node (lf 58829979639883) (lf 891787499385962504) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722695729) (lf 990902981514461258) (lf 62129722695729) (lf 62129722695729)) (node (lf 3359067) (lf 990907372917112880) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355835527) (lf 102265857007674) (lf 13355835527) (lf 13355835527)) (node (lf 15906201741) (lf 14362673238) (lf 15906201741) (lf 15906201741)) (node (lf 1761367) (lf 945860935041040404) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 8560181037701221892104) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222791) (lf 864783497096069136) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 9298023806540972556346) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 1004423674323501094) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 7453313349478921994260) (lf 3187075) (lf 3187075))) (node (node (lf 1677893641) (lf 1376280) (lf 1677893641) (lf 1677893641)) (node (lf 1153027620231119008) (lf 119860995244116) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175145129) (lf 1044957721445335096) (lf 16175145129) (lf 16175145129)) (node (lf 3359031) (lf 1044943972181000228) (lf 3359031) (lf 3359031))) (node (node (lf 2214830097) (lf 7084333436405832597532) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688525) (lf 1062972116733624328) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986896947) (lf 1044956066809110620) (lf 7986896947) (lf 7986896947)) (node (lf 3309929) (lf 7453367412465659838520) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 1062960569982206012) (lf 155659)) (node (lf 1368103) (lf 9298023790048298139676) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 891817738975625228) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980582613) (lf 7748299118475156291592) (lf 16980582613) (lf 16980582613))) (node (node (lf 756683911430455428) (lf 1135009371618508858) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737416622097) (lf 11677564974) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510733439179) (lf 122607894986788) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050845) (lf 1044912086343516172) (lf 17249050845) (lf 17249050845))) (node (node (lf 1204243) (lf 7822284257551779889168) (lf 1204243) (lf 1204243)) (node (lf 67624059232307) (lf 1116998268757835840) (lf 67624059232307) (lf 67624059232307)) (node (lf 6778560549) (lf 105015708942384) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 8117477200926966628372) (lf 3522833) (lf 3522833))) (node (node (lf 33537051025429) (lf 105558217064472) (lf 33537051025429) (lf 33537051025429)) (node (lf 47834057990151) (lf 107764958093380) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930637) (lf 1004418178778546244) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227973) (lf 882803388063301680) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 13087408144) (lf 8560280150977884684358) (lf 872488965)) (node (lf 8486322024707362447522) (lf 9298275991627431346204) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092909203) (lf 1062926485121916940) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 990866690986606600) (lf 16712130775) (lf 16712130775))) (node (node (lf 42332338626571) (lf 14228676692) (lf 42332338626571) (lf 42332338626571)) (node (lf 16308986035) (lf 7822257256844736544822) (lf 16308986035) (lf 16308986035)) (node (lf 68725718556749) (lf 122610311200804) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105567) (lf 1044912086343712780) (lf 2105567) (lf 2105567))) (node (node (lf 15944596496403) (lf 9150539902853831098384) (lf 15944596496403) (lf 15944596496403)) (node (lf 35738222026781) (lf 9298239982621621616704) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257863) (lf 122610311200816) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 111055640854564) (lf 3440927) (lf 3440927))) (node (node (lf 720662262378037388) (lf 13825064984) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277897) (lf 122604673695752) (lf 13356277897) (lf 13356277897)) (node (lf 16175194343) (lf 990900782491205702) (lf 16175194343) (lf 16175194343)) (node (lf 3457359) (lf 945863679390810160) (lf 3457359) (lf 3457359)))) (node (node (node (lf 882786900221427845) (lf 837759151358033948) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10994520702000933650442) (lf 1116998271979421760) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132995510293) (lf 1004403881905946644) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018041) (lf 882780298319200264) (lf 17249018041) (lf 17249018041))) (node (node (lf 3154255887) (lf 819734300642705424) (lf 3154255887) (lf 3154255887)) (node (lf 93694038668630720082395158) (lf 9150539923744552026166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827035) (lf 882810541465698342) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 81367887380500) (lf 8658067521) (lf 8658067521))) (node (node (lf 954848892909928580) (lf 981870486713761816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564847) (lf 16643981388) (lf 1564847) (lf 1564847)) (node (lf 16175145191) (lf 882806688410271800) (lf 16175145191) (lf 16175145191)) (node (lf 3260715) (lf 107756703416356) (lf 3260715) (lf 3260715))) (node (node (lf 1269911) (lf 16643981336) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 1004413776705437704) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242032) (lf 1044957722653294666) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3490139) (lf 1062970465587003440) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7305658333200028598407) (lf 116561320149076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15839084684) (lf 16912810108) (lf 15839084684) (lf 15839084684)) (node (lf 1108007568553951430) (lf 1004423673115541524) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 8560280116893024223240) (lf 16846119099) (lf 16846119099))) (node (node (lf 1187857) (lf 6715398548333900709904) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 1116994970222952506) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 1062972118746890278) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 8707691946493453205524) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 819750793317302296) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 9298276022413756923988) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 122608700391484) (lf 7315742795) (lf 7315742795)) (node (lf 3522871) (lf 1062960569982205988) (lf 3522871) (lf 3522871))) (node (node (lf 4362346513) (lf 8855220867485170778140) (lf 4362346513) (lf 4362346513)) (node (lf 59928551661581) (lf 105012755988492) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023667) (lf 1062977068226936936) (lf 2023667) (lf 2023667)) (node (lf 3375473) (lf 8707746009480191049784) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1062970465587003452) (lf 1204357)) (node (lf 10847144912192639614982) (lf 1080949679992700956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50033618214931) (lf 909804096918732812) (lf 50033618214931) (lf 50033618214931)) (node (lf 2040021) (lf 828737101985251336) (lf 2040021) (lf 2040021))) (node (node (lf 2885902347) (lf 13087801408) (lf 2885902347) (lf 2885902347)) (node (lf 1369129474381430800) (lf 8855392014166615818286) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 138003407855819) (lf 122608700391460) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 909804095509233676) (lf 1056879) (lf 1056879))) (node (node (lf 5570453523) (lf 9150449830861283524624) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 116561118134336) (lf 67623924949035) (lf 67623924949035)) (node (lf 1941733) (lf 107756703440944) (lf 1941733) (lf 1941733)) (node (lf 3293461) (lf 8560280123490093989908) (lf 3293461) (lf 3293461))) (node (node (lf 51131384569877) (lf 1080969471201902616) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504384708614) (lf 1004379691844468744) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788191944845590604) (lf 1044942878508122180) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162439) (lf 101159096746032) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 89620666875928) (lf 8707908148962381332554) (lf 1409392645)) (node (lf 101716168335497) (lf 1080959579355742254) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929206032956583854226) (lf 122605478903828) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 7231925392399170682888) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887797112474035109892) (lf 14631329882) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061901273685835922) (lf 7896071254737473241142) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839352759550854397980) (lf 129755190755364) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2056415) (lf 8560181039900245147660) (lf 2056415) (lf 2056415))) (node (node (lf 10182728842672787832836) (lf 119856431841296) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1423172670715281436) (lf 1080977167783411788) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16577781959) (lf 1004410480989077554) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 129749620228132) (lf 3178789) (lf 3178789))) (node (node (lf 990878240020267148) (lf 981901273039798296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1908933) (lf 828737104602660872) (lf 1908933) (lf 1908933)) (node (lf 16040943791) (lf 1044943972181205062) (lf 16040943791) (lf 16040943791)) (node (lf 3195219) (lf 909835981346619440) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2617319431) (lf 10469269532) (lf 2617319431) (lf 2617319431)) (node (lf 12550791339) (lf 131952670539852) (lf 12550791339) (lf 12550791339)) (node (lf 14295916741) (lf 882786897200971796) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 1044909887320457224) (lf 2056315) (lf 2056315))) (node (node (lf 3154239495) (lf 963849490866044944) (lf 3154239495) (lf 3154239495)) (node (lf 101717107957927) (lf 136351656640566) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 909832139229970470) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 945837291111579668) (lf 17249050873) (lf 17249050873))) (node (node (lf 5838921751) (lf 95668786282520) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241712) (lf 116562057658446) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638257833) (lf 1004411580903374904) (lf 15638257833) (lf 15638257833)) (node (lf 3211569) (lf 127550328635428) (lf 3211569) (lf 3211569))) (node (node (lf 1237135) (lf 783718704608559132) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 990896930509520904) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194345) (lf 1004423677276291154) (lf 16175194345) (lf 16175194345)) (node (lf 3514795) (lf 8117450195821876772914) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9739988966106397196292) (lf 11678277678) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 25841409253391) (lf 8855256906177794457646) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 1062954525352886292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889492541) (lf 666609713886167052) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 82208726765350394861289480) (lf 95667175669776) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 66524816023577) (lf 119859250413626) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 1004410480452206634) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 945837291111677972) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957988797898440714) (lf 837769590141796376) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1663171) (lf 136353804124246) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 111057050353724) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 828753594659766310) (lf 3506491) (lf 3506491))) (node (node (lf 105563922071696) (lf 100066027552796) (lf 105563922071696) (lf 105563922071696)) (node (lf 12322920488879339945998) (lf 747674510333100044) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 630578717038575624) (lf 16577880275) (lf 16577880275)) (node (lf 3506545) (lf 8707809059874974351416) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 8560199085085080240196) (lf 1204359)) (node (lf 100616656707719) (lf 116558702215196) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020455122562727954) (lf 1004418175020449804) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1876181) (lf 6789167505832317108232) (lf 1876181) (lf 1876181))) (node (node (lf 11476770955) (lf 1135012667535679552) (lf 11476770955) (lf 11476770955)) (node (lf 63225878470707) (lf 8855401021365870575662) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675162) (lf 111063492804644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 828739301277106188) (lf 1007711) (lf 1007711))) (node (node (lf 14161191059) (lf 9664299024) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 117660629778496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449944167) (lf 108864469516336) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 828753594659684388) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280076) (lf 116553870311448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13893165191) (lf 105012487553032) (lf 13893165191) (lf 13893165191)) (node (lf 16980517101) (lf 1062957271447494724) (lf 16980517101) (lf 16980517101)) (node (lf 3293511) (lf 1044936275599491120) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 107215269134360) (lf 4630683653) (lf 4630683653)) (node (lf 101166412513416) (lf 864793394311331898) (lf 101166412513416) (lf 101166412513416)) (node (lf 5704933445) (lf 1004396185324437524) (lf 5704933445) (lf 5704933445)) (node (lf 2039929) (lf 828737102253850632) (lf 2039929) (lf 2039929))) (node (node (lf 86321394720901) (lf 16644333688) (lf 86321394720901) (lf 86321394720901)) (node (lf 1515669) (lf 954863182198439990) (lf 1515669) (lf 1515669)) (node (lf 138553297944788) (lf 1004396186532397094) (lf 138553297944788) (lf 138553297944788)) (node (lf 2023615) (lf 828743699055018004) (lf 2023615) (lf 2023615))) (node (node (lf 10182981046450943836164) (lf 9150666003643397701648) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 1080980466318344268) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 909824987639660594) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 101159096746020) (lf 3309861) (lf 3309861))) (node (node (lf 221199) (lf 981902372551442456) (lf 221199) (lf 221199)) (node (lf 127556637982856) (lf 882810539452432392) (lf 127556637982856) (lf 127556637982856)) (node (lf 8855513644349823500462) (lf 1062972120894373958) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178841) (lf 1062958370958917680) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10134560903) (lf 1134996726765027356) (lf 10134560903) (lf 10134560903)) (node (lf 15772115115) (lf 963886879764824148) (lf 15772115115) (lf 15772115115)) (node (lf 121510330671253) (lf 1004411578487455764) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599027) (lf 7748515291257270468616) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956871) (lf 7084252365015470014480) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 7822284280641524072506) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 945847187588923430) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 7231925398996240449556) (lf 17249018049) (lf 17249018049))) (node (node (lf 14429642887) (lf 11274911768) (lf 14429642887) (lf 14429642887)) (node (lf 106115624272032) (lf 138552290541646) (lf 106115624272032) (lf 106115624272032)) (node (lf 136904835899561) (lf 990896933730746424) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227955) (lf 945863679390810148) (lf 3227955) (lf 3227955))) (node (node (lf 1826959) (lf 11275567132) (lf 1826959) (lf 1826959)) (node (lf 51132458688581) (lf 1044909887320743944) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248952553) (lf 1062964973599031378) (lf 17248952553) (lf 17248952553)) (node (lf 3342691) (lf 882806686598266936) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1188963496839159812) (lf 13087719478) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 91277957943849737030778894) (lf 102266258800686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8120868889) (lf 122606686879780) (lf 8120868889) (lf 8120868889)) (node (lf 14020102025499227422780) (lf 8559955859918876213260) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10035244966473436872712) (lf 7822239221555506102288) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 106115288719529) (lf 9298239979323086733370) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990819) (lf 909820589593149482) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 7305793440084505690132) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 12214255640) (lf 14698127515) (lf 14698127515)) (node (lf 11953868503918561476612) (lf 136354072559706) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040943787) (lf 891820491177246788) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 1062940778772693030) (lf 3408193) (lf 3408193))) (node (node (lf 417827) (lf 102265050841116) (lf 417827) (lf 417827)) (node (lf 16040714439) (lf 105012756086796) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 8117197971152999383048) (lf 16309182643) (lf 16309182643)) (node (lf 3424633) (lf 909834881834975292) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 990900775847247932) (lf 155653)) (node (lf 160535408844834) (lf 105563585773596) (lf 160535408844834) (lf 160535408844834)) (node (lf 1974417) (lf 882810539720867852) (lf 1974417) (lf 1974417)) (node (lf 2072819) (lf 666607515668217864) (lf 2072819) (lf 2072819))) (node (node (lf 9731907717) (lf 102265520750650) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664260750) (lf 105564793733166) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 122607492284452) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599005) (lf 909804095509135372) (lf 16980599005) (lf 16980599005))) (node (node (lf 9731940489) (lf 837748700628860944) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184553) (lf 981890277923455040) (lf 136902151184553) (lf 136902151184553)) (node (lf 7047258149) (lf 1004423674591936554) (lf 7047258149) (lf 7047258149)) (node (lf 3408145) (lf 8117459186528457113620) (lf 3408145) (lf 3408145))) (node (node (lf 14698373275) (lf 1080966172666970136) (lf 14698373275) (lf 14698373275)) (node (lf 14295801989) (lf 105012756471820) (lf 14295801989) (lf 14295801989)) (node (lf 1941613) (lf 1004413780731969604) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 93462515286058) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 107213659176976) (lf 8707908145663846449220) (lf 1335443)) (node (lf 127005338427527) (lf 136349911810076) (lf 127005338427527) (lf 127005338427527)) (node (lf 133605361361107) (lf 1044912086343999500) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 891787497708060680) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 13826023502) (lf 13624500363) (lf 13624500363)) (node (lf 12282388627) (lf 9150666020136072118318) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605901) (lf 122609640030244) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105595) (lf 8707691942095406694412) (lf 2105595) (lf 2105595))) (node (node (lf 14161436819) (lf 7896161305839299887120) (lf 14161436819) (lf 14161436819)) (node (lf 1126004372998078618) (lf 136352327729216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6912794663) (lf 122609640030256) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 4026925092) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682645) (lf 136347495530520) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 860280996443275272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 945864786217418822) (lf 7584210991) (lf 7584210991)) (node (lf 3375437) (lf 127550328635440) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000375941) (lf 138549404860440) (lf 10000375941) (lf 10000375941)) (node (lf 127555698237576) (lf 954868685393788992) (lf 127555698237576) (lf 127555698237576)) (node (lf 6241820741) (lf 801722103908155412) (lf 6241820741) (lf 6241820741)) (node (lf 16712130745) (lf 8117396129536604045320) (lf 16712130745) (lf 16712130745))) (node (node (lf 1171471) (lf 702640708586242064) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 1135007169977614390) (lf 30239992635415) (lf 30239992635415)) (node (lf 778331) (lf 860288695038050342) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 6789149498030877360148) (lf 2105473) (lf 2105473))) (node (node (lf 10537312389) (lf 85767007469592) (lf 10537312389) (lf 10537312389)) (node (lf 1581247) (lf 1117010363385823308) (lf 1581247) (lf 1581247)) (node (lf 1621361844068098150) (lf 1062954527366152242) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3162411) (lf 990893079265738788) (lf 3162411) (lf 3162411))) (node (node (lf 1319055) (lf 1117012562409111576) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385855918146) (lf 1004411577682149384) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 70926084153393) (lf 990902975072010314) (lf 70926084153393) (lf 70926084153393)) (node (lf 3391835) (lf 1044950569250865200) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208417415) (lf 105564391891008) (lf 11208417415) (lf 11208417415)) (node (lf 1392780) (lf 14631108698) (lf 1392780) (lf 1392780)) (node (lf 5839151175) (lf 945837291984273428) (lf 5839151175) (lf 5839151175)) (node (lf 16846315707) (lf 8117477194329896861704) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706439) (lf 92368641032208) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 963872580610654266) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 1044940128051331110) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 7748461254658811691028) (lf 3219847) (lf 3219847))) (node (node (lf 3825410069) (lf 131952670539800) (lf 3825410069) (lf 3825410069)) (node (lf 1597507) (lf 131955623329876) (lf 1597507) (lf 1597507)) (node (lf 16712016041) (lf 1062954527768805432) (lf 16712016041) (lf 16712016041)) (node (lf 3424567) (lf 945866977925742628) (lf 3424567) (lf 3424567))) (node (node (lf 4362346525) (lf 7600842270470639566876) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710733) (lf 860268902083624972) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255332435) (lf 1044957723861254236) (lf 8255332435) (lf 8255332435)) (node (lf 3342697) (lf 7748515317645549535288) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 990907372917112892) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 927827290380402716) (lf 30239724199943) (lf 30239724199943)) (node (lf 63227757764691) (lf 891789698409218060) (lf 63227757764691) (lf 63227757764691)) (node (lf 2072825) (lf 8117233999950018412552) (lf 2072825) (lf 2072825))) (node (node (lf 1138699) (lf 105558217089088) (lf 1138699) (lf 1138699)) (node (lf 62126769446959) (lf 113261375242286) (lf 62126769446959) (lf 62126769446959)) (node (lf 138003542139091) (lf 12818284580) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980484317) (lf 828739301008605196) (lf 16980484317) (lf 16980484317))) (node (node (lf 3422724115) (lf 7896071233846752313360) (lf 3422724115) (lf 3422724115)) (node (lf 33539064422427) (lf 1135012667535753280) (lf 33539064422427) (lf 33539064422427)) (node (lf 15906709733) (lf 122607894986800) (lf 15906709733) (lf 15906709733)) (node (lf 3178773) (lf 8560199058696801173524) (lf 3178773) (lf 3178773))) (node (node (lf 33537319477269) (lf 963875879145439256) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027736550504854511682) (lf 127556167467103) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110016824881924623630630988) (lf 990899682979577924) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3260741) (lf 990889780730806320) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 1080953530431176720) (lf 8707854103567829532742) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 837765199477293102) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929206034056162730178) (lf 1062972117002059788) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 1044909887320358920) (lf 16712130743) (lf 16712130743))) (node (node (lf 42333143965709) (lf 1117009268907638868) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308920467) (lf 9150422830154240180278) (lf 16308920467) (lf 16308920467)) (node (lf 51132995575837) (lf 127556167467044) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105535) (lf 1062926485121630220) (lf 2105535) (lf 2105535))) (node (node (lf 46731190509587) (lf 117657408552976) (lf 46731190509587) (lf 46731190509587)) (node (lf 68723839311931) (lf 9298276011418640646208) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257831) (lf 127556167467056) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 115454224236580) (lf 3473695) (lf 3473695))) (node (node (lf 8117288054694580748428) (lf 1117005965339246616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1908935) (lf 860285394489851912) (lf 1908935) (lf 1908935)) (node (lf 16175194319) (lf 990900776048754758) (lf 16175194319) (lf 16175194319)) (node (lf 3490127) (lf 990899676335603760) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1105927) (lf 864780749122306076) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318601250) (lf 1135012670488936512) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121510330785989) (lf 105013293056020) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712016057) (lf 891787497708158984) (lf 16712016057) (lf 16712016057))) (node (node (lf 5301739535) (lf 864770297587499024) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 9298113876334496874550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827031) (lf 882796792805621798) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 882786895388868628) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237015) (lf 10469212184) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 16912449612) (lf 1581121) (lf 1581121)) (node (lf 132506789404841) (lf 1004410481391730744) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359023) (lf 108856349261860) (lf 3359023) (lf 3359023))) (node (node (lf 1269903) (lf 16912449560) (lf 1269903) (lf 1269903)) (node (lf 120410416439435) (lf 945860934235734024) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323209264) (lf 1062960569982378058) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3539291) (lf 1062977062656868400) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 119858043052122) (lf 1122313) (lf 1122313)) (node (lf 1933452) (lf 6863008546213539004462) (lf 1933452) (lf 1933452)) (node (lf 999917328870719638) (lf 1044940126843371540) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 8707854069482969071624) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 26939175854093) (lf 7084333429808762830864) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737953558553) (lf 113262180548666) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 105014769352746) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 882786895388966932) (lf 3326211) (lf 3326211))) (node (node (lf 3959660571) (lf 864786790262095896) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 119861129461846) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 108864469516348) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 1044956066809085988) (lf 3359035) (lf 3359035))) (node (node (lf 10805813393) (lf 9297942725255005323292) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468941) (lf 76972189581324) (lf 59929625468941) (lf 59929625468941)) (node (lf 2056435) (lf 1062977062656868447) (lf 2056435) (lf 2056435)) (node (lf 3408241) (lf 8707755016679445807160) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1062977062656868412) (lf 1335429)) (node (lf 100617059377319) (lf 1116978477548535836) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020456222141603906) (lf 1004413776973873164) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980418773) (lf 74770817515528) (lf 16980418773) (lf 16980418773))) (node (node (lf 5033517067) (lf 1080969474624847936) (lf 5033517067) (lf 5033517067)) (node (lf 1369155863667154990) (lf 9150539919346505515054) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 120410684874907) (lf 108864469516324) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 990868890009862156) (lf 1056863) (lf 1056863))) (node (node (lf 10134659219) (lf 927820693310636048) (lf 10134659219) (lf 10134659219)) (node (lf 94902964506261946789871642) (lf 8855392024062220468288) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15906676933) (lf 107764957872176) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 8707854076080038838292) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569869) (lf 1116998268757737496) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821735768159698950) (lf 860268901815189512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 1044942872669577284) (lf 16175177963) (lf 16175177963)) (node (lf 3211591) (lf 882806686598234160) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 85766403489816) (lf 8560280157574954451026) (lf 2483134469)) (node (lf 128105521160359) (lf 864791195288076342) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206034056095482002) (lf 860278798225293332) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 7453286321284087955464) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321394720907) (lf 1135026963804553306) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416606357) (lf 105565330604086) (lf 12416606357) (lf 12416606357)) (node (lf 121510733455517) (lf 129749620613156) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056383) (lf 8560280119092047478796) (lf 2056383) (lf 2056383))) (node (node (lf 83418980732527781374738436) (lf 131951059927056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1423205656265465914) (lf 963886874261880908) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16577781927) (lf 891817741525762098) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 97860561813540) (lf 3195173) (lf 3195173))) (node (node (lf 990879889489035404) (lf 14227767320) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613961) (lf 1004403881100640264) (lf 1613961) (lf 1613961)) (node (lf 16040911055) (lf 1044957722384859206) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 945864778902454320) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4764803079) (lf 10940022812) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 136350717116492) (lf 11745452171) (lf 11745452171)) (node (lf 117112149942421) (lf 1004410478975811604) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 1062924286098374664) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723143) (lf 9663873040) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669491) (lf 138550679928886) (lf 135802102669491) (lf 135802102669491)) (node (lf 942181) (lf 909818390569893926) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 990873288056373268) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282159251) (lf 100066832859160) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 117661569302606) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175145189) (lf 909828286174543928) (lf 16175145189) (lf 16175145189)) (node (lf 3244337) (lf 129749620326436) (lf 3244337) (lf 3244337))) (node (node (lf 1564823) (lf 837761900137103388) (lf 1564823) (lf 1564823)) (node (lf 1053955576127045770) (lf 990866691188293640) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 141303419347177) (lf 1044950575089516626) (lf 141303419347177) (lf 141303419347177)) (node (lf 3162467) (lf 8560172053591711318066) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1188959098322862084) (lf 13087653934) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 61026049810471) (lf 7084387489496965791790) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120885333) (lf 1062930883168428052) (lf 8120885333) (lf 8120885333)) (node (lf 68726792364093) (lf 6789068428839538032652) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10035172900632860393480) (lf 9150368766067990708240) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12953526455) (lf 131953878499386) (lf 12953526455) (lf 12953526455)) (node (lf 1925315) (lf 891817740988891178) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 990873288056471572) (lf 3260681) (lf 3260681))) (node (node (lf 10537361555) (lf 864791188308672536) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 138552827412566) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 120959097602108) (lf 15906726091) (lf 15906726091)) (node (lf 3277117) (lf 91263492030502) (lf 3277117) (lf 3277117))) (node (node (lf 303139) (lf 9150404801462079504412) (lf 303139) (lf 303139)) (node (lf 13893198023) (lf 1004393985764278284) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 630578717843881992) (lf 16577880243) (lf 16577880243)) (node (lf 3539313) (lf 8560280143281303289912) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 8560235113882099269700) (lf 1597575)) (node (lf 127005875314855) (lf 9298113862040845713436) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222074355730) (lf 990896930777956364) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461781422292) (lf 8117333079141820743688) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 13624254603) (lf 116553870311459) (lf 13624254603) (lf 13624254603)) (node (lf 11289668611578869858322) (lf 119858445107246) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956933029609626) (lf 111057050353700) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 7231952416195958210572) (lf 974959) (lf 974959))) (node (node (lf 12013723795) (lf 1080943082922934288) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 8855401031261475225664) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274567) (lf 122608834625584) (lf 7047274567) (lf 7047274567)) (node (lf 3277083) (lf 91263491948580) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 117653516156952) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503909063) (lf 74773166325768) (lf 15503909063) (lf 15503909063)) (node (lf 16980484325) (lf 1062972120760156228) (lf 16980484325) (lf 16980484325)) (node (lf 3342663) (lf 1062950674377408560) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 1335320) (lf 4630814725) (lf 4630814725)) (node (lf 127555698237606) (lf 102265856294970) (lf 127555698237606) (lf 127555698237606)) (node (lf 5704933397) (lf 105013292957716) (lf 5704933397) (lf 5704933397)) (node (lf 8658034793) (lf 7231952413996934955016) (lf 8658034793) (lf 8658034793))) (node (node (lf 9731940485) (lf 16644595832) (lf 9731940485) (lf 9731940485)) (node (lf 12349489300) (lf 963870381587398710) (lf 12349489300) (lf 12349489300)) (node (lf 121510666338460) (lf 105014500917286) (lf 121510666338460) (lf 121510666338460)) (node (lf 1958111) (lf 81367887282196) (lf 1958111) (lf 1958111))) (node (node (lf 10182981046451145187332) (lf 92369445945368) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 532543) (lf 1117009263874179148) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 945860937054306354) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326245) (lf 882806686598234148) (lf 3326245) (lf 3326245))) (node (node (lf 778267) (lf 14362001432) (lf 778267) (lf 778267)) (node (lf 50033081294923) (lf 882780300131205128) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 945866985240674378) (lf 1974385) (lf 1974385)) (node (lf 3211609) (lf 990902974870536240) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11208302727) (lf 95668787241006) (lf 11208302727) (lf 11208302727)) (node (lf 15771984011) (lf 14228455508) (lf 15771984011) (lf 15771984011)) (node (lf 14832803989) (lf 909832138022010900) (lf 14832803989) (lf 14832803989)) (node (lf 16980599019) (lf 8117450172732132589576) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745239183) (lf 702640711807500304) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418983) (lf 105565599039546) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 1004418176765280294) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 828743699323617300) (lf 17248952513) (lf 17248952513))) (node (node (lf 14429905047) (lf 113260972589080) (lf 14429905047) (lf 14429905047)) (node (lf 140750441922744) (lf 8043744303011894837332) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241449) (lf 990893079467360312) (lf 15638241449) (lf 15638241449)) (node (lf 3277107) (lf 990899676335603748) (lf 3277107) (lf 3277107))) (node (node (lf 8191210140627507527822) (lf 1116985077034582044) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710789) (lf 1044957718224109576) (lf 59928551710789) (lf 59928551710789)) (node (lf 1153054011731837160) (lf 1062964968028889170) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3178857) (lf 990893079265771576) (lf 3178857) (lf 3178857)))) (node (node (node (lf 92918464454791) (lf 1116992774085738550) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218744414351) (lf 9297996778346138517550) (lf 96218744414351) (lf 96218744414351)) (node (lf 189124053745748) (lf 105014769303588) (lf 189124053745748) (lf 189124053745748)) (node (lf 114852675792889672121417788) (lf 76969035464716) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10035244966473436856328) (lf 100065222246416) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 136901614297257) (lf 9298276008120105762874) (lf 136901614297257) (lf 136901614297257)) (node (lf 1597603) (lf 1004413778987139114) (lf 1597603) (lf 1597603)) (node (lf 3244301) (lf 7453367392674450538516) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 1080963973643681816) (lf 12550627475) (lf 12550627475)) (node (lf 11953940561512599404548) (lf 138553095848026) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250187) (lf 891820484734795844) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 7231952430489609371686) (lf 3440961) (lf 3440961))) (node (node (lf 1368227) (lf 8855274910680699322396) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 860285394758287372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582643) (lf 8559919828922833928200) (lf 16980582643) (lf 16980582643)) (node (lf 3449251) (lf 945863679390810172) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 1044943972181000252) (lf 90119)) (node (lf 1315106069256880132) (lf 8855301932278463594524) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16107815056) (lf 882782499154460684) (lf 16107815056) (lf 16107815056)) (node (lf 1990869) (lf 7231790284410349322248) (lf 1990869) (lf 1990869))) (node (node (lf 11342520453) (lf 12483584058) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664227982) (lf 9150449847353957941294) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104575551798932480008470554) (lf 105015708942372) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067180253) (lf 945832893064970252) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805715085) (lf 102264245534736) (lf 10805715085) (lf 10805715085)) (node (lf 1116998273120780456) (lf 12885524544) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7315693637) (lf 1044940128319766570) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 8560181044298291658772) (lf 3457297) (lf 3457297))) (node (node (lf 8043618171440365453450) (lf 1116994970222805016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026937276495052932) (lf 12818571300) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129722712141) (lf 945863686705791044) (lf 62129722712141) (lf 62129722712141)) (node (lf 3178821) (lf 882798990016774186) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 864780748316999696) (lf 8117477228414757322822) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 138548935098396) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410819158163) (lf 1044957718492545036) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130803) (lf 909801896485978120) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 1135020366734786638) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 7084387493895012302902) (lf 16308953267) (lf 16308953267)) (node (lf 51133398229021) (lf 120959097602084) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105591) (lf 882782497342455820) (lf 2105591) (lf 2105591))) (node (node (lf 7748434236364146507923) (lf 116557896908816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998013082) (lf 138551351017536) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040927463) (lf 120959097602096) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 107756703318052) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682637) (lf 138546787221528) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630405) (lf 1004396184519131144) (lf 1630405) (lf 1630405)) (node (lf 7449731119) (lf 945864779774967878) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 891820483057057840) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221601413) (lf 92369916755996) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 12886278208) (lf 1400875) (lf 1400875)) (node (lf 6241820693) (lf 860288693830090772) (lf 6241820693) (lf 6241820693)) (node (lf 136905775456441) (lf 8560117987306438590472) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140973579) (lf 92368640606224) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258023) (lf 113261912113206) (lf 65424633258023) (lf 65424633258023)) (node (lf 778327) (lf 1004403883113906214) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 8707628896098669903892) (lf 8658067577) (lf 8658067577))) (node (node (lf 14295474325) (lf 927827290380009496) (lf 14295474325) (lf 14295474325)) (node (lf 1564859) (lf 14630469708) (lf 1564859) (lf 1564859)) (node (lf 1621361844068098148) (lf 1062947375842844722) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3195179) (lf 1044936275599491108) (lf 3195179) (lf 3195179))) (node (node (lf 1564833) (lf 1135026961187029016) (lf 1564833) (lf 1564833)) (node (lf 99739700883462732043010058) (lf 909832137216704520) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577380161132323242088) (lf 1004423676739420234) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440987) (lf 1062964968028782640) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355901063) (lf 107215269986368) (lf 13355901063) (lf 13355901063)) (node (lf 1933482) (lf 16107503728) (lf 1933482) (lf 1933482)) (node (lf 135804116164807) (lf 1004418175557320724) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 8560199052099731406856) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892968591) (lf 11275468816) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 12482871354) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 1044926379995160614) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 8117396136133673811988) (lf 3260675) (lf 3260675))) (node (node (lf 3825410057) (lf 136350717116440) (lf 3825410057) (lf 3825410057)) (node (lf 565315) (lf 136353669906516) (lf 565315) (lf 565315)) (node (lf 9150666052579048063144) (lf 107764957872188) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473719) (lf 990902974870536228) (lf 3473719) (lf 3473719))) (node (node (lf 2214797329) (lf 7822203199355556839452) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468997) (lf 666609717040283660) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255332403) (lf 1062970465587028060) (lf 8255332403) (lf 8255332403)) (node (lf 3244397) (lf 8117450199120411656248) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1044950569250865212) (lf 1106053)) (node (lf 56628540203047) (lf 963856087936237596) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834460741651) (lf 1004411577950584844) (lf 47834460741651) (lf 47834460741651)) (node (lf 16711983317) (lf 8707529810309797806088) (lf 16711983317) (lf 16711983317))) (node (node (lf 2885787659) (lf 954868679756505152) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688721) (lf 9150512897748741242926) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510733439131) (lf 107764957872164) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606910172) (lf 882782497342357516) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5570207763) (lf 105562780467216) (lf 5570207763) (lf 5570207763)) (node (lf 67624059232299) (lf 113262583201856) (lf 67624059232299) (lf 67624059232299)) (node (lf 1908965) (lf 12818284592) (lf 1908965) (lf 1908965)) (node (lf 3195157) (lf 8707773011286746021908) (lf 3195157) (lf 3195157))) (node (node (lf 33537050976269) (lf 981890277923356696) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027664488512300269574) (lf 860264503768612872) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314408036) (lf 990899676537126980) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293509) (lf 1044932977064558640) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 1116982327450206224) (lf 8707908146763358076998) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 864786797241565230) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043744303020015894674) (lf 105013292859412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 1062924286098276360) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887580933094851559428) (lf 14362632278) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133602945163411) (lf 864791189114060854) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718556701) (lf 127550328922148) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 7453367388276404027404) (lf 2056439) (lf 2056439))) (node (node (lf 15944596496389) (lf 8855401004873196158992) (lf 15944596496389) (lf 15944596496389)) (node (lf 68723570860061) (lf 954876376337989708) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 882810542271004722) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 120952453464100) (lf 3490079) (lf 3490079))) (node (node (lf 990879889489084564) (lf 1135020364117164056) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630345) (lf 801715506838388744) (lf 1630345) (lf 1630345)) (node (lf 16175194287) (lf 1004423676470984774) (lf 16175194287) (lf 16175194287)) (node (lf 3539279) (lf 1044942872669356080) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1006706695) (lf 927831143905607708) (lf 1006706695) (lf 1006706695)) (node (lf 10994736874783047434250) (lf 113260972589132) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832804051) (lf 122605479100436) (lf 14832804051) (lf 14832804051)) (node (lf 141303956185273) (lf 909801896486076424) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3154239499) (lf 79169937670160) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407855638) (lf 119858981978166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 1004410480183771174) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 891794094777827348) (lf 8658034753) (lf 8658034753))) (node (node (lf 3691192343) (lf 1116978477548142616) (lf 3691192343) (lf 3691192343)) (node (lf 35738222010417) (lf 1117024657037197388) (lf 35738222010417) (lf 35738222010417)) (node (lf 16712016103) (lf 891817741928415288) (lf 16712016103) (lf 16712016103)) (node (lf 3457327) (lf 115454224334884) (lf 3457327) (lf 3457327))) (node (node (lf 1564827) (lf 1117024657037197336) (lf 1564827) (lf 1564827)) (node (lf 129207314768011) (lf 945830694914506760) (lf 129207314768011) (lf 129207314768011)) (node (lf 132507192107241) (lf 1062972121162809418) (lf 132507192107241) (lf 132507192107241)) (node (lf 3178845) (lf 882803388063383602) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13745036271623) (lf 1376419) (lf 13745036271623) (lf 13745036271623)) (node (lf 1433647) (lf 7084369475098456277038) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 1044916484390510612) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 8707908112678497615880) (lf 2072701) (lf 2072701))) (node (node (lf 26939175854089) (lf 7822203192758487072784) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524816023607) (lf 116560715481146) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892547) (lf 882810541734133802) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 891794094777925652) (lf 3178761) (lf 3178761))) (node (node (lf 6107144219) (lf 11677319192) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 9150566962934502342742) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 108858027065404) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 1062970465587003428) (lf 3391803) (lf 3391803))) (node (node (lf 12953329821) (lf 7084369465202851627036) (lf 12953329821) (lf 12953329821)) (node (lf 12249052438445024641036) (lf 122604942032908) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1990867) (lf 1062977070374420584) (lf 1990867) (lf 1990867)) (node (lf 3457393) (lf 8117477220718175928376) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 8117459212916736180292) (lf 1597573)) (node (lf 96218610196615) (lf 1134992876326453276) (lf 96218610196615) (lf 96218610196615)) (node (lf 102157552558725185994768402) (lf 945860934504169484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2072805) (lf 882780298319003656) (lf 2072805) (lf 2072805))) (node (node (lf 9597722763) (lf 1116999922857476160) (lf 9597722763) (lf 9597722763)) (node (lf 1369155863667154960) (lf 8043744282121173909550) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 9224371956933029675210) (lf 108858027065380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 1044912086343614476) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 954842291477512208) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 9150539929242110165056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876165) (lf 107758515421232) (lf 1876165) (lf 1876165)) (node (lf 3375385) (lf 8707908119275567382548) (lf 3375385) (lf 3375385))) (node (node (lf 85835946946058649289785356) (lf 1135012667535654936) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14430101703) (lf 666607518017028104) (lf 14430101703) (lf 14430101703)) (node (lf 16980484331) (lf 1044957722250641476) (lf 16980484331) (lf 16980484331)) (node (lf 3227975) (lf 909828284765110320) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 100066497314840) (lf 8707908153360427843666) (lf 4630618117)) (node (lf 128104447402121) (lf 12215189558) (lf 128104447402121) (lf 128104447402121)) (node (lf 1744981) (lf 1004393986301149204) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 8117369107938839773192) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940491) (lf 16107462768) (lf 9731940491) (lf 9731940491)) (node (lf 1515699) (lf 8855301946572114755638) (lf 1515699) (lf 1515699)) (node (lf 139103053766813) (lf 129757338239012) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 8707908114877520871436) (lf 2023663) (lf 2023663))) (node (node (lf 10182981046451145187346) (lf 136349106503696) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1423205656064114716) (lf 981901273039798348) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15503777959) (lf 1004411580500721714) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 882803388063301668) (lf 3227941) (lf 3227941))) (node (node (lf 270351) (lf 1117009263874179096) (lf 270351) (lf 270351)) (node (lf 15637979273) (lf 105012487749640) (lf 15637979273) (lf 15637979273)) (node (lf 16040911023) (lf 1062958376529264710) (lf 16040911023) (lf 16040911023)) (node (lf 3293523) (lf 990900775847247920) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4765048839) (lf 13087506460) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 138549740404812) (lf 15772016811) (lf 15772016811)) (node (lf 14295916693) (lf 891817739512496148) (lf 14295916693) (lf 14295916693)) (node (lf 8389615675) (lf 7305793433487435923464) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301985295) (lf 1080943082922508304) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 9150666024534118629430) (lf 101717107859607) (lf 101717107859607)) (node (lf 827459) (lf 1004413778718703654) (lf 827459) (lf 827459)) (node (lf 17249050817) (lf 1044916484390125588) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429642899) (lf 102265856147480) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288176160) (lf 119860592590926) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 132506789388457) (lf 945857083193573432) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162419) (lf 891820483057057828) (lf 3162419) (lf 3162419))) (node (node (lf 1826967) (lf 864783497901375516) (lf 1826967) (lf 1826967)) (node (lf 1053962173196812426) (lf 1004423672310235144) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175177961) (lf 1044950569250971730) (lf 16175177961) (lf 16175177961)) (node (lf 3260771) (lf 8707746006181656166450) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1188963496369373188) (lf 878307492667850806) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 91277957943850287122169870) (lf 837765193303277614) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167513) (lf 1062972117538930708) (lf 5839167513) (lf 5839167513)) (node (lf 14020102025499227553884) (lf 666609714691473420) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10035244958226898321416) (lf 7084369458605781860368) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12416639145) (lf 136351925076026) (lf 12416639145) (lf 12416639145)) (node (lf 1925283) (lf 1004411579963850794) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 1044916484390223892) (lf 3293449) (lf 3293449))) (node (node (lf 10537361547) (lf 100060658843672) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 9298276023513268551766) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 127556167467068) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 882796790993518630) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 7084387479601361141788) (lf 319523) (lf 319523)) (node (lf 16040714443) (lf 860280996711710732) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 6789032397843495747592) (lf 16846315731) (lf 16846315731)) (node (lf 3252619) (lf 8707854095871248138296) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 8707809066472044118084) (lf 1204363)) (node (lf 127004935774343) (lf 117658213859356) (lf 127004935774343) (lf 127004935774343)) (node (lf 120410953392339) (lf 990868890211549196) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 828737101985349640) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 1335372) (lf 11476787339) (lf 11476787339)) (node (lf 11289920813158002606098) (lf 131953073193006) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956382669815962) (lf 122609103093796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 7453313345080875483148) (lf 974943) (lf 974943))) (node (node (lf 14161207443) (lf 1116971880478769168) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 9150548936441364922432) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274535) (lf 111063492804656) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 93461709930532) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230805) (lf 119852807847960) (lf 121506572230805) (lf 121506572230805)) (node (lf 14430036103) (lf 122604673597448) (lf 14430036103) (lf 14430036103)) (node (lf 1135039063399416036) (lf 909835989198389318) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162443) (lf 107756703416368) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 1597464) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580040) (lf 12483625018) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132995625029) (lf 81370236190740) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121032761) (lf 7305739390291907379208) (lf 8121032761) (lf 8121032761))) (node (node (lf 10537279629) (lf 16912769148) (lf 10537279629) (lf 10537279629)) (node (lf 1499191) (lf 12214435894) (lf 1499191) (lf 1499191)) (node (lf 138553297944732) (lf 122606686961702) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958079) (lf 882786895388770324) (lf 1958079) (lf 1958079))) (node (node (lf 10537312403) (lf 819740897712504856) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 981902372551442508) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 1004418177570586674) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 891813885987192868) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572614215221262) (lf 1117010363385823256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829174317131) (lf 1004410478170505224) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856946281) (lf 945866978798223434) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277145) (lf 1044946171204288560) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13355786375) (lf 107214062026798) (lf 13355786375) (lf 13355786375)) (node (lf 102816082649227) (lf 1080980470076670036) (lf 102816082649227) (lf 102816082649227)) (node (lf 14295802005) (lf 909808494965243924) (lf 14295802005) (lf 14295802005)) (node (lf 16980599003) (lf 8560172030501967134728) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222795) (lf 85771570872336) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418967) (lf 8855301948771138011194) (lf 135801968418967) (lf 135801968418967)) (node (lf 942115) (lf 990896932522786854) (lf 942115) (lf 942115)) (node (lf 1157563659344281792) (lf 7231952420594004721684) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 963870385950048390) (lf 116559507521560) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231119008) (lf 117661971955796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712081641) (lf 1044940129259290680) (lf 16712081641) (lf 16712081641)) (node (lf 3309875) (lf 1044942872669356068) (lf 3309875) (lf 3309875))) (node (node (lf 1318945) (lf 1134999475544096796) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 1062954524547579912) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 1062972121699680338) (lf 1990771) (lf 1990771)) (node (lf 3211625) (lf 1044936275599523896) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9731907719) (lf 1116999922186387510) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971431) (lf 864786791067549742) (lf 131403384971431) (lf 131403384971431)) (node (lf 189121772027928) (lf 12818186276) (lf 189121772027928) (lf 189121772027928)) (node (lf 14020088513050138345532) (lf 801717702841630732) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 79724190736521) (lf 8855256889685120040976) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526441) (lf 927847081589702720) (lf 12953526441) (lf 12953526441)) (node (lf 8929278100447367282850) (lf 945860936517435434) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 8117450179329202356244) (lf 3293453) (lf 3293453))) (node (node (lf 14698111123) (lf 864793387331960856) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 136355548954736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 1004411581708681284) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 882796790993616934) (lf 3473729) (lf 3473729))) (node (node (lf 1400995) (lf 9150422815860589019164) (lf 1400995) (lf 1400995)) (node (lf 1974479) (lf 1004400582834143244) (lf 1974479) (lf 1974479)) (node (lf 16712098005) (lf 666607514057605128) (lf 16712098005) (lf 16712098005)) (node (lf 3473785) (lf 990899676335603772) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p31120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca639881be8e3b1cac0df46ed8e5206fa0b9c71d02e50036376800c8dd71bac00646e78dce0032370c6e100194506024845b070d0c5619f831486330cfc18c431b867e0c6a1e3c36b078d0f161b583c488370db420d512b86de44aa83dc4cb20f5447e1a3911e86bf0d141af510183fa440281ec36f2079442e0ff910aa1ef0d1c87b510786ea441a86cc56f21b142d61b990b4a16f0dcc85b50bf8bf642fa856c373215944fe2848208a1670dcc85950a386d2428a83ec34b20f941ce1a3907285070d2c141428986960a221fec4cf07f9449e1b9903c892f132c24b438786de0e1a1ecc37307b10f4e1b983d287a30dcc1e842e386920b8a173c34905cd0ba61a482e8885b0dd42164329868e0ca2191c34706450c861a38320845f07f4117422b83fa08aa118c1fd046110d61ba8434885f0dd4217422983fa08a2239c4cd08e511c6266847088df133423742e186920b82172c34905c9413e06f904e85670804159426183fe09821d2c37107490f561b983d487af0dcc1eb443386ea10ca235c4cd08d511b6266846c86bb0d141ae435b868a0d6a24fc4cb093d126e265849a8933132c24c449d89961272825c373209544261b89126a1ff0dd487f44fd89fa4422846c1ef219d42262669088a0f30d24846505f83fa41e23fec04920bd1c663fe8718a27b0a0407180dd011544ee01d837ea27304ec869837e8ecb1ff43b2513780c2077289ac5af0bb944ce1298320a26305e40d5512f821a28e2896c1ef06c144ae28a8386a0f7060c83d512980ba01a41dd512780d214dc1d2512581c6037c013437f86ce0dfa891c4ef003a08b2890c34b01ba41f2393c7850e4d447e3308322a23b11d4531511b88f611d44de51198b5616a427f47fb8ffa1fea88ad11512b20bbc4aa511585e60bc451a4dfb817e06ca6f8d1151bf6064c0ca8df09bf738340c78dfaa22f14b42b351159c0a37e40c88e50a2270174020808a94730d9c01d813921a60dfa4b3ca3912cd44460bb80b90355443e2668633073a11c2853c6d5214e43f427f510d932a0cac4c3510b86e6160427f510989de00741174325868e0c9251cca4b05da28e2883c11b0865441600d808aa2070604193510180ba08ba87fc4cb099a10b287ec5350a621b0a87dc25306450a7e0fd829ea1f30d3c4898b29150f0a3c543443186ea046c218500d8886403287bc6610649429e36a90a686bf1b5c1af50f586ea10c2879c51d00aa150c03b90f18fc61bde3e886f6a0cf07f4296822a8e9b419c3a650ef819609e2193c347064d43b61a38661064d0a1e1a58286a1d70d140f7835aa1d3140c2a150e7850643962db85b309fd0dee1b3837aa1c707e40478250a1c3140c1bf50df9d92058c70f50dd8d5e1a9432850db806e435a86cc1f9012a094286bc50707011e3e3e8878ea1ab421409c47138fa21c4a869c7910e2b1ddc38a43578a6e0d5a868c5a506860a3c06582768fdb202440587eca19f1b5c1b050cd8d960d52865c1f106c140fe05f80b9207e018401350c9805e081a863c7570e1943161b884cf099a0e92327c16702c63b7a323c6470c9e1b0a861c095049d1d5e4018756a18313fc2fe859ea17f049421a42cf86820b3a85ec6f10f1142ee018837ca1730dc403180e707490abe0139053055e0b9285bc09d07a542d60bd817707a5197640a874c8cb7197432d84fe845b07f411650b3813a0f521abc1fd06ad0d8e1a28362a163143c3268566a15f05bc24450ad813a0f5a855c04520da009a854c3470cd2429e2d486c2a14b132c1a3866b0d8506d606e81f1021106ce0d981c10369428e29280570725428605184f109de13ac130817d004d427e103909d80ea426e39a86f1900a1bc284cc1050185130633784c0a12f198436150958fce1cda849c6e30f0d08260fa8035041142462b585908e23062409d46e98f1a1ba4388813aa11f0df42c9878b0fcf1fdc3f3508d8c6e0574172479f8f3e200c3c3508b832202ca844c63702ba11ba382c80910161c12843c13b210b1ce4841c7e90e211bee3cf88030df5420632186490d8541fe0e281c3050e1adc173507d8b5e0a1a83dc65f093541d61b99074a0f314b411a82d700ca08ba83bc56b07c2164a83ac581014a0f52839c669064541c627f85bb0bda1b0a837c4d90a8141b608b811503b941962a1873fa0ca1cfa142c34b050941ae26785b907f940fe0ce81a30172077408a81fd0186009c0ce81a3207d41a63ee85428f371f443cd5067902a1faa3c9c8030f3d1b8e3718792a0cb200c3ee505f86de417a3a2c8030e89418e1f08fac8f6b1ba43da50618a3a0e423efc5430dcb1b943ef475d8dd21d723cac6e50f291d064028740a0bf145c22f838685030d2c140505d8e8220143a3505b90061cfa82cc75b0e931fdc3a450578a3e150a383c7f10e0d41560ab815b004d414e0ac8155004d0d861a28360a0a3032c14580fa86af01a41174083867a0d5a03ec07d0106009a827c6ad0d520954142504da09a3f9c1ef8feea09b0f8c1f48fe2a09705dc0bd83d6a09341247f883eb1fc541261f283df1fd5411e1f58ffaa08b07f400e84ef0461081e0fa8206a0871ab4352817906494106030903f80ca077247ac28d052223d281ec047070d40ee1b3844906f539c66f9903b005600bc738503b9be637fc01a8df09be700b401980391be5) (ReplayFast.packedGroup 6 0x1d943b85237a4762732362d1b7036a029c90f80bf231a07c41b086c5246d48ee2389204a46f29ac91b8962a47312c4408523793b628fc0f0881109622942351c5c70fde1a8a91ac1f106b548ce285837ea4630c0436d836290230cbc408522f8246009a916c2f506b548ae8298027054a0b92914c287244f1aa41b0522582fa488e1548324a4434154238521f83e2487617f835aa157026c0ff90aaa437188c1788640a40b11e45ba41b5836a0224902521985e2053c90bc62305a14856227849ea42711e423d8b5ea4230cfc32b85a30fa9483e0ae8472a40b06d486586dd01ba1aa414381f1240a46dc12b835b05ea4404271859f04d9048e091811f03b9483620f846aa417051c0d55209829e054455e52079696268423d8b38a40b0a1414086a90b6e0d8c17f82f52201480e0bc8326a4030eac1d4823ea3cf054c8f351ff86361dbc3bd51d3a3a60df28fec1eb21a21b4432e877906b147ee129832681c7038c1108286a36b46d407c51f9883e11ba391c1e30e46065a390c16d067e078c390819701da03c438e871902d11c86390871f0e321bb40778168a3ef014c10951e98b7247a28fac6550cf947ce14785ca944b28942588b4aa3e3055417051ef82ba11c23b5c76b102547b68928286a3d716840dd51e981ce0a1a8f3c625059d1ebe39487aea3cb05fc0ee51db85f60d8c35386a923b5478e393819a902305b432b881103354786393867aa3bf095414251dd867e1db43768319029a0a6417251d9842a0a0c14086b723b1476e10a828723b3074c17351d7883e4222873c0e721cd47563808790a3a7150c8e8c6e50f11473e35a868ea39b011c89551a7868e469a8e5c04121ae009a8e4d0d7011543ee87d83f2a38f020c0cd87250f01471606680f8a38745f41bf51c18b16464a8c6d18d04a60d840e081c5231146fe3589162a37b1b7486551bb848e46160b6918482ef05d40bb8026a37316141365185865e46128dbc1f1219d46d6383872a8f531f143d451b38d4e1abc34751b19d2a3a3c1ed8e92a35f0f7c7d851ad8c5e1b0a8d5c3bd2353169c1f951a78cca0c948d2c5f50d85468e0f791a18dba0d828cfc543233b1b9439a504ba0960ff28c5c1792315466e01b80b2a33346641f483e31f5146667d683df1f79465e2bf8260a32b19a419351938196169438550ed84a6458c0e690eca32305b4195819aa1f743ec07c518f81960a2c07c518d84a61a943548327039a458a8c5c2532313458c3588326a30f05b48c2c6570635460e36580830cfa46063f4877aa29f085417381d320f906ee06281bb229d45fe105823ea2cf06ec8b3517d8e7a1e428bdc65d0e0545e632c83bd091145de82982e6a2eb19ac24f517384160b428b8c59909fd45be05e80b7004d45b624f849d083e130a8a2c5a3228945ae14580cb22cd45a602280c2a2cf020c8a480f8a2c316941469160a2cb03748b1c253050945868a6915f8fea172a407c58b0d9212c40b78655077a19f44078488902319f4393c727102145760b886590635456e02e822ca2b314b4116515782f61272407c777101d09de32e8276a2ab0614335849ca2a704c40cc51518d6e11c28a7c31b048e0a128a6c1e522971b4404151498e121e028a3c0dd0509451606683f2a2871fbc2e651338cbe12723fac7830fe943ee3d38702a1df16bc14250e78b720a12391c0fd0e0e1c8a870c7b50f19436e0f78362a1af016402d81dca19b14342b350c3837e1f62385c0f90b961c2c3fa50c18032022a85dc39708e142be32a87f6a14f16bc141508f848e0c6a83fc1fd214d40fe022903e855f0d2415750618a264302828c367211d40ee1a590e692cf00bc84f481f868e44ca40ec3eb21b5206e01890e090330d0c8774817869643ea40ad11512cd202e19e90cc90130d9c86b480586ce42ea401c56f21851fde26290ae8fe3071c83f47d386d241823e8c505040d0a760fd829c840707d41014359867a0d6213bc34304ed09360fc824c84a307e4128424f83f2093a1e4c36b07911f2e0f59050871b0da41c6439386d20e4a168c34105a1084e0fb8212842307dc1084279868609e2166c34105990b2e1a082ca862f0cfc18b427b868609ea102c1f50409092e0fc824a854307ec1504355867a0d521a9c33d06a50df61b3837c8f0b00ec81d437986ce0de21c0c367070110661b68418871f0da41c7439186d20e421cac369072910561b68414883b0db420e441786da105a243c4c5090d1226262848887e713241f947298f0a1ca23c1c7850f051dae3c2876a8ea31e143a8470b8f0a1c2a0dfc7d3037d1c963e987248f5b1f4c3d647778fa61f2a384c7d30e111c6e3e9871a801b1ddc006473d8eee1cf2380c7770e011be63bb86f88ec31ddc3b046eb8fa21baa37fc7d10dfd1ede3e887b68fdf1fc43f747ab8fe21eaa3a7c7f10e9d1fa640588088f8b202c3e2476f90161dba3eac8150fa91bb640a86ec8f8720543e147a7902a1e9a3b6c8150ed91d8e40a876282e71fa40b947bf8fd21efa3bac7e90ee91e863fb87a08eab1fdc3aa46fd8fee1bf23dec8050f791d4e40287528e63200c39846e190061b823d8c8030f611a8e40d86a29027207c35147db902e1a8a3ecc81d0d451f5e40c86a28fab204c35144e18fae1382398c7d509c11cbe3ed84e08e5b1f6427041bf8e5e06fa395c72d037d)) (q (ReplayFast.packedGroup 6 0x2f1c64d8d3906d207e40478055021a1bac9234cc598462f946058bfd18222e3c5f58bf706d207ec0868055012a1f44375c6eb0e75330635a81cf08a6116424d4cbd86920d2c65cc53700d208c261ac34906960f441e984eb003208c25d0c57521590a5e00c80c2819f0a5c61a8ba1019d31e601e850b24992fc60b3807697430aec93a8cc49713024439d86ff01652b8e1fa90749497141401e843b1137470c103488f8a3a0e32433c48b21590a5e14b888f250a226c63c803910ce1cec3898133052e11246659277251d226e14b84370892058c665925d17411f5e04880b2852f33245719285052e337c43387330eae31e401c873b0e2604ec09c889b149633a493787370fce033c5c4834706760d2c19583310b1e1b445f88cc5056e330414e85e90bce178c0a78cd905a2113c3b28a790b4a1f5a5f8d28510ce31e401c873b0e26034a571d28510ce1ccc3ab8c7900721cec389813b02720624067834706923324195818f05422fc466082b70be2331415981610026007c84c8ba0949731e401c9285052e337c433873b0e2604e409d87330eae033c1a3868d02ca331415b8cc919820cac19882a115e217a42278cd893ef177c150489b98f200e494288670e761c4c09c850b0a0a332c67283b725050a5e9428c790072219c14b873a90cf491c63c44418e76081a14bc713113604ea069c1650271033e6648c79052e339428288670072081c39d86ff0e264a140948347038e073c1a58345019e33040698bf10356063c4fb813b061210dc65c84410aee0984008808d014a02cc2898cd3070e292a220c26d01a7033c6608c79052e339428288670072081c39b87e7068e0d2c06983091972098c04d826119d232f42b485810b86334c2c883e107ba49ea069c867019e330463c829719ca141401c82070e721dd43998757250a0d1c1a282a1066617a40c98cd919be113c93b80d315b5033e14b8347068a0adc9408cd90882033c571444198f20a5c67282b7198a14144338039040e1cec38992850252071c0e78349068a2fc40d5818f13de04cc17892631411033e63c829719ca14144338039040e1cec3899285019e04ec221844124f7332c93b8cde819f31e414b8ce50a0a219c01c82070e76064c1978cdf019e110c66592778a2e4a22571c23d1475219e61a82bb10cd292e1ef8cca90cf0a5c6728cc50c7e219c1a3834515c628ea433c2b9198231e414b8ce50a0a081466487350dca1afc3568345061232e40ff8a4b0c1a18043088ae310ce32f493b8a490a7e17742ca851909fd49de2de85c3248233a2571c2970479292e14b8345047a292a44dc19319910a5e14b8c790a1649ea447c44719bd0a5e63c82970072081c39d928724ee033a069c4491995033e389928518f200e40fa8b89068e0cec1a4834b068a04e409d81e101a62c6456d8a811562223c306816d029e2c5c067921881a71c4c63c8039250a04ec09c81e103ea2e241a3833b06920d2c1a286130c322cb444d8ae315722a2490c816d029e033e3b481bf01a6033c3755287a50e49de2878c79052e00e4103873b0e264a1421b8449199649dc099903d25154a362f7861ca4ef058c2249276a5172fc49468296a50f143c63c82970072081c39d878f0e264a1409d928725164a3e5f8928d831e3322945cc79040e1cec3c7928906fe332a944c45920794a1e14b8c790072337c258838124f54a16087810d19b24a04660528382c62e82940c347069249fe09285fb056549f62ba859e852f0a5c61a527b8766332a14bc2970572330293bd277174149be2b6926f197149e63f3858e852f0ee414b5277876e332a14bc2971979204e59482f1156d1d463a88812852f31e45d0802f19922e241a381d90676071c1a4834b068a080c39b875524ee2fc408480f111c6240c47b88ed052e08ec18585a506062334489862324321b343b5527798f22e8401782030e721dd439987451992011493b8cb904ce0c24286833321b20cd40c48cd30cde02742ba90b30b3e100c0615277999231e45d0802f04061cdc3f3834706960d14131809b19d20984284926f09d6139493b927b24f228ea93dca4d0b1e18342de8566a4f30d14197867513ae06a466f5277857608ea93accc9069e32f2939c5c30b2149c604780b2a4df0d1c1a585690ad609840528cd2a1c715b4871526d8dfa1cda92dc51524b549ae09c90850fa149a628e80550725499e01c92658272421410352638d5a1aec32852618a3a43a292fc5e90226106292ec51724b7010c1c352598bde441a92bc3490696495602e8228a3e716948f95253867e195c3ea52518ec61de2927c03d249b0de48bed17d040d492e0ff81fd0505469621584728bf317e48d2467d8cae19f2924c027224a477a923c03904054916301861521c9490e142828704ae086427f52418aee167a91fc1cb093d46a606b91a889c31ed4270523d8d4e1adc2ee523780ee48a684d8206a30f0614335849a81b3036406d802695eb45241ac431982da195c18c46c58c6a0ba227ec62502a60b420dac1f101ba06d49138284836b07c491881b5236e03740ff82470136487c914820b237a1b1405f80bd231a0d841ad86a705ea13f41ab923716fe2e045118af51392461c5685237a46e2e0c2c58b4aa46f48f44e6923720aa481291ec58b14222b9c55f89a1230f0cbc8c392192477) (ReplayFast.packedGroup 6 0xf545c7873107e210341c64d45997a34bc69a8c831a8a00f43e8851d0e6a1b942a085c31a1136de6c98cad1a8600f494082b91baa31b4221889a9a371e3c1bf472d85321cb46c98cad1a3636dc5ec4deb813609826dbccad007a37ac103873b0f1e20141ee8dc92532099a6b2c4eb0a3242cc1f883909a3700f46f58349069641140fe81d5039e017411884eb040e1cec3c7837d07ce0fac1ee8de11846372401f809d020a42b401380c3091606a40934bdf811e02c2396c72d1a364a7c5ef8d239b3234542e18ceda51208125efccbd007a33b45ef8db724ae08cc6b287d10e6a1b9468fc63f24c133b601e929f25222f3494c8d1f0ada33b42e1928a9a3f4a445e690f30bbe17a45c74bcd807a4a7c68f4b8f807a0d241a58d23179a081c39d878f06fa0dfc1f383eb086e2f4c94e8b8e9a4700f494f83490696017411884eb040e1cec39a878f0dca15042e18d2306fa0f9c1f58d2710ce2fea879c03d06ce4a7c0fd90f30e5d4a7e65e83490696146428e823100ba2f02948c3dd251f00f4103873b0f1e0df268dc72d197a0d241a58c8f17363254659805d0a3a31fc11885c309da15043ee87e10fce346c64d909187ba424268dc36703f64a6463e856d0e6216442f4929f19411cb665e872d1af632546db803d197a081c39d87350dee1e3c372837f251e170c68d528f86920d2c2a085470a3208c4026847b00ed1cb687d8c8f19664a3c3968c9aa51f00c428e805507ba0df43c387910f121b8c37c928e8e5b00c428e805506d207ec94c8c7d0ada4a443f1872d0a86177c2f48ca1253e0df43c387910dc61be41c992a188f201da94fc34906960f9c1f58ca717d6113c94ec48b013a10cc1eb801b253713ac11852918062147402a879b0dee1e3c1c9807708ee0dfa2dfc0310e761e3c40283eb07ba16fa87dc51d00aa00bc94845bf8a3a0154399873b0e6a1b8c37b86e50fa601dc03a854103ce03342e185bf21f54a661a3834b252f160405282609a3f081c39a8d1f0dca4a562e18540a52743cc3c85291840e1ccc39d87350dc61bdc947c6e5072601dc23c8542978f145c5e3528b8fa24a268ce8540a33f15b43984cc98a3a150c61ac7e5182f1cf49264bc7819e2f1c61a8c170d7632f40ea847106920d2c1c3800f002601240218231172a2f0427690f5179a119421e8b34982f033c1a4834b233e08a41d98c35178e33241da8c16a50f49745a04cc9876a33241818b4aa33f0ecc61a80cf009a017460b8cbd17822f6428e8b9b0a0a150c3ee86e308a6467c1c94c17978e30d40678cbd17821aec0ea8471182e114c4ce919f88ca2f3260bc479182d33265ec86ad06921aec1a28651176218fc67f4c35978e033c6648c349b7b003c1c34cff934a33966de8ac299931ff41d98cbd233e33fc940928702c633949408db1192a369421e85f119913396940805508ca01dc6ea8ce519414a1e631846518ad33fe67f919f805e00b46174cff997a0ecc943846508c64a246368c2f0a3a141467f8479233d43ce39e87d099ff33fc879847513354a2602a816300ee1bc439a9289040632b2944c7d1194217bc22990f500260e1a943c6ad0d7636c462b8c951a6a00b40b18cc512b611d44d283030ca149d60b18cc4a4bb2d2c23c89a09b7b0bb41788b0a998313b41594c35978e305e35d80cf197a07542388b40978f033c60b83b507661aec65e81d508e210dc3fe925d1b7a2f64229845919822f343098b95021e11945e9851d24ea2eb42f484190f661e541c683f1186a2f1c942c48516d949d65e98b95038e073c15b8bb1176e06bc31f81650326253a6decc170ffa0ecc21b8453198249d4016805502c601dc37786e30f6236f46ea8465021e4a0e1c984db083136f628e87d307260fc42328c351b7a49ee1de89c2a4eb01546368c630a3a11941c9879d0e7a4934617526f8f6a1e62935c505233f467c3e8525d819e32f46d88bc118ae32f401684370c0e332464a524d805e1f4269ec7e50e7a081269cc4791259337e1a4834519bd33fe02a851d00ee1bbc371839308ca114c6314cf98992035c0df4ce991960bbc4664ce58de21cd43e84cdf8c260c1a66cc6f71997058c03b4cc9868e0d240b18cc51a6a0acc085926a998b04349354c17997a07541a383490d760d2c1c3800f0022004c01480490086011c114823109d613b428c855304c233141ea83d707e21004241847121ea33245f28c1718162e3c0b18465087a26c2664c6bb03aa11c487a834706920acc6648369199631b45ca8c2f1872310c631850500aa07d404781130dd6081a665c36921ea337c0478ccb19b22e6a66fc36921ea2e9467f8ccb08ca10f4055892499b30da4047820319961ccc5e686e308ca0e32664cdb118ae325469a8da50a0a04342f4843d040e106c3db873a998b0d1c1a482b303aa1aec6628cc906d6024466c8cdf199636c467a8c951a6a14140fc856f040e11c439990f50e6217a46d24cdf86d60d1c1a482b303aa1aec5cd8ba517b22eb40fa856f0a0a11c410390f50e66334c5e64cd986d60d1c1a482b303aa1aec6368c2f1872310c28281f50ade11c410390f50e66318c669c5e90e61332e02a834706920acc6658c7d190607e408686e102c61bbc03b4ccb80aa0d1c1a482b303ea332c37186e10726043c086846321ea34f2665c733248d332662e8d9f19f2))) (q (q (ReplayFast.packedGroup 6 0x2eec01785230405118e2798260881f0b2c1a4834b0a5a08c40269067046e103c6478bbb18a200bc0b080770de21cd4101440f86920d2c83382370a5a08c400d804d197a103c285803d08c62e5462b82070a471cec37b852182ce367a231c03d0a16081c39d87130dee11240b28139021a110403b8bac88830d1c1a485be881f0d241a59067046e32f464a8b9b185e00c40b08d9f0dea420c20784490271103e086810f19064a04650440d98fe03c45f5435180620dfc85e8074861f09b4132857704c10b2e1a4834b0a5a08c400c804d001e419c11a8237197a321c6a48bb10a1600f4103873b0dee01d416580eb01860d241a59067046a08dc5d88c87007a32f428582070e761bdc3c7837f05960c3c0d484451ab50c3e1a4834b20ce08d411b8bb1190e00f4285852d046201346238cd908810b2e6a78d0b1802015469140ef978e03bc124c2490a0a140c64742499b26142c65640ef978e033c65e840d08c607d43a68d931b6200f44f38bcd17b2015410387330e761bdc3c7807700ea0dfc69681e70dc61d140678cbd1b622f1c6c98bcd17b201541758367171a0d1c19d8349068a03bc0788c2304c6341c6bb830f04920c0c51a8a3b029e0b2a187c1e7171a0cec1458351100637242ba90b307e20e441c784d90a42148c0a8824d061e0c348614249971a033c65e81d5068e0d2435d834b068a302c55383091a864a04537824908e63754370840f1565302e1a3833b068a053c165847b15c10b2e184830d05962e3e3b2871c93cf357c01e8cbd1b620d1c1a282070e761bdc4f38bd900aa351403a8c6d0572350c6bb8d2d048a03c41a78c231476098c5c74bc1848a20524f3c03d040e1cec3c783490696017411884e309da498c4f34b8f8612341a4f3c37f086e111492b8de08e9b033c5e38463081a279c31d8cf50a2618343a68349069600f41038b8f0e6a1b945e0806d18161464122822a978332f41a4834b253e2f0429f805d0b7a08c469ac4eb0b3d33d60678bc71ac9302e01e82070e6a1b9487449e7819e2f1c231840d13ce10dc6058cd3807a226a605c5130c321d360678cbd178e35ec28e81f50b0a0d241a582050e661cec39a87450dee1b942a185410b7a1b342cf84eb0aea15dc1188d8119de013402e880317761694017874d00e9279e0678bc708c634f40678bc708c632f46058d7b0a3a150c2a08cd3177600bc4f34cd3819e2f1c5e68cd293cf033c5e38463081a081439d86f70e661b8c3668cbd1af614742c2805500ea0e442d1874d13ce04a467a49e78b7a347c3468d8d1ace071c0e7834b18a206bc0c9844713cd347e289861d09e6167a67acbc718a20aec669c63f1a91302e0678bc708c6103465e803d040e1cec39c878f0eea0dfc1be8cd3181633d468f8c5705724a8c69a8d6d1b560c2425684ab066d347e2898443089636946d585ef24ad334e0678bc708c600f4103873b0f1e0dfc22480cf178e10342318b8f0a3a00f4103873b0f1e0dfc37b87330dc6334c68f8b95179a18fc6234d1f85764a8c222863f1ab5334e02a8d9f08ee0e4a3a6c28f23e61d3440c4463881a323c6698cad1bb6118c65e8c950a3a347c617803b25421e4438a86f9254a329c22590f30a814a9e148828f150143ce6538c2f068e0d241a592a7046213b4646819321e604ea953cca7185e071c0e7834b009a01745cd8075191a06bc63f8193051e279a952c40d191e334c6568ddb08c632f464a851d0a261a3430e84f30b3e16f42a04d1f881a323c6698cad1bb6118c68f4d65997a2f341dd4d1f8576321c65e8d1f1929118e65e8c95195a14743ee87e30dc61e3c9508c2f254a118c6534b058aea42ca231ccbd192a0d241a5904503fa144c15d8c87191a118c1bf837d087e0f6c1f48ca119362fac2f7811b0aea027402284ff004e01346b24463997a325435a81cf06920d2c1a28001006e00c41c98beb1736118c02e8c7f04620d3c2768d650862326c24f8ca107b6121458252a58fc61e3c9508c2f2547144c1a4834b05761a3430e84ed045608c402e8244a54300ec1bf84430896328465385ef253b144c92bc68d0c39376e65e8c9506920d2c21b8ddb1736017411884e309d6495c3ee87e30dc61e3c1bf8379000200dc5f58d6519360f6c653845d007630ba92bc51d0a8216f430c859ea1e7042c08682b31905376e28e8055086e0d9c40d87870dc60e4c3c486e50f221be401892a124c1334e65e8c95195a0d241a59263179a0c0c5cd822904561cb400c801b09d613b46418613068e0d2c1308c7d03f6015428e83671bb61e1c371839107260fc423183d521ea326c650856f19a5376e1b3881b057636de2248c2e971f00f45c782069b3f015403b4d458072058491b4d2381e201d2605c2632532302c1ef8d9e998317bc08d845721e92f361199256971f1cd437292608e5b0d1c1a4834b045208ac00d8cc0881b0d1c1a4872d1b6e3514206801b0b7f17c4159440d9a8a0d241a582310a3210346918c8e8b0f170c68a440d868e0d241a5823109da0acc08c9281197a16fc2068c951b4a161c62b45bf9966376c6398587807a1f4422191c2881b0d1c1a4834b046213b41598119003e14642759281081a3284617844300760dfc3c486e50a82170c63f440d86ce07d401e87d10e661cec39a85bf0dc61e3c372929106fe0df42a08bcd0b0e) (ReplayFast.packedGroup 6 0x24c32a817292f30d1c1a28133066225fa4b5c50b19a520261388c3c8a7f1e0c400416181a6323c5f58161190e14fc15d8c2e8a7f3234641853f031200ec086844902761c3484187570f1a202463e83090542232e26a837e8a7f112429f475b8d9e0d6229fc10d191a033c1a3834b101231f4184853f0bd2328463f827114f227842278193194d1d262c282668a7f3234086880918fa0c2401d8367019e07dc1a3834906960a843af875b0ec21c4c3a4853f0276436465081931936329c245844f174242b45558a79196615a410785070e5d202694c8911170e326c659856907ba141c53f453f991a1e443dc84190836120c29f88091966141c1bf480989061a345d08ca7090a326a29fc0cf068e0d2c1a2853f1966244463e8c7f061209c453e89e1066229d229fc80907ba326c85b83f508ca3252220c71f033505865f581611b6e14fc64180cf0582110421d8ca08e471394279861c888310dc22085ef023610cc65981a90916326c1ee8c8d068e0d241a289f1155e0cac554453f9906244463e80cf05820d1c1a48345191a31fc184834f154d11062228ca682c3320c06782c117d61ad40e7816109aa141c65984410e46232c617853f12f2328422e8113194e126c14f8ba10ebe326c3db84850835232e086803b0272431c14f4723922231f406782c1068e0d241a282f30e462a9a220c91118fa1104391c309191911061a38349155a184c55541619906033c160834706920d140b084410e462ac455582f315961834646832d15991c8e6418161185e110406782c108ae32842f4811302ce0a7c5cd875f0f6e106423283af1929110661780cf05821104089853f1941110661780cf05822fac5e9896b1502328401885e9053e1d7c3db841b12f20d1c1a48345028e11044b98975119624fc0b8832b0e452f4e17580cf04160d24082823b12a92a0606782c112d632842f4829f1a361d7a4bcc34912f125ae06782c10a7f0d2422b897882c3320c5f58161019e0b0463f816508830d241a5834512ea25ac14588ca82c3320c06782c105d6082c1a48105173608ec0b0895481a74a0429f80d3191e2fac65082b9056e30bc6438c8d0882110c5e98c7d180231fc067834706960d14138834f14ea2a044f1832f0c322a22600cc2f17b300ec0c4913894ff00ec1a3834507021e443c587150fce04ec2c9833114fd2f4e01d8347068a4a644888b87193632cc63f856907ba0d3c1c087910f161c543f3813b0b2629fe1978adc94ef0d1c1a5834514fe0cb453b44d7a0b60842069c53f25020d1c1a48c8f0be20acc15c810b194230bc221803b0a06141c26a84d7019e07dc15b8cad17d632cc643891118fa034c38687b10836120c5d08c9b012a1b84029805717360ec464a453fa50214fc2858d87056e0ae46a48c5100721104923873b0e262e9621e80d28a7f14fc15c8ba50892334a388c711179b004c00f80c2978f058c9324bad86fe438420c4ba5807a081c39d878f2502318c21d837e8883042c2204b95865e2a9a29fc2b90a7e364c6028c51172a03ac01c80cf056e3524103873b0dee2e940828bba974b014c0b08070972b00e49408d87021e0d1c1a482070e761c4c5ca8cef01362e1c27982b30026030c0c4843d02752e560678d150072081c399874503ee091c13888031b0202741b98d152502080435a8347039e0d241a583450a1e17c415b8d6704ce0acc6a48ba10aea004c1a7849b09fe030c517868d0aa212d430e4b87868e0d2c6f5453f857214fc9408b8718c610ec5c6c03d23861f425c3c53f156700f43e889e78e761e3c2c3c44906fd14fe1028c050e66416c29f8bbb13ce36642c380cf0a76082c35f86ad068a0adc6b38d490bba345411e834f1491279e4888cef019e147c68a82710422015c1d78d7a8a7f1ccc82d8c05019e147c02982110a7e36644888cef12db09c468a4911868e0d2c2bb8dea8a7f033c28f806d0e6a1b9448885870a7d244629d80cf04160d241a282b7048244546a44903840a164684a859091db01d487885408e9b2fdc94c8c108d47170c29f45238a3a1502207cbbb00aa35ea19cc28f052225b2185c5ef21e90b2e087813881df0d1c1a5830e819f033c1a4834b178e03bc83382370596103c291830b007a00c45cd430b86920d2c29682310032003c8338237068a1d3463f850f0572320c646834f06160ce407580c303521a8c53f828f0ac62c2219cc3490696419c11b852d0462003c64682b919062e6c00c804d068e0d1403a86f50df21dd43c8833911da2b6440283090a0e31f41318cb291db0d241a5850f0a5a08c400d800f017e1a8c22e814a8d470d241a5904503fa1ad40e78ca707ce0f6c6598c9b174215d424d840d8bde13fa19cc345018624240c481a9028e0ce465384ab12150c2e63f834f17362e1c29d834703b20cec0e3834906960d14084840d17d623dc476890312120b0c2b1856506160fac87c89110d9a1694351474d8a160d241a5852d046201348338237040e1cec37b874d17e22ea23a6c50b040e1ce43ba873b0f1e1bdc1a4834b0a5a08c402689e700ee1ce43ba873b0f1e1d324f3c1670e9b0d241a59067046e0ae45d6852d0462006c00c800f176e0d3c5db834706960dfc1be8437029606241998339061212ac5d28bd304c206a42bb826c8a470b2c1a4834b20ce08dc65e8d7b191e)) (q (ReplayFast.packedGroup 6 0x365c6368d1b0f221cf4658803d19f2365c28582069a3733e46cb8cf5086e346c1bd4c6d99f2365c1ed8c6c99f333d4205845f19f1348e5b38d07899a484a611d2770392074426587fd184533d66838d9719ea1ff46384cf59a0e365c67a840a9a0f30a46ec843b1a0d346e01e8cb09a0f30a46ec840b099a2d7c2328db51a0e31c40b183af17b9341e35c86ab099a102c9098b670576194267ccc7119eb0ed40b18bdc99b313345a046e78f6a1b9a669c4cd099611e45b64cbd80be4312659c45318511e163c28dd8985f132c6174cad8d1a132c22e84ba994f14548a04ca187be0e0264dc0a718e707240e884cb184531762658a2088ab11542174c57899a132c26783d307a2007c279843493071aac35c86509297132c26780a50b020f623c2c465075e36d2205c40b0cde260c26584bb097e10dc0c4894b08b211742278d9718e2376401d8785021e31724a5c94b17fa372c4d7c4cb24f6133c4d5494b9306132c205866f097631cc4d78dee8817260c639894b1bde102c62b89af935e365c2268dd908ca0e9c6da4c57881631cc4d3860b24b9102e4a5898318e6132c62b899f1336102c6148dd898af37bc4d78d97138e372c1f29277184d271e26584cf07a60f4400884e5070d26be62b83dd1b95252e26584cf17fa372c4a589c7135e0ef44d3494b8d1a260a4a3c4cb099e25144a583bd128d263e2d180cd2185260e6f284cb131e26cc4c181c903a20aec0d74c95a30219e2646c4cd09963072641c3e90701263e4c78de498fb051c0d749839bca132c4c1898f136725344e184a91399263e30c860521fe376421c89b49307358c6f286b303ae1aac0e481d10d72132c6bc8363036206bc0a382b9085e0b941928dd913061a3c5d08dcb087212144d94983899631f44c78983065a271a63ec9cd132225ec25182ef136a184c4e54c73899a26f2636cc571b95310e26684cb16da133c5aa8b41216e310a631c3e30322283a62ed0d302691ef623f87bd0f11315e26584cf216e2ff461383eb1bdd31361ac91430efd310e1de8dca980700ac0788c01a45201ea5f5cc2718862fac31f82bb18052fae6218c47184e140c5f587e30f1e30041bf4c47886e10ec2178c1a9887309c5f4803b0a0611241bf87910e7a09345f74c39899a132c085810f021a306c5ff85fb086930be34684ba885f1334265842e985317bc87f4c23835612f2217c11b085d30761ba90be98230afc14f4c0b981e44245fa4c01807a2fba5fec4cb099e2fde2ba83d097d7140c26684cf24c2303c884905717e92f9625880ad03c61b24198829122ce471a5e9c66b030a0c9a5cdc331065e25fa5c5d19923612e1e7398ed107be3b325c2c1fd04792b3636c865095571b5484b4a8986f247442a04a819a7224da3dbc0570421106e09d841b0f621c323afc7b70ebd29fe004839294fb197c24b4a79831e29d6843820693ef15d41ea497989d608b24b6c58107ad24468ce8206816302441f280b0901312ec0bd84c28fab12ec261874d82f6127a1c8c51d00aa0e42351c2d3045d19ce28f91f68ce314742a145e787d60df22f1c637241d137612c81810641103e01c8309021a09443a587450eba1ccc15084d5040d0cee2459106866b00f49194249886e226a005c1610492002c199c43712d50926005816101a634bc0678c5106660b046a492471ace34bc628810d007210dc399873b0e6a1ec438986e5027604e40c98d8d19be043421b80cf089e361c2f4841902c611e45dd82390492415c6c943338072359c101810d086e1ccc39d87570e260a7c09d85e90326361c2278d8c853b007c130420f8226083a14dc50b049b00f4103420f8bd2106a005c1610016083c6b3424b99f21f62107cc4d022300f428589e7040d002e0b080d3001630145fe8be5007a142c08682070e661cec39c87370e6a1cf43ab87130f1e1dd43f386e5057a083c15084db0bbe0444614824b0c7619348748c228497144c94e861d183a19bc0c9833682231d5c3a28b8502221d341ee84490701083e086820f089204ea107c3090e9a2fdc086836706920d2c1a28193065e0cac60e818d18521a3455c8a89053605ca0c6c3dd0ad6164a0b9c0cf03ee0d1c1a5820f041a1cbc3708569011a0982005c16101a6002c62880391a5e2e2c06782bd031a092c6cc8509040e1ccc39d87390e6e1cd43a287570e261f9c372811119de2e1c27284f31a2a187431d864d1b26147c35141118eea0bac08680cf06760c242b6817305420a7412682510ce619c42f182c504e209d413980930fb225e40df81e10221092e488851319de0c2468a810d019e0d1c1a58271248e28b439983030eae27dc30e418d98a2033c1a381c7039e0d2c337818d1b3224443468cef1b1a06bc184819312da27820c6c0391716142410387330e761ce439b87450eae1bdc3ba87e702e633bc5c385691a2a163c2e18d93075a0ee42078ccb177505ce08680cf06760c242b6824d04a20a8419a8337053a163c13a82730126178c2f386d1031a0b14861400b807a142c15e82070e761e3c00585871885002e01e850b040e1cdc3f387330eae1d144b58449001630e494c8911170e3174639856909ca13cc61e83dd0b2649cc3378c6d0c9a1872005c30902e6093412584dd00160a820b9c809019d04461848775066607a436583590f021de40df87d50222) (ReplayFast.packedGroup 6 0x302c6399109197a35fc21f84391b5d32f629d87fd0f1531ce29d878b086e10bc60580b314fe132c5598ccf087e10e46714ab3886e279e28b903c8817043c086840b181617ec4c146a3a10a226a1ecc437087a1a8a0ebc3af076a35fc64c850503ae13ac29d89e714fe0f646d18ab30f161ce461d8dbb18160f7421d924e95670ebc5598c9893cf00f4282853b0166279c6384c118a0a33b25d2c039040d102e26684cb0216043c21a8c0a83af32f464c81d7130614ec2058b3f85721e2a59bc03f01364262205c1d713063234605840b16de00e428282070e761c4c597c10f1749075e65e8cd100ba1af40ed81d70d720a6459782e504620a1459b812905792cde64c850503f6102429d80b30f1629fc61d8c0b0bd2252c6d1836b040a1ccc398856b04c636ea597ccbd19322cbc559c505076a2acc6bf4b2f99a208cc29d80b30f162cfc53f440b997a102a4c1c4cd099e331a351cc291815102e668823300ba1a8a204c40b18e6147428f84d109b6146426684cb0812302c1ba90bf187630a422985ef166e2cbc21a803b0216006c1bf8a39218a1e1c0b18cd1178a34dc3ab8982913700e409c440999a610242058c730a3a147c268851903ae074415d82b711362cdc0938039021e33e493249839822260a67cc03906de1af40ed816317d60eac0218cd11ae207f4119805d22b629e40138a7f01360a12669cb2f1496226a21cc1a90979102e28e851f086e30a42058c0b08762cba205c4370a3a147c29d8c29181610f421c80b3081649dc53f4c738a3a147c29d8c73016629fc6698c0b19f210e421d840b24ee2cba67cc51f0a3a2dbc29d8c7311361e2c31f86b90d5619442688b8d165e117c6914cd38a7631cc61d878a998f34dc8848cc298e7147428f8b6f02ca1ae429d86ab0ca2317631f89ca981713342678cdd221236a25f5c4cd099e2f148848ba296df13342678d532212331a397cc170e5d29fe26684cf1815260e1199100913713342678c728e731e2c0598249099630ec39c8ca517de2e843fe8cad193e324c655850307b610fc44d83788ebb1e143718a7e8e831be43ce47398e721e2c15d89828e732fac5b7878b04921ff42828c3b165e362c66782bb1a9a0ae469985e902260b0414f87590eba1d0439c82130002081a611c053246d2dbe3c58c3b17d62dbc3fe8d8a96df133c266910917d631743c580b318461ff46a687fd1afe132c5d08d85049232b46c88485099a132c31f846516dd2fae12485050f1630ec05984cb007a2fac1038ba10e761e3c1be837f195a10ec6e983db1b81317615d878a9877115c2174c2f97d6302259fc10522251e2e059824917d230cc3c58c770a0a2cfc62a803d2526132c5d08c6106fa0dfc1ed8437185e31aa59fc4cb174231842828b37099a473493b845318d6319c24283b5074e2e6462d805508ca0e4c4dd86e319a641a23c5cb3f0f150f6626584cf013a0f6259fc56b0ada31844a58c3a8f1709246198b3f18ce30a42c68453086e315463583e70a0a0de43c587e718b92cfe61980b317d2092467c8c5524ee31ac5ee8c6107c2121426684cb167e11941d38c5a99f3132c2678cf9216e318267cc505252133660fc8501233d326e6e784851bbd308e3fe8c088b1b113c61444c187d641443378d1a88b747441be438b80a6259a059c0b317fa02cc4a580a704d102ce12484cb0716163467c8505006a32b4638873b0dfe116c2608dcf097a02440c480b31846326a260c2490a0a00d463884c119b1116e39d878f086e116c1bf8d851b3a13061f2856b012211742604d239a4626da6a1d1d106fd346e26584bb097e10dc0c4838123aa02ca67cc38b0b1a33e46568cb699f31614053826c8983132c39d87370dfe1f9c05985930312130266cc45d1906370439d878f19b2308c6c24cd986da10ec40e4cb18a3e014c1084c9b87be3672641c451085d31ce28f851d189f31ec8848c98988347541be458d871631842c680a718e6309c62a83df089e319c61bc46519b1309e22c8c228b1b316c2c683a718a916361c58c9b049231841ef80370a060e2c21b8381186e19bc2c6868d18ed16363c587e707be140c2b58c270b1930de1c580a70392074426581ab097d309e2e18c40966f1334267851f0a3a30dc8848c5a8f5f1ebc1f94b2f899a133c28f851d113b333c8848d7e88270ed45eb4411809244aa205c4cd099e147c28e83c399c644246d7438b8816313c3fe8c83196236441ef80370492140c6148dd301220dac26684cb099e33d459a8b37165e22741c0841108260f0c3c386e10e6201341c58c2699eb30a421d8dd29963320c658844507c62ce2658c3e31852132c6c58485168d320e6148dc11b8e36141f4843f1671313e6308c6b1852319c24283e309962d1a205c249081631ac630809107c630cc01a8c710e761bfc0598195189d31c6282820898bb49cc6204c278a3243146d7440b88ae117c21b82490816324c6558ca5193e140c01b8c83113712143c387b1041e0ae4642440b849210dc22f8457014e07240e881b10816362c6c28d911ad612140ca8c5c881700d4282889a849333e46cb8cb10a16102c6138037049233d2636d0e1041d1ba6374837a98871c5409d4bdd8996133c85b47858dc61ec420c841709b60ef41c6440b988633d46368de508161174638816317ba113c3c24c6d99f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2c637f80b09a9f353c7ae83e11eb1353e1ee83e71ecd34e60188d389a7f061424f4d3980ea34de85e88049a4705e41924d1b81ba0a02686c27f0b75341e75483dd1d4d33e61ef8eac99db07040e6810899d707b40d54cdd87ee42ca66bc28f0a81334e0fe903e920714244814cd1a4964922667d0e5248513e61479192855f13e41574c4f8c5e313a5c6c503171929e601a8a78998f140494a4cc580723312661c6d122c132fe0f5916a935f446c4d74ca1806e328265ec50322752aae1a38aaa831b141c0c64cbb852247f259fc0d7235505c60b89178913307ac8c7484d8a162132445c159167d130621b84c0910718bc8d24319865e0c6240ec3671039206e1b3881a900707e4401485b88ae4962426c03d06f9212e426884b11160cac42d484b865a0cc4425484d91062264197884c996f03340f5880b229203d200bc015002e4462642c503100931ee285844b249d31ce2b6824e98c7122c1eb4c4f89f613e482a8027073e11c2126c5030499311e31b91ee986f149c29486c297ff12d45ff42cf8c460b3a614c25317a5302e04d809705092ffe20f8bea97eb007c0098107034e030a5f5c17b09352eb60e581c303592e8e03181dc967f086c1734a7f821a14f253ac51f042123160f281eb03d2231252fca5f07ce0f748044a5f9ffe0f847fd49af939611dc5b949a98b02029425b83d6930716c427f49498be21872398c4cb23c9130621e8982887307948c8441385de0bb44e543bf8dc61cc41df83908817102c65984c10826309c6e944138982075c21c840b081214ec23284cd0392074461387fd0f1606b44d48413076a2f5c0b1894893531e2c26683b517ae058c4ce4413984200cc056841300aa058c1c9874100e513060eb8439081613340e481d10996128426084650ffa06b43808b41094e2db2380c4cd143d13062508439081632cc0e481d10a76306c0598129035a06441da8a7f17a110e620583b50a76102c65981d70ffa10e43c58bd102c6268429d840b03ae32cc3fe878b08722f440b18bdd135e370221cccb324ee1ff421c878b17ba11941da84cd09822f2c270c1631379130626684cb250910e63c58bdd099a132c2678dd31b8e11941da8bd702c626744dd83bd1351102e260853b08161e2c61d80b30e02140c0eb843917fe306c5f78c470bd2044c232803d175910e6260853b08161e2c61d81d70e721c04281840917ba138401e917d087113861b48c85194a32dc64f81fb08ca17a4089843b0ad613823aec7b1083110e6265837f086e10e421d84451ba5130629d8b3f08171c04281840b00760dfc3c8873d09821d746468a5f021e1f446524a5f8816140c51c475d89821c0420585031472042c3ae8947821e043469f475d899a132c388c5ef0869130626087110e02102c281803b06fe1e2437281650a061024874854108f21aac26681c914c608cc0448d0d06c634e41488b1a8e23075c1c4853b07751c060eb83890a760eec38084cd09961c446c5858d0bde10d4649810b0026364420585050072499428284c100ba102c0b28d4d0466022c0828c09032214f2388c7010816043c649850500721c4453c8d6a8e231c046498a5f1812130402e81050e22059404582331a991c4601c8505021e102c932470183ae14ec3c587391876362c2328d9d0d7a1aac266853b1a3217742e18b708a7b00e453a44c189961d742668375217e330c29e843703ae251c66785030a762e8c26084570f1617bc21a810d0812335c1c483bb0b1a1c0467183db1472140c23c91d28e03338c1ed843706fe1e4438087150f0e1b8c1c9800700122fac845871117e92fae67184cd039207440828bf5035a318a5d1c03d18f52d76000837e8ebb33740eb84650a7a10dc4a38ccf0a0614ec2608cd708122d741ee8ceb0eba1e1c1bf803b0e712d7661b81d68a7b251c66784c119ae075c26684cb17462fd429e8ce3088a30a466e8465090a2d725d1c947199e075c29d84c119ae133405983df08162e8c6148cdc9747119459a453d928e333c28181d7071214ec1dd84090996133c0828407097a16f40c481a90f16102c01d837f0f221e2438a86e50a7a341c2c68135021e33724a3c94717ea2e8c93b8ce29747251c5fa804717462f1e28b83869747130466b83b508be2e8c0eb84cd099614ec3c5816308a6337423284851375251e2608cd70392074429d80a7016604a46138ce3035a0ed40c88ba302c6251a260c53b178e2ff46758501098211644e344e189c21062260c94b19762ff4675856d17ba2fd404780b3006613046674bc78a762f745fa80b319c6252c65d840b178e333c281803b06fe2f743c88bf50e020fa40c89270978f04a467181c903a22f745fa81ad03220ed45d18a7f82c6253252fc03f00863022205c43d081610dc4c1cc290892362a205cc270815227639a8206885f1e6c39d440b886e30a4223843d1ba5075e0eb83d9899a133c62741d793062274605836d03ae2fac017853b07b21e2c217840b08be10fc949881a930713342678d1d221232fa205c53b07b2075c3c5842f0e721334267840b22121ff41dd440b8a761af435585dd047e33ac2e18a5e87b30f640eb8beb081600bc2828bc6913b075c5f5802f099a132c29d8375217e260c6148c3b086e49d43c5443f899a133c44e442f8a7602cc53f878b099a132c2678437085e) (ReplayFast.packedGroup 6 0x243c49b88d511be24e446282f3066249943c0872511be029c58a891b120e12c421c4b15852e1ac4595803f0186026c04c8326950f2a9417b86bf0d7a099c0ff924902f2494401390d7047e47f45434a93a54e2a4c58a48db83d2078446d4a9385162a4a494c9290d52431a477c8ef121524a66ad88d691df24a414688ee9edf15c42cf4ce98d7e1ac435e817b093a069c0ee4b29857a181c0a54b1d8ae22b7e2ce84fe954b2e1435b924f126b091411e805d238d20b6416829112692a6e81f8026950f1afc35e9257226e08c2541c6050c2e4462539c397188d29be0928432905b20b455b49138d52431c4894993a53e099a497c2a323620c9247bc6b111ed244e6ad856311ad23fe02b8f6e91ef2b7c49748eb91ee23ac47f4901920233a417982f111ed240648988d905da2402416c28f14dd209e416828d104d25c635f86bd0d521adc13381ff0c0a260c2bd9070926b0a2c53948eb851a23aa497c267121b07fc6f5887709fd23c649a890d11e1235e46b892e926b24d4147828b1639235e46b829112e124d65418291153524be9528934921b2434146892e92770a2c4b748f595420a2c59248d796460a2c54f48c99192235c594828b1549235e47a8a8691934a8c49d433991ae0ce4466828d119125c61478a8491af264c46b828b12e14aa623d8926a54b23cc146890ea54723d448952a184ce0d8404d81c124d94a7e04d80c2a52b005401080c2a5230e6c0354297801e0a5a4bfc13f03551c9e35886b70e4d24fe4a182ef127d25ce4bf82ef12e520e641d82ef1071225e3638b2690ff225c176887e9ab702246ad52858d1a347a940c5130b3d40fe35f86bd023a40fa93dc6d106a9499636783549acb1afc35886bd04ce35949244d5b9ab617449325279940a2b741978b26944b28945c152758236052a932cd5b241f15c420091fd0b7547de5bf920f1391356e20286a923ee356c8ea520f88f22dc28fbc40123ee13d43e286bf0d621af435486b7241e08fc0fe90fd09fe15ec13480bd016e488482a9264a41f100427a86bf0d621af435486b7186e0eb490785bb08e202f405b84f720a947568ed922f08f24752939c6cf164549c6285838a941728042c58a0a81b7036c035526d8d620c94924526580d207f429783710d7e1af435b84010b7644242bd846f04d20404083812322dd497628e8cc6a4b301544b34ad792fa0bbc4c9481395ae204a691c5091a890ab61568d22a13b00bc84e8202a4af01948e352518d62099c911924895a32c8c6bb8ad0a49f222c91552498af60982921c1ed017e04226b1c1c31ac547de27191f6965708fc12282f7238d2b7e2bd8266940f2cac503832f15bd48be4e48991051a25ba914c88b055d488687c9220a43726440f08a04a3ab475454c520f8d7e1ac435e86a9186e16ec2bd8268a3fb149c298823ea3ef13942dd51f58d962e0a8f7c4b109522d1a69cc5071a71479635f86bd0d6e01ac2398375245d13d627784f4a38f1afc35886bd0d52471a8f1c57907a9476e5bf8b25051a2a828eacb71051a2c6a8e9c6bf0d7a474604c809703b9471e87e8230a3870a8c87b91b183960b926ecc3751bb146ae00f814a8cab195457951a588f22a628cfc47b1625466602d815ea3271324929519185e20bcc55b4d238386070415d812690ef0aac6914425896a109241dc83b05e221da8c7c1fd04751f1627684f30b75196626481710cb21f12390c4c9029e1c828c0c1c308dd1086210846ea2fb07041b04199895e06628bcc46b08a60eea27ac4f50b7545ae1fd8470a2cf07f410082e28f8b1f143ed51618a4e159a8a1c02f213a49324c1c5b513054506155832499f3402c67c90029e233c4421d8f02a2771afc35e906d029510962128bea8ff31fe490d512b82f243da87fc2f7042a43fa88ac045029543fe15382e2a1f30dd41b8846aa1e70574174908921e308041ba85fb09fd0bee17d91db042a1fc2863c2ff06b942fe15382e4a17b422418350b983fe07f468d5099884211aa84bc4ff08424222843c471210e11aa59fc1710f531ea459f4727893e072c239467b8caa05bc0ccc67b0e4e066218bc657062d13f632a84fc996f02b41988cb6a12b12dc8ab47058e0a03d2845c15d05d11dae10a823c8c4b079c47344fd868218943b584fc9acb05f46b2832495af0bcc1768ad6a10f055c2195069842a417617b823ca0af0a8c87b81cb05d10b3e0a782ce8ff31fa43fc5051839612726adc2ff1ab501c69148070a09314749354c01805e300281fc12103b940268248ea51d3a0f7474f4ffb9cde399c1f28dfc9edf14941ca4f6b830a05f42194ead805e493402a909c922324442914d3d9a7a148a754c15d05cd135e26b87329d4f49e439b47b78a4a1eda44ed0331d6e0f7c81247538ea6227270bc1e50662202a5efc03517be49b41034defa42a12fa6f2c16f23c647d26f0d10921720a026edc00106f9376621180269b97372c5bf4d4f9a9e3dac7b083db1edd3756034822c8e7f147c658873f0a8135de36781e91aed372e4e4847b16c936de35486b70ca136d61d784709b63188c0a790c29b57017402d82e88f3744a41174211a0ba08423a1c7430f36428a6d2c3e507e5365e02a83509af311e48514d77a43249441aa4d718dc60e4a6b6c02d1c2d359608e81dc9ac7074c0844d5b83e20d8a6a9c1230869)) (q (ReplayFast.packedGroup 6 0x161a4b8c259220514c62bd853091b7142c8e948bb8352467a456c1e711b51086317842091071b3493948778dae431a435c631217d20ee31890fe859f0bc416747af8c5e4262212c663084916ee33288768af3197c84a44f58c6e3aa2156c5371ba9040e2bc8cdc81ff055c441408589921eba03fc2ad220e0ab42cd85bb0c1a186403f8105105a1004346860512e2099483a810301fe02142ce838717164a1a081c6b10d6e11c4828908681ff18648ea89af164e22b4489407f90d618141b8852f163a20b430c859b055a021403f85bb107603fc08180b7017e098c6b2913d057a13d454d486b90760ab403f91b104fe041413245bb90760ab443585af165646f435b859b04ce09b430685bb0136072c87a48af917620f423c88ae90d70ab44359106a21b49dc1365107820a09b251ec9d9147a0cac52149ff93fe4392435d1b710d522a65348a6308f2258a435c68d055a1614175883b0b42186430682bb060e37ec4a68dcb12f60ebc62389af115227dc8ea886b12253596020913a965701748d84a2d8396126a4e9ca2d13a60cac51742ad880a0ab2552c0dd021129be1958ae68b7716ec183494fa21a253a3fac7f5196d28ae5958b24855b0ab4136859d0ae22a948db82ad10761ac435b84010c1a45846b28ced1ac620b413290750c0a1864346849d1456244c1fd8a6f08e64752537d10714de0af285cd137148d359641d859d154a18348b084010ae246dc1568d6493ef27dc65b4d6581d61adc6b182650a620b9c85c8d64a0f70a8c88f4d0d88ee298a552c2ad04da183415682650ae2100429891b7056e0ab46b1883b0d6e446a298c5311a1916ee15b82e887f714bc1fd85ba8feb1fd45524afda29627de3fa8afc93eb41ec4fb497183e20d7a156c405055a185c41d86050c3218348b0897113e90ab641d85710b3a098c30c860d239a458415650f5856e49b41334a5592b629541798a42a17320547cd85051e45359618388151c3e3dcc1c58f2293eb28ac4fa4d3f821e110c51c49f584ce15ec0ff86a90d621a3c05e80bf016e43944fa84ff04c2478c2978101020e359485c84bd21ea34fa4b8c53104ce09fc8918970855b477468d82aca3bb20ec30691610c0a07f42988a2b16390ab61dd8401055901c60178070a3a7141c2818f70a3771414284850b204946c6298822ca33f01142289274a2a7058c76a513794ce0a34518511b85d20c1a85cd05523c922a64d788a8a0e314244b34a9b84022a6a822c5fb14dd40fe01c8e069ab714241034ce99caa40547aa900300624a4c642483b880a1adc41d90b91226186430690f9135e22aa41dc089107647f413384010af616ea207c095081d25364a6921a93eb185c302898289eb100427a48fd91fa27d24bdcb25127f467c4c848fd85e624fa421c1e91079104e20988fd05e625ea41cc8391085196643d88a510ae228444488b30c46129c32c4cb78da20d62595cb1b08f22642593d21313692c561ef8add8a164a3a494c2ef05e625da41dcadd217216dc04489291456159435b90f9135e1864455483990720bcc41d4afd8da2172a56ec59b0112483a569c119029520de17982ef106d2ab63928196954b1b442e4431b8d2e0c6a543d213223626d2515c37106de0eea502c255016e09a24a6c1e903ca25324fdca05065a0cc44fd4a0595f20cac51349ff84a60aac88f49f593ea0bb44a7498784a6099a49dc21505ee022411d493584fe08ea494c6051639244e30b860521c924368fc84be91fb104c569487f930e0bb4556484390fe210a47bc8f7065a0cc44ff48f794560cac57e48eb8ac608f2416c1ff04c9084e02b8212804724a401185d104d91d9e0a381b28b5b12bc8a944fd8eda46ea220c58b0cf90ab629785ba84f720b447540238d52008c8968d5b04f6264449d88d484f7356c0118913018202e4354912d09fa09ec17b8aa484f7356c3548023225a13f422089290b5216b485980b90182244c35885a104f61d9c131859b0b32480c49a82eb11ee02044869119004e04fc0ba88fd0bde127c15684bb035d2436448828b10e523f6303911891ef225c4878923127223f448381e90992188c19692530ef249923b3c27b1ab61aa4011912d09fa24a42d58913010202e40608a8711ee07042749251004d13f641588750516224a13dc9290ba2244c11f904503fa24a45418d5b125216b401189130d5244b422085a90b5616843b384fd11ea09ea44bc6cf112d09ee85986a9225a02e435885a10d6e2cac11f8267003a018492b806924922434674817910ee0c9430d827b14de11ca47ac0cd01962a3227ecab5051629c213dc23f04160914175827b150a2a345518a9d15321b3c26484fc8ecf23cc49188fd01ae09ee11f82670416091c90c827b0e9e1d9a220c8f5126d10e601f80c280471aa48638d5b052e4a5421c89290b5a244c05386b7162a2cac01f80c300462a0c81f8cb705d624d48388991161e2c1c5938a0515ba079c26480cd096205b4197865723ba1102838c28b05e625ba65bd295052e2cac01f80c300462a0c03685ad20e232dc4c85071a52a0a5c595803f0186008c541806d162a16b40f380a703e6474c0a68cb7161e2a145028add099203341a1816d0e561c1c07a4cb7851627a45518a8b196e2a3281fc8f50873356c48984391252166c133809b162a492221cc9131ab6) (ReplayFast.packedGroup 6 0x2b62149cc8f1ace08346cc8509040a1cdc3f3834b068e4a5c6c0856b052629dc2c94293819e323c6b380a7041a366428482050e66416c3db8d7b00160d2c1a392971b02082c1a283e11b1a06a44e98b37075a08fa106cd671a2a0d1c1a58293103a15dc1318261180a0d3c647803504061ccc39d86ff056e34bc15d820c82e7044c0b99122841b0d2c1a3881d252e3604048836b019e07dc0e38349068a3144888818f021a02bc370828b041a27ba1a7c34706963454149881d0aee098400f8263180a0d242df8d15019e323c01a8d671a92080c39d86ff069e0d1c1a5881d252e36040488349068a278405781951b1a0ae469782c1172a033c1a4834505821a3455c49e19ace352468a834f019e082c1a48345051e0ae469782c1146a2adc2eb823c852734540678c8f1ace082c1a3834b068a29b467792970aee098c6c08261180a024414982bb1a920d3c517875584760ee411e4293806a0d1c0e3834b068a3144888818f0406278c4f0832d052627b4148859b13d50a4e39b87550e761bfc149832b015d29b6067834706920d2c1238265014e034c0058d2f061229b416082bb1a91252e1d88d7a903b033c1388cee88ab3c44224843d203d0f0e0f481eb11a9023e655881d049211540478d91099e0ed42038bd701d60f0c8a1481d811e252a22ac4550a1214146f485d7049111562de808f1b2211541d9824888ab023c6c884090a821f743f286e30e7a081c926800100722f5c63583ab08aa36bc6e984650725023e047850b162a207494784cb099e42dc6e385d707ba37a240ecb150b7a20745eb850b049210245efd28924992c5640e8bd70786142c01e84cf213e101a40ec50b007a023c1dc82490812081c39a86e50a8216f426bc4cf020a101a047c08f17ae135c1da8d9089af308401a850b040e1cec3c7881d1942135c6e3481d886e33d226bc81d17fa37a2047cc211a5603c40478daf1d5a092426b8dc7162a252e1d98d9089af0f0c26584cf1296135c6828bdf0a122fdc6f4408f878600d426684cf2212338c6468dc712963414138808e991b0e9c58a8d9087871334267805300aa0f0a26bc0350996133c5fe83d118ae0f4c6f484eb1ba6023400c83eb218a0db426b8d911b5e1e741d9824909b3119493444d783ea003426b811318d60ae46a044d7821e04346a08c8d1ba5093e28a927c8423011c061408f811e08420bfc17f024d084626b84d309a2084412744d7840e135c39984d90e8a093a664c5051991135e26b8206a4f31b742ee51e18c5611aa2ffc60f0bfe13fa2dbc34b0b6e1b0a587c1ed017e06c2563c5ef08a61872451c4c916a6286445288a3098a2d5c34d81bd03721a5493c864d158e17bc27f91e10c1a2d6a563c4c709922d548448ac7161e352c21d8d56a3c347841978aed04b62f4a93cc4c9256d49ce0c19278a3a700fc8e94b0f85d60bc4176927316b22c3c31586db0ca149ce1789272a56f2d6423d8b52a56b058c5f052b38db21b5430e52b1a0f2411484450d5a48e00e408690d4938311ec4e052af88f62672956c5ed0bde2faa955c1850cd60c92953cddd0886366a29fc53f0c814a9627484fb0c39478625791e10b594a8e287861ca3fb0dcc28991fca53f41442f785eb03aa11ba949c049070d49e60bf8026a4e729642b28b58879f107c3d7920d08da1abc31981cb20aa13fc1e7849ea4af074c2395251839a127a8bac18522e9198e331866709fd005600a8025029546ae00891aaa447162c6cd462f8a5218bc27f521b808e027406140038992131400152138ae615d424b520f8e7a1f028fec57509fd1e7e01b915f0f3e0df28f2d24d1921025626484c5012a15bc1e451dd899213142638b6d072e2d5a1e3c01b0295000e3cb86e30f421e1c1e3800306f9457e26484c522bd0cee228833aa3a7027401351b18dc60e3a8cfc4c702c610f423f913d0f621eea1e2c4c9098a15ac1e2488f8992131c44751718f7e11fa8afc091078d452e01d844306f6438489e44b3832212ca89ec4c5098e043c20b47cf878e1e4c3e7513b8236009a89bc055071d448e2f4829ea20f1b5c1ae509f81d6427a60bcc170f39440e2fe8609130543fe2ca917092db02944b65041a08208c287ac63308e13c5678a8f0307b63c3a84ad075212a0f5285fc5f70be61b0a84cc62f0d8617dc239509581be0a1214acc710e6e1d5414a47538ea60a52842c52d045d41462f685eb0d8518a609f81452249189e314862709fd2b7e2cb8ade95eb1594181824495271b6c18090da81f707ac07d4a498abe2b3207dcaf501f528ce1488cb6879b0f341fe407b8c5611c203cc07b000201e2470c8e1146623a41458a4891df2a4c47748e38a661b0a470c8e305220a3447048e3945e0a3c4714fc3a496009c892805d050d0a260fe82888e231c44230408383d6020a3a8c4c90686169c3a882789d532bd407c4dd58072081c8428132885b17bc21645bf8b7e0af2675cfad1f86110c76a497f838a073405f8ceb12fe051406c4d659c560f847134cdd8d621a942ee4b2b8a96155432d45579bd6099a2a6c54d0aae196a205c40b04910d4e368915f06a504f60879266826f04f40028136964f143427585730c8e159a58ec1f500a61bae375820293ab0cb44ea4a4d814a4a5c91180269477275c526832f147528a61968a2893f727ec93c4a9b805a))) (q (q (ReplayFast.packedGroup 6 0x19ea042c5a31571007600e88b103f6007406a88b0803b0dc41ba846d0386178c87c86a7247602141b286b706e6074c35781cb093e228438f837106e60ff405f84072342224c05f837106e60ff400e836f09de121c2ee8563045e0c1c14388250cb33e547cb83dd1f39121e2508263240643bc444887511662cfc4524365a1f21abc1b9837506e211b40e5849f097e186425e41718bd24162042c08502e242ba0fdd165117905c6042883f08f2184c45e40d58c2642ba068c6d1051a1732042c8a106e222c487c86b706e60dd423681d307fa072c357849f0eee0d0491d85e302e2021495b92bf2416062425f88bd03120dcc1ba849f0532229445c85a321ee1962042c17111624b040c4837121f21adc1b9837508da074c1fe81cb0d5e127c3bb923b094212f421b883f117a05341b78373116622941de914902de13140f0834106ca02143e387c90f9a1d943d58729243246a4066820b10ea4484415408582de07ec3fb84870d32044c92f80850f72034406a800ca583482c95fd2bf107d482e1b8837508da215c45581c30396482a0b8c17110f722c443d9165117a184c455516588f220fa857c8ab10f711dc41f4171a47622f41b8837508da070c0e584a1107e11ec455920b02e120e61de90ae8eef0dc41ba85e310f51c7e175883882e320fc1b8837508da074c1b990f90d6e0ff40e586af093e178c42b887b114222cc45281e102de0d0416784c50e3e1da406680d70eee20ac43a817122ca222295fd23b08f622f295ec1d10d85436631682e2a0b3044c18482a120b2436295dc1790641107626384c5083920e61b1883894db01fc8a346db8db60d72170c2a305c60b843578a6c9a6f424c1bf45259a6e01da109c52504254a2694488c0a57307041b1522d83de48b295bc8bd0d9a22e2957c36f06ea051c230435f83de0d7a947c6dd218d45f636b917d21ed19ee4598889065e19ea944c857095222ca33ec32f0cf9217e0e581c3035d2096412828b10bd48ee31590f8a0d7039c83551ff85460a4a8f1c4e309da152406951bb82ea04fc0d751ad83de06ba8c0c4af142145c61488a46921b243426150638a26418a8a6d14d0355323e6478a66a29b05e41875149a2923a1401b8f58a29300d401e8eaea28712343364dc387d20f7c6e1514185660af2647c8e7051e28c2206c371073a1034647513b8ae215cc3615123872e22a242ec86510460a2c42e4d919b220d8269ac4e31a6943ce009808aa13f0e7431b90f2a12f181468f508b84a60992831d0e509fe15dc1424afb8da61942514c5710aee451a503c96314d211ec52e49fd940e28a44fe833115f528a61958a289e2347a48f18f10a03f112478b48c991e2232423c83389ec3071435482849e2341d41414de984ae099a6f2c157191d374e2f7843291b746ec46d8f610a023d7a304c5fd0c1213fa6e3c8c9067211ec4774dafa3d241d26ccc15708dd2fc62798bf09b270dc41ce90969b2307141434d8d854a41e26c3c949057910ae1b8839d02ae11bc21584fe9b031a9c8c04d7b8bde47f26b3c13f0185352605c91aa9a8316bc0114d2f84da34ae04d82669a2b09bc1564d058b36099a67ac43b12d533be346927c99c70ab41ab90e720f24422655c68d2501328606e8286991f18ac2374c8d8daa44d22e4c6770fda1722635c63721152fc612b903a92f3014c5f845918b22442209ac43d02691c5683a826889bf113c63543f987ae0fe44bc44198afa12441eb43f992da439c1e9436da2e21e62050c0a107f20f4a09ac163021e0db4019805508ca106426f84db07261e7438a86f9001a04d405480728833058c087803300aa119420c87b90e2a1be409a80ad00e5305e60b839098d717bc5c7c48b086520468a480f68e3f053c5c782ce89fb078c05684f8833712c4408819b0b0a1c7c27e826698a30bb414689f6833705b4197819a984312a46f24c05835e49dc0d54bd78ffa02c25ddc27119612e56245885a96c3102c8284b45899a46b259ec5f905652c56273859e95730a4457e49ff8c2e27fa55bc459178d29de0bd814703da06ba20dc813139d06de0878a7909aa106a07ec041227503de07b81b701f929b60e58324946b0f748314a2f865645340b691fe860b1b6c182835c94171b6c180835c93db1b741ae49eb8cca45024f1c1f124611106364844093c3014c281835093a748ec16849c19dd6110c7f549b98226448a4d2c5050409156e2a8855b09fd266e35783249297142c2828fe89207143437f859e903b207423a89c0903b2d8423c89b88f6f1edc40e8b4508ee269240ec475255d1ede4cd8b3508f22cf237fc4eb09ca159a2c9c4f709d2167a144c1ff051116468448356869f311c15684f4852718b4172420d854a0b82069d1190bb902c61068267191e34540698c05016203c45dd829306960d1c94b8d81041a36641f2856b019e44fc0b987330b86416c6c987b712950a4e1a58347252e36041068d9901a630141f2856b1a2a02c41478c8f02e714242c8913e8163034c602834b068e4a5c6c0820d1b32323c89f803501621cea069c20d1b320d2c1a392971b0215ac1b580a701a6359c647800b1a5e142410287330e7a1d5c149834f07c236340d48b37177600bc45d8d870bd205ca1a7cd15041a366428482050e6e1f9c1a383451206164c146866f0cea36340d48a0b065e) (ReplayFast.packedGroup 6 0xb943528362922700fc8e448fd8c22180427f48e3851628c2461c2ad188d23062328163021e11fc3dd86e30f624a0a45fcbd3056522f61f68fb091731b242c591f2916f162c4fb47f5883e11b23d4c7a90fe90506213814108c122d654389af16cd019e0338ba28ab315642a784fe9167082c87e852d081522c60728026914f096c3a1c61709fd1bae06080b9104d00060008009027113c6278852d0a5601ac013454783ea1baa109c743042515162a384d10a8918f60168cca8b8b171431e8546912b14bc471401d803a2932448c01d20c5182600e8608910f007456f4885803a478a440c01d23d921f600e891290f300745f840fd803a03f22adc01d0ab517fe00e85fe90e700748e94663803a198a1e7c01d079d18be00e862e81a700740694871803a49ca434c01d1f8505de00e817690cb00744bf454d803a1532313c01d0c4d18a600e862890c700748bb4861803a440a42ec01d1655216600e90fe90ab00745414851803a493a427c01d1305212e00e92449093007466840d9803a0362423c01d199d211600e922a908700748554841803a439241ec01d239520e600e916e906f007488c4833803a41fa418c01d207520be00e8cd2905b0074830465b803a196a414c01d20a5209e00e905480fb007403e4027803a009a27fc01d09fd20962fb848d0869208e10081fd05f24362410c55f0c562b3240cc1cf2579100e36484028feb129441c40d18b4a03423cfc0cf16c11d261ef879e8e17133494f467f813649b2167c4fb059d0abe27d82ae8cf30be48ff466b83d628ca106c1550419194e00e826f051244922d6c3411b6113a68c88ad088070a3c8e04313869a23f2180c1e10b590b3e3189228855f18c415742c781ca4a4213ac2ed1aed09ce8738de083370c04167831303364234139828904ea0a2c147889484eb209c144427383fe099c2c28265105209cc0f5889084e707f41638f7503fe3e140538273116e1b444484273851209cc13a82c70e1632fc44a42c7858e0b3e45e8312859307ac38187070cba1dfc40c869305910b1e0cd88b9058d0b261458358858f0c4c0cd908d051209bc46b88b7058e22440cd820103fe447c14481fd10de2e1411f82eb06060bdc0368843196e1df43c087650e1221e41648887105220f465d8309059d0b2614487cb105d0b1e0cd860d033618644bd819b0c3214ec163828904de07fc4218dc71b960b242d287490fe90b2641b82c910f90bbe17782bc8687070c17443139166224410081ff0336447c62681ff05122154412826711620c042c28891198622da180c8b903350bbe30c814a85930bb4177884083f700bc58e419b8592066c0fd8b850ac62ae20fdc2eb03fe099c416830105120d0c10082f706060c4c33c86cb066213a433f884b10662164424866b06460c840a7862310a2194c0b584c503f6100c427467f905a07fc1338679065a23044434679814e0a244408845118607a40a786cf0c4619e405f883105160d643c08709113119e61808289068608040ff884b0cd60c8c19088b50ca605ac26281fb114e100e94a84030b250c4e45f81ff04ce161441686cb062613a4405877b0cfe1fa433c467f840207fc32986570646221a274c1eb03d2208405f883286271b2c0ff82670b0a385c3bd87e90cfe12c433c820103fe194c32b832311090b26180889083370c04432831306020a241a1826f040207f40ff887110c613a4365819b10ba208c7ba8d111f0a3e2406581eb184209d418887810ef206fc929814d0592187c1748860833720b405386cb017e21a442381e50335210e421889090db0f8472e44e990e20cb4431431390e208040ff832102f20c0418988650662211a189c301040207fc19081790cd6219443688470d9607944ff4301916213a410082bd06024a940a389ed062513a617f886e86c7070c1b1431389d213dc0ff859f252a09aa144c87303fa07fc68d828886032a4c1008301057a184c00a42c7840207f463582c705f222ba163c20103fa31ac86c88ae851321cc1448d05080d0b1618982c5058e430a682c1fd03fe429a626c8550656221a042c1eb0109308619680828513039c2dc82889573164c552c1ff04cd297e0b18cc493ff07fc13382650b0a029c61048c1840207fc95d48bd817e20b245cc1ff1a0922ce0ff88b1252a0992458c1ff236e46f42c982668cd706143354691840207fc88f46818d0210ec21e8ede8d033b942248fe48cff1a04348867e91571abc35392b90649229600e89fe914314b411b910091270bfc8754889835221ee04e916890eb17442ec905090af447452e483f8a3e14142a1482b8a16140c798466b840207fc3358328904b4a5441641b7831e06da40fce931f520fac7e047f78da231323e6c50d0b3d1f2630684ba8f8f159418187ab811209123bbd163039a207a394c7cb22f62062292c0310a491c7e02a909c8cf7413475145e39f9628d47de45a7a0423ac41f1901a89df297c805900307b6404a243c2f303d228ca1bac07f19410dce0e983fc86e307b405f8aa4862f091c14c831686df0a8c15e43658dba436a125c2f31c2d07ee2d3824a81ab3f9c4b58f44803b21ec91d883f117a11ec455801d0c32230200ec01d06ea0dbc43d837108da43e441f923b117a11ec4558461057204a41b986af092e072c33786c7255e4a2442b81e1064a)) (q (ReplayFast.packedGroup 6 0x13040fc83b11afe1194359864d1a9a05944d841f9899a22d42428249081218ec0e88c9283b7076c0fc81c9011e0f645c98485177e044427b82cb17310f660ed81c9011e2f745e583d924ee2efa1ecc1db03f20724047811115ba2e641ee82cb995a2f8a0edc1c9011e16340ed81f9005e0f64165843708b225ac1f742cb8392023c26684cb05950fbe6c583ef0bbe31521ecc1c9011e133426583d887df25e4290843e83f3072404784cd099607e461983d988ba0b2e3e488b483f30724047858d173e076c0b3848907de09242608c93005a04a465282cb021e34fc0fc870d09aa0f643ae4489973e00b40ed81670392023c266872f194a10f4597870f0de225e41ec84591361102e2c68da887df07240478c930a0634fc2c68ca483ef1cd4372852283b707dc0ed83ef0d662e7c31d864d0492102c204883f24d607443f2803d17321cf45df8b9f0392023c93b8ca7172644fc5f143ef886e07240478459177e25ac5cf41db83ee128c359843703ee1b0415d84a30392023c26681db137e058c35e41db8946072404786e907de076c6198c930b1a0adc0b1848883b71cfc0ed46e98392116404746c18392023c22c81f709461b0423c82bb0392023c1f781db1866324c2c682b70913251c65283d9059628e438685030dc6122412441db899a076c37446c1899a26f40b182bb0392023c35ecc3308b21ce20edc8a9099a26bc35e81db05fe08d42b1896b0d82346239fc1630e7325ac62a46e189ce159a251c6e10576128a370c6e10606058c309895e8dc3072404786e10b1a193415d8ca5087a1e2a370c2bb0946058c26083b30dd1128e326878a83ef1b845da8c8b03ee00bc25186f521061cbc6ac810f087a04e2397c1c90b1a023a251c02f0946367c5b746e18dc2312a380c02f18451ba6124840b09af135c92646e18392023c6418d5919161aac26686b90dc222d432883b319ea3532370c1c908ba023a360c28723a91ace26688b483f325e437786f50dc6420c0fc8b2f075a316a2efc6f521062cba2b7d11705d10dae086836a89ef0fac56e44d7a136128e017805300ed12260fc83ad193112160e48c27011d0f66652846507b10fce3a290e287df0fbc01d803117310fbe62a802d177d0b2e65282cb18650f060b28a38877f11940fc926f24bd0dae01d86e883f3119485141f782c605945da41d78166306a0e8c03924d507260eb84a10392074430c8c7d03ed075e0fc81d684e3051c8d641d783ae132c5a38b4d09462ce20fcc1d7099a183494341f783ae132c5a68b47095228420ebc4cf03f20fbc0eb827103ee361420383ad077203ac6d18bcb00aa00c4222836b18c2058c03986f90f2248cc64f436b987609c41f781f71b0a075c1d68da31b82119422284cd09962db45af84a50c322dd2138c1d707720f6c0eb81f9099e07dc5df8407075a03ac6bf8055213a324a0fbc3b303af0fbc0fc84cf077e0f8c1ed83f303ee30bc20384d701d62efc1248d1904c633cc0eb8c9283ef0fcc1f783bf07c607e40fb8249099e101c1d383b501d62f146078d1d04c633dc0eb8c9883ef0fcc1f783bf07c61af40ed84cd099607dc1da8b931756102c659820b17a20a1c242846504c62a5c1388ba683ef0fcc1f783bf07c609240fc840b0e7232cc01681f700aa0dac267840701d601d437786e320b60e4453a83c10dc230e408782631a4a09c468143f387de0efc1ed83e103f20fcc6ce84d7074e12246dd44e18dee18f2244cbe3099a132c3fe8cb30f16377c64d816308ca26ea1f7c4cb099e2ff41f783d0877f07e426783bf09c236146e783e9182a101c26b80eb17963484244826319f9122612481d7193d0efe12481f9099e101c1d383b51b462f2c0758ead193d07e61df81f9099e132c24483d10b7a13dc6c283b51796092420484cf09960f442ef8c9e89ef07e424483bf0492140c26784cb07a210242de8c9f007a4a2a1dfc1f9099e132c24483d1076613842eb8dce83af00bc3e88ead0e661c040eb41f983f20f6c1f086bd0d5636741d985dc83f30f6c1f185bd0d821af435986ab0d72175c0fc84f7075e0efa27bc4f7049210242b78bab1902177e2828bde8adf092435e86b90ade075c1058539074e098c5df8c9319e61414138873e8adf1b0435e86b30d561ae41c483be89ef1b0435e86b30d561ae461783a7077f22cc29c41f98bae0924204819b07c612242de81f9185e14541da83a709fe2e4c60785df17de0dac0fa85050a820efc3ee41f98bae092420483db0b7a07e41da8c11192507e62eb8249033607e40eb820b0912133411f8739088e22a42ff8a5c83f3175c0cd848907120eec28a84ff04c6177c1c4824919661e94204836b0f862f4465281f90ade1414397448989d613cc27b88590911230602a88c08f4b133426587a48f8713342658cf71a061e96242846516d91c0682d8bba89131aac1f7848909c2373c1ed8d9c89c30f9c1f08d848913139427b84f30766034a1f9c3f3185a0f8c6e743f387da0f8460a43ef89d6132c2678c57216e0f4c1f78019138e43141f784a10392074422f81ad07e631dc6ef8c2d1b7611940c8870087e713341f68c0f17d2306c1da846509c22e4a1f7c3ef1b3a0fb460443ef87ce0fa4616416f82de0ef41f787a50f4e1f0c1f98699091122ae5cd8941065a250a1b1c84111010bd617a88ab125e) (q (ReplayFast.packedGroup 6 0x275a661c4ad09622da265fc17d107132ce154832085570aac1914c958d9632544054cad8016132a158c25b05620c92641cc831ca13296279857f1812076a64fc82708dd2f4641b8bd09937028c1304c99824620e2649c46102461c42645c60710b1320e8088f5119924012432c865248532060588dc3001531f63158afa8a9b15340ed4adf95be076a63bc6d50d1d319e2f7812698c3189c34181da8177155427f40b5816a02ec0134c5b9e4a31e47cf4b9b82f62e6a62bcadd1f29315632f81da989b1ac43474c37827e051401343a1874230da5cdc1cf103205e45cd462f8d5e18ba625c0130b1930ee105822b1167033c45948c3918631aa61ac871093119163228c349873144c30e4c37869220a401381d702420ba20afc15f03ad1d46183914081af035c3a84c358b6e23f2619c963148e0bb451b4c2f83ba052a616ca65094e276a613c4cb0c39308e25889da899f133c87a84fe978b055c5e24ad18c662b4239fc2a50e7d30860cd8608983720a41834c1589c613b430e4c11904e20a46044c0f981e341a442c6d9110a17742d488fc981f0f948234c098a5218e24a8c8ab12a12ff62b1824483a3147c0e84b59a47a2b3257bcb7b16b22bdc59f8aa097e300ec75c4befa2a638aa5f4ccff0eba24a44c5475d8eba33925f1c16502ce38025efc1d320be0a1a5eec3ad188d2f462c184fe97972c4c11d4bc5884611b2215cc4f085603fa5dfc48921612eee4b791a515412ed651f865714d511ce23988b497571b1c5c043298652199454b4ba7952225bc23d8aa0962714b426041f9868e076c0fc8b1297471aec0ea84708c5f160c3174b9f8286009a3afc75f24bd2e6e2db866c97331b542ee45ff8b5217fa0afc01902bd2e4e8948230970b071c0ec810890af215c5344b6f966a13340c34b6183da06b25a2c8b309812cf611f824505ee26ea59ac1070202075a597ca8103b52cae1a58283050a018411749838032260a593d1e9080d08be459822e82df129c0b74b1d824e009a485c429097523ee48588d105da23ea58dc5731627199427f4983801e260a56fcb450c6613fa55ccab916252b5e23b892c95a30e7429c4ab9932211dc58d4ab5923e233c484827511f1271e55a89c716492aae1dd83ff22112a5e33484fe950f0e5c1dd4a83872e22d23aec75d05e22aba540c6350c6213fa53aca8111a9296e438849c85131b4c13782890c8a14843044a4d968a442a519c6450c96076a4ffc57709fd057e00f815e938f0bc44c849c5813e03a24dfc3610d4a0c9242ac19b0daa21542ee49bd8892381221fc20b019e10fc16e85b709fd26ee65c83ba9363082c06781d7105213024d6c22f02ee20a40eb4983803621a24bfc1cd038a06ba4a3c1a70342075a242c485214a12ea37ac6f5210604da4a0c235222d244e873840685630ac427f49118d12132a476c3fd080d225601e850b122121d661a852290a308cc8ad42d385a632e2421c2f71971014e029851f11d920fe4598230907b2b34289862690670aa401341198232009a351c6a3248d20be438849a9027198c24b47c9823a057a20dc81315ae106a3e1c82708d91e96331849c8f17143493e475d85da0bcc561473f82aa049a39cc6d90ac244d217ac3cb0cce49441fe425f85460bd20c0c25f03024622397c06500c2075a21ac6c502aa10d2387c1111ea91ba60ce81d68d870ab465c82fd20f11b0630388908d7b0bdc42846b987aa0f4c2be849a8817041c20546b384fe4922102c20502ce058c75d42059c2605946ff408f8a120812033c08f00cd1aae04791c88c8f023c48945f9811e22522efc08f10e916de047913a8b1b023c59e4521811e16da267c08f2131133604791d08997023c82844c1811e4102251c08f164d12260478c36890b023c555443f811e17e2205c08f1085048e04781228813023c41e43ef811e469a1ecc08f21ad0f460478832877b023c41742cb811e191a124c08f210107e604790a883bb023c83641db811e1b0a0ebc08f03b9072604790bf1aa502ce4b18d0d14b9023e0ed83b90392023c2c681d701660b2c0fc846506ee07240478ca5077a06a43c584c104910ef605981c9011e132c19984bc83af0b2c0fc846503ae092612481c9011e16341de8ca485970f6412483ef05960f421f7c3af03b50f4664c83bd971a02ca165c0b30392023c21d840a83f30ef40fc84cd059626bc1e880b312d6327a1e8c4cd05960f6445781db0d56132c2678bfd07a2139427983ef0112034c20343ef899a22a4165c1db0d561ae416583b90ca10b2e26683030c260b2c52d43bd899a133c5aa41f9899a07e41de928683af02cc1bb81c9011e10ec260858d03ad0ef60fc84cd0c262cd4165c0b306ee072404786ab0d7210ec260858d18ce0aec165865083f30ef426684cb16d902ce0ed83b9090a02cc64981c9011e0aec62a8039098216346c5810f0492102428281d1040e499c3998479056e1ec492f8d32816712146a680b318122f746c281c9011e133426584cf03f222d422e8c5502ca0f64124863f135a27141de928687b30ee40ed41f98392023c26586130f9102ce0ed83b904920724047858d090a362c059845d18aa043c21b8c930a0a29e46b540b3899a07e405988b5090a0724047858d1b16076c1d88d7f08ca0b2e266856514c507e624281c9011e16346c581db099a) (ReplayFast.packedGroup 6 0x165c67f492b8c960cc41958af0924b249446884791255241e49c832d120d35fe5838ae7065a2d3258fc5b70f992c465ba8477139926364c68b1108ea11e44da4b11932a11dc58b498d963e263423d8b1093cb16942d189e4970f35fc59c452f8bfa14bc5c34ccb8b2e332a6bfcb4108ee26826b5cebd08923d2a68cc8f7141133fe34486831439333e94086df0b6d2eae0e58baa80bf0ee402f420f90e2127a02fc05f020a083a14ac0cf187a34b40e88c7e80bf083c01f808b00b6017c14a807b0c2602ca649cf291e3221a66b58f208d570d2408e91f0852b0ed414a464792d63b3214ac20f020a0a522d5c03b2271047608e8cce852b083c01f808b052a0d142d58295041e00fc0458297068a083c01f808b00b2016c89681ef0c8e1a9c0eb8db502f6324c45a4295852a083c01f808b052e051c50346318692205468545ab852e00fc0ce81a30d550a562d58d7f041e00fc0458297041e00fc045863100b2016c02f829519fe066c15e85f10566462c47088a9244243d468c4631841e00fc045805d00b633fc173863110d135fe2d58da3102a35fc6d5cf951b5325ac7914da38b56083c01f808b00ba13d44544d5383d6100a2d5c307041e00fc045805f167d14e62d585388cf7413433d8d5307b63a7a628cc5116c9318e2c58b68971f318c2798b8e9b3b0d24414873103ae05d425f4d8b93462d0c636c479169d22f66368e8f117a3eb2636cc6d07ce0fa474c4c6d9f960fac74a481f98da207a6c2cf2512d63e7a22dc50324c200dc22d4d7f9f2a11247644c558dae31523e2c7c5099535de0218ab69ad70efc7964d598afe15ec51944cfa2a2133a6a9d04d1d39353634c918297470ebc4764b2f97462b7a50ec349165d083e136820f143a083c4128d338c32281a692d07504c921a635b88689a433c446274d1da10e22d2681c42f214531b663691af1d3117f62fe8886999716745c34c6d87ba0f947474c61868e275218ec31d08c7118c159422384ae088a422c62d108931464e4847716e1313e4b692ab252d055e238846b02ae137a370c4ed0dc12e2e1968a3e92af255c196896890d333fc14a886911c12e1e3698c60962b07fc092927f04b2009a50ec60d1049280e13289f98aee1f32325c9f9143a0cb450146458c961912514c841050d01fe514914700fe167a071c0e31091266e7d78add1e61088e11184fe9307284c5a8833116112096940857704c91e162798b148b4f233c48f847912310a560099104845f066c442420f84da083c30980b3080a0ee413285770b32066c107883d19fe03bc2ef85d11466166c1d786271a0a0ed41ff911300ba022c014822f24aa094c33688590a3218ec83a846b091a294468e926b1a42169c22484451e2508be0cd857705f220f2107c40519fe03bc2cc859b0ba217641dc820f184e08bc15e80412226050c14a422f880a099467f80ef0bb217442cc822f0aee066c4c1831f15be22a2117c265080a33fc07785d10b3217642cd8c270bbe083c2bb83b9075e066c54081db045e34146818cca852b313c454422fa2263142107c265080a33fc07785990b3615dc2e885d907720ebc0cd85df056e309c15d84371aa60c1c1a691a10382070c2679287041e3644682899b04c1083e132840519fe03bc2cd85770bb20ffc83a83b507720ebc2de805d045e4954045826f04a6004c014866d09062e1c10782951a4240047808f5f1d6220940db901c852b34cc14a8d1d1e6e3afc7a58f571d062094086818f1eb604ec232870d8f0a1c32107c96b1a3a20941078d4d07be3a2a107c50318da0dfc1ef87871cfe3a1c3d8820e970f2e1c5c588251a4a3a3c7938f9f036e3eaa6a9c3af167d34964b58d251e55260e67f82610b1a260c8794d4da03634fe4b58f6898db3d647b28f390a0631b41bf4d338a0a1d4a14acf59052a3aba692c96b07be39f2690cd1d12d6169a68ecd1d1a423d741f18e829a430f6c1ef8e889a3b3a147ac83e91ecd313e0cd8ad1189e2162318c19b10c618c431a8d1990b248f2688c2a30645314667f80410116218c15a8daa9757070c0d5440b8202102a448c19b112122fe0f48c508bff16ac2ff48a58be222fa0a0c4b50281220634888a485930a2c164487da496220243cc19b10f9211e27288789063066c42345b1833620c2155c66505550bd63668baa830316c417a40df81be06021ebc48b089a13941eb801f09ce10ca686c0870102066c01348b3841622ca451c50f11451036206807a8b931b242e44c518b4a3142394c28b0e51341e84f8c46836f00e40db44a38ae2128a422d1671089191e0d381a10c8d34162cc819b10b220dc29c4d0384fa088c3604cc39986286a62bcc571e450a9e15382bc99ff00448604cfd81d2075a67bc1c323410ac60be82b099e749fc12d90f097a3066c5e84c678be2319a149c2f905250b9617291671051298624f849d089a130a4ebc2f313ad257e5308a4505e6257a5adc22320f92cfe62388a895f3291c53482f312c5271e5be8b5b15462cfc57c4863a2ce218a209c413138d33966618a270956286a616cc2d1fce3fdc669c3dd1fdd0ac60cd82b1064d33464548a07244211bc1cf8dd8999f04840eb4ccb84ca332c18745498a92165447e4ccb863e0af2664c59510792906008830e947738f41f58e4893ab275451d8331065629024eac9df13aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2e36b807f05960e661a28dd88597280c36b807f0a1a1f347b78bcd0ae60e646ff82ca8733280c36b807f12061f340cd8235108e15cc2868f6f24fa098c1cc8437075a101c46b83fd1b0a073419389fa87332f346ff819b073137fe05380b1001605841999114894f2d342538b7c9bb30bfc2514bbf8f0a302458f4a0380fe280c36bce690dae0d1403f8dd90d062efa6d7c3c313ed0c3e8f48265061e36bc6ff4e699bb2066c2cb807f0a1a39a417c916119fd39a66ec807f1ccb19341834daf9b5e4a5a6ffc09f07f937660cd807f0aa6263e30288868deb1bd403b49898992263a45fc653050122064408ed480ff01fc45f90cb0d4e46dc4f182ff104a02f405b819b131222a26d1d1230775332e78c896b1eed2c067c3896b1e3d22fe20383bb072e01fc50588a905fe01fa2e5c6cd0b95220670680f11cf1182e1488b0086d7064c1ed836a8a5f2204876443589da307421a43fb806200ec6ff407f87f6376403f43fb917e01fc0ff852f1b4615dc2ce860b07760c1c1fd8cfe917f01fc45f8da30a5e37642ce857703fe10041dd8cd306e914be2978da300fe098c45f8b850aee07fc1dd83fb2502332c503452f80fe15dc94088bf00fe098c1dd8da3170a15dc0ff859d0a5e387649583069b4701fc6d18dd98aee4a026d1c07f117e08fc20085311b4608fc42183ba9b47098c5c2859d01ba244441848bf9bb2368c1dd8585080e0e5c4548a4705f228c45338963117e28da6d1c07f0776368c59381ff0a6e09f43604da387763764593835705f2368a6ecc30300fe08fc0ff83bb0a6e210c13e86c11b472a0c2034645847e22a22fec7851a6a144c8fe8f6f07f90e6669a86451a3d01fe03f8265047e0e6405382bb001634d40cd8645199e0c1c31b88a880ff144c03f43a181720304013439984ca0e6405e80b71b4608fc2cb859d0336029c1dd8101020e0aec005852f060e181454083a1110d0e666d1823f03360eec1cc84070bfa448a6d1c59d00fd1a1e34186890c0a1a1a1e7c20b019e0f3a03fc3bb1086439c03f84069087210c1564cfd95160a345a442d78e5e0b5c67e42e989ba0ba26c9c215047d350e25c81b2835707340e281aa898308fc17e84c0974f25ec6e5828d174d34867978add1f592fde5fb83ba9a233d4c4b5900099a70d5c6c9910899930ff4458c0e111612fde2db83fb03b5163608e858c93eb27d45fb46879166221a1a9c5a506a506965e8846e833f06940cf81d68bef1a1c2fb9142998734d493e8662996f122486648f7865611ec47b42e990520ba252bc18f1d69277e7a8896b1ffd27667348e371ca238740b88e64895f276425784ad14ad27664ef84ab13b115be540856e97d71a9c5f54b8b94d62e2c523432397a6411419183210bee3daa630c17b093130b66618b38878f003c1e3439987320eea5f5c6af0d6e2b7a1ccc399080d212e2898597109633fa251c4a30f992f767bf8ff91f9e0efc7fe4bd18d5e1adc35d8ade959717e427f40a5814a0c7c1304a6f960e29bc50846698cd23442331c663093d1d468c08b4c87df0fbc3a88aca959b3e747ca8f2309ee3a32565c3ef1bb12a9e1788aa695632b2c1768b16949b0bc41798ab094134aac25d49ef93aa13ba4e0c3450c61241e483890e92e302946904849835245a2419ca3b1bed0c4e18989ef12860bc4504482197ba1c0638083e907d63fda380cea507ce3a8a30ac615185a0f9c66946159fd63fdc1ed8ff0884f109c5f54603a53229322fdcc61184d15260f188d487f327047f940538336014c1fc8cc9033615221fcc05303360fe412185d90ba222a4568870b10b10fe62eb805380a6158c121425d92e220cc191405380a609741dd83ff155644a46d182ad06ae14dc2c888210bf616bc6c688490022281c66e819b23ae186c1fc822317a1014e12e923d159a014c45484f513da2052228c6030c2a13fa029c25d077648f456688a9073e281c2de8d4313da066c46d861b00a605240a18d2f004d014e1dd839d086e066c2de860709fe211c380896b1b8608147a38f1b1c26114402947019c7a3df479e8cb70e013666159927f1b313a2606080b910c530b67f383e11fc52f767f58fe707da3a7256dc95712b1265e2d780e28ea3096c27f462f932609b212ec55f04b911464ac828b12a50f3e09f83bc84bb09744f6881517ba22a212eca07033615541d688a90ba629441d983ff0ea205240a383cf132e152c202819b0aaa1ebc27f887b22d2097431784511859265e38a90088ea327b42a5819b0aaa0eb445487af09fe2f14623826704b61d424c4c82719a121f62d7887c8c5f18bc23549519d4e081a455cfdb15ba3cea195c8ab12a2265c195898891ef23dc56d4e878a220e1a742c3db1f813a0e0ff8dbb11f939fe1d688ec9bc30e7c0354ddf891213fa6d1cda3155537668ca84fe9a873dcc70f8f9b1f2a147c50385030062150421b8d4297c72f8c86f44d79ee6387c79190df09ae3e6a6e7c1c106b5370e018803b1c05370628785669b7715ec2bf82489b6304741594da3877641e41ab4b83a40a2e0a0eec1dd2229346630c86830d122b7c45a4cb78c9e38f25cfc149173d2c661c28026869f0d3c11482ad0456056c87a4af1996e0d644418b7e95b73464570832f165924ae84b8af08cfb162c33e464b9256192c58c832f15b52bc628988410c3a) (ReplayFast.packedGroup 6 0xebc04080871a0a1abc35d820f08c2296c38881c9237605d4141876703be0c9405382d7127223d407a87070efe0be418fcb8313990be617c880b14550be66bf84a516420cb457942d793be0b5c6bf89c70cae195216bc9071afe2bdc4e388f5112e1c1433b41c983e6072425781cd13be0c944fd420f886e066c22788c1041e12fc0bb8283064a12844838d7f11ea2bdc44b8bbb14560a2c07d42d385162eea114c59507fe32942ec819b0a26181c41b885902be0c0c15b8563046614d429b917904522e6c5558d1908b24aec13187668453066c30388590a6a057c11985630a6e45e410f82190b2a0ffc65282ff06060adc21b8aab08a611641c28c3518aa12bc26e80c3177629d44408a2b05163f247158f2f14be3e320afc2bb02bd07466118a6a82bf144c0cd815f0c9a152c2ea85cf10b2132c2f785ed0c0e0d2c0e781c703a2332460280a7195907460e783450986126c25785fb1ae9057e02f815e82f3128c093415f856e1654289819b02be468c0e892bb0b7605e48218263106e0c940d98bab0d5e0ffc242861308b20c7c66983ba83a3057c8d185950a26066c2ec85d107fe32940e882290366217c05391cd0016309c20680b28453144c0af91a3033616541ff8ca503a212ec404822711fa17442ec8229116617dc1ce80b2844f3054946866283a317442ec82b70b2a144c309860710b2074442f910f060e2a043628b9b1a31074628984b50cda2874183415f856e07441a38513033617442ef877710b2057c60a82f9044e08a656880b2844f0d5c1148dbd0775057e0e882b7255612fc0af861303360d1c2ef8859056e17443bb83ff09ba4aac2ca851303e60c1c54082d3044e0ba421a838508c1089e1a3819b05ae2aac113817d1631057e309819b03a20d1c2ef88592342070c0af44af894e284451384a5144107462e885d91936144c43884c31906275452e84af1dea3d448088d751f02074431d8c26990721c426185d10bb2326c289819b0416033c3cf8c2710b218ec29b89d514ba12bc641487199360adc309830710e231ac45448718b2a181c0cd85d10a26176450e866d10b2184c1ff8ca519a6089c6238d1907760e144384c9b868a468450581c30336177c64d4d1998aa2aac5ee8453093132968598d24813f466404f84cd04c9326e42c815fa21e22a204fc2611936027c0af49399266246c252893898ab082c06785950bb2174426588590cda22ca4e2c27d13892f7622c929c80ef002403b48c197ba25ac79a8f1d1e9a0efc7a74873887a2302343c29710e50c760fe86868147028c18e484585f22112514c19b14510e76319839c8bef15cc2fb40a58b020292213c4b5084d2dbe1a28c54908f066c4234119840204624ffc1ff13fd0b1619f82c4935b07f44d644e7820e2dba215c4e7085500760ff801c936315ec65248a783fa26c221fc201087d1b060cd86c0878311241e046918d22229a683c50d1637154c27f4a53875a01aa527cb1b2405290e1ae8f6106b5065651e8195032639d2074c39f01d128f676e8fdd03223a6a472ca69146e0bc44b14085947a290c5278a53010a239267ed0bb080d13d610a84f49083194c42082849997343411d43bd8416033c1de4cc9a22245325e8c6a717a132666cc88b4965f12bc6164b019cfe2e8c1224a0396360c9a490cc9f104e2cba476c2b301be08c2461c91f05222d3a169cd07188e0b4c461486985fe22a2253d1ef094d0e761ce846a88a32484586829116a1103e023840f08a207340e281af17991bd617e823f04fe471a2dac3b5076608fa2cec1630de915c61d38c468ad30a44500445183360e9c6648406881f0e9c476436b876601fa15ac11b0f8501fe228807f0ae24a0203fc07f0b3a0ad2141c283050e098c0d5429d8aee096414e82b2856b0ad403f805f0466280c22887851a6a02240cd82ff2502347c8fe82b70ad215dc42384370b6a113c46b8d851602103c4b58eb91e423cac1b58f2e8b6b10dc64c8d851602332c207896b10d23ca2187cfaf12d63cc215ac07f00be280c04482b50b6a025c04e88ec856b0ad403f805f010208cc50184510f0a02240cd840704ca25c41fe830f039a03849558325173e1abc68e4c99880e47a446b4bbf90e2198a45fc0871a1a095445f4b2f8d4e069235ad1ab24ea327a330cbbb14ea0a3c8fb40e9872e03a2207cf271f523b342078f8a8b6b021c6b38d0c84b309641548d0c88a3114403f859d8606017a228c07f0112167420385b90d520bac02f8023218e066c20385b50b42165c2c284511b9636bc4bd459d80fe0224501840700be066c2cb859d0cc2029c5df81610d5a1ad4058896b165e26ba5dfc19b0b2e167468c466184660994187866104b24894686487383362f3443940898112017a501c3af00fd0c7e18f823f2235242e67e8b0691ef3ae463c8ecc91a7132490846d791ee192a251c44f25190e662688d710ddd0b2e23a88d280ff01fc36b83990dae280c1658d35017e029c03f890b219a128c0058dff0236050c6f280b292171b5c03f85650dbe08d450182cb05ee02fc0cd80a7020e04041d6890b177e22d400581431bfd242e05e80b7104e4884236806b0d763262165c07f0dae0e6403f864d00fe1b5c50182cb0182240c17b86df03b314347b7927d03360eb420383fd038a074c0ec88b1177e46ec5e2890b08d9)) (q (ReplayFast.packedGroup 6 0x9b4042826d0b2e0f440f686d303361a34341882d0362073c244472d8d161a1430684890acd1a3e34586850996377a2d4c0c1070d0f460cd86d50b362174347910d10961b540cd885d0aaa152c2b1887109e616a41dc8857057a014c39683d105ba419c12b8b2a90af157c2b191a3060e066c42e86d50abe158c2a5855510e216a48d1885703b6166c34784b90c6e22d2438c19b10db181427f485786920c1a425c6d50b36066c42e868f107f06a4136483d9e820f747a444f1839a05d427848378a1225421cdcf1507363bfc1f08efc8b5b13242d185ac9057045459a4035806a2e2410446dd8dba44d22c6c5a30b4a2a3a254c9b3144a0bc425442df85be1632412c1450095206634682828f4f1c0c3d3914490170b4410591e89013168c45b47ad93ee1e0438487ad1b4a03e22b6c34506922052128c56d04a11e967f38add1e891e7e01b8c4123351dde3548c4c8e17101447342398472017a382c23300bd1b1e01792368d8b1014042467b8b3601fa1d1c3a308e116b606685ac8cdb07b467681b08cab076c16c883e8c4f43dc95584be8bfb2b747d845fb993e22d22fbce2b1e5e3ab47db45f38a2a01fa2efd037026a3c5a1cfc827073e036a299c4670a6617cc31c45d5a2562822216cc6b0d8a0e92093c42d024d17467d690210b86408a2e7cbcb048916d60fe8069004d16c60cd8a028ab3141c6cb42aba0e60aaa2a4c6ad239d14de6078cf88a6b14d47588eb707ce3ad229ac535204a0fa481c453587da0fac81044a995aa27cc2548ace85570aac27f44dd9072358a26bc839021110461e1841103ce243a242ca6714a2162c535443f83c2152221ac25b04cd10461e18990881f0214133440d9cc221b472c439b87ce0f74785434390563c9c2828fae85f3007c2118c9e85af08548f442b1872e11b214ec6b909310a2e2db8aca8507144c6134229918a250a06acb0712360a2c545409f898e13245aa40858336027c14e82b10336027c28985970d061a2411480850c12189c2904085813e08a42cd819b050624ac04f822905060a748838815220e0d2c34485970b361a342898585063a181443c852f23d228a42d89095039a071413181b1010a19ec1c38c4b01a90a7604f859b00fe08a40cd829d0d06165c144859b00fe1a2428982d719fe2a0442582b703b2387413f834306c10b5e341859705121a24183831d10f23642141c619013d08a604f85970a26066c14182290c12189c2a78afa84530a0c04f819b04520ac62cb831d0c0a341c11e4229813e0a0c88386890d06165c2cd8513033623844e08cb705621ff4114805f102a30ec26b42b18d061a242cd89c1196e017c28991070b2e1a341588a8117ed0ac640a8f231f323e54222896a8507027c306809f0b3601fc0cd8283053b165c2898619063a18141c38d07010e08fa141c09f0b3601fc2cb851303360a0c114ca810a26186418e905704510a0e2cd807f0a260c1c15b861922fa08a68e68a41070d083e00f82b104c1057e10c823c829318042ac409f813e052428987851a6a27fc0ec815f04ca01140cd8d4922d204fc013820f080d07668e6826482bf052404f8d1f0a26167c2b987851a6a27fc93e8f6f02be0994053800b0492076411e8af5010e020415e8229122608c2127c98b13460a4446740f583ce03d2114c19b054a101c4588ba283b3027c28981491a3e1e1469a89ff02be08a413280a714160762114c7851a6a27fc48941d980be23845f1895b12d2254c4ac88c71aa625920a4c15f049e0764303809f0a2634d44ff814904c905061d981408293144c3038d3513fe49f47b787550c26066c203828321ce083c1188a73045205240a188b1160108a693e8f6f1a6a0af4230843f183a1b7c6e787a483b3184c3038bdd08ba093c289809f0b3e15dc13280a7001613ac0af82bd089e066c203822921ce083c36f8ccf053a02e40608027054a08c40ec823c853b12fc5e68181114a0eb416e905c849f144c04f86071a6a27fc309840721ce099412785131ede49f4141840700be240c6d1428388be103a127c513013e34d44ff843702be066c22e8bdd089e08a44708d85049e293c02f8be315b5093e25f89d5030a330a114d0eb06b612fc0e08cc2841f03941cd85fc82bf027c03f815f239a20920afc09f00fe0aec28986071a6a27fc22c8f6f04ca093c207409f813e057c2b1855f0baa173c951870b10ad057e107809f02be1654289819b047a082c067883d0bbe1872113c6c70ced083e04f815f0b2a144c0cd883d1292089c06ac4110579027e0cd828302be027c06a8141876a091206ac09f08a6066c3038859073a057c2ca883d1151027e11485630336057c107808113da16543038859047a086410e820b019e035422b82b9028e050c5cf839d03e6137404f40d58452158c0af819b041e020411e860710b2087410c8595107a021c21b89ed057a0a741328141082603520a0c0b9004e0aa40a08c5481ab2f3445284bf095e0352141c54b191508a60cd815f044f017c107c0530416033c0ef85df10b1077e2a58537077507260bb8b1c82bf0aec0af83030392057c0cd85130c3a17b42f585630b2a17642e883ff0bbe20643cf8ca5044e082c25d85b51902481a0e4c15f0ac6066c2898607106e216417f8303056e10dc17585950b0a17641ff8ca5045208fc2da8ad100da) (ReplayFast.packedGroup 6 0x2f1435386af0132026c0e1884116891c361f292771d1504e6087802d02c61194386813890eb46e443a901b07ce40c44608f0d02223da2038c00100e123066e48045035220ac0a584371a7d20ae08b882b179921d643a8f0d08be279a43acf6910ea0ed473348758a120e9c43a458382c6160a45bc1630d8d21d60b18583205110ae279842a9047208c43a48a58a0e4242374c03112f10be600982f88817058420543cd85d603a21d1c633074505f607083cc824305f4659406180c22712051c121014517ce2cc85f286d710141b546b58346058437444c189820912188c0131b390b1618882c489f700644764015802a1ad2174c19b05d10fbe0cd83ee84bb066c12e442b89f610aa420c19b1081088e0ff8222912f3a0456e8e9c910310144404883880a02fc440c26d06d6099243ac62d0d791bd68f482608c13157458d453183c2078c0f288cc899f17cc2cf4195832a28f4751818f1dcd0dae044836b099e15dc0ff86f50d061a241318b850912221c30486e1122208ec20085308deb27e4267436b86d6133e2bb92810c32133c1228a070aee183494044cf84c6358c5c285130aee07fc03f92810d061a2430c8387074e003c26788b514661bd405947ab8b361eac03f83b3010a0224528831d047d1eae04280890b2e29448c787ab0c0a341a3d5c0850f562942438c0dd1061219e43386d10d962d42433cb090d922c32050c867091613cc050843317ea048a436c3f1080d1d360b386c68e4f1c9c3a683fd0d5e495a432c20b019e0a5c0308065128d215e2918f3e9097004404e8bbe907f3eb463c8f2e904b0d6c6c0835c8e3f0f9c74245258a0e1492377c9d713b918c636285dc86930aec68541618e3e0d2415d81611abe321c0678bb11a161a3c5eb43498dde058415d92630ad905863778349068a3994318808901d61bbc06780a7017e1ff40588161007a0a6c39d86f724e22ec42b680cf068e0d144bc860d13aa2eda318c6ef06920ae4067834b068a18c432683b9104a23846858d0917520b040b38954904b1aec5244631877218c238fc6ef00bd18c637782bb0c62117c5034631819e082c1a5834500a6238431846ef8576033c10587548ce74a6c1304559a0ca19ca1c0c193089600ec09d90d307010e2e53584a514a10dee94983ba86a30ecc1d6808901d60e2c04483ad080203ac1a88437075a0224075896b1c263cfc2ac8f4886a32c1421b896b1c263cfc7a0803100aa0d4403a84d10dde1be4371879107260dec23283db1e86113c7a2438b9e7a38f438f8fe0830b06147098f471e7a278478d4185929625ac71e838b1ef9060e0c281830565133608e8db105660b6c2664817883e22a20d2c1a503aa2b7a16fc1d7064e0b7c0ed4811a37e205a3bacbeb08d501be004806f1ba91d2e1f58d388dd703ac41c804d12cd198e33184be8da715cc1244137888e064c09b46718ce249a423c8d9e8d1f147c14d87350dca1ccc82d850b1962335c1c5465b846e017a1ccc46500aa259c1cc80748c3f141443a41f78a0a07dc5d245fb8a0a160e02a86c68b03022404243378e961dd419b4473852220443354409a56222d21afc3f5077503a623984b901d210220a2c19b0dd62eaa074c1af036203a40a282bd0c1a0d7c1228413054a15ee6978d0c81d306ac07480c1010e2092074c1b10c1a11cc25c81ab096e051415e9045116a481c3428617033615ec35b86bb17a203a42c0826b017242dc1cb87c281d3402405f80b90dd611b44a3858304ae03a22bdc473096e12e40a282bd036218340cd826d208a02e42fd4473835e06c43068145036603040cd80b92366109c35e82bd12fe185c302883110be18641338245047a017465c8b1508e5109e30c84098c1a281a0a2c1b10356066c0a2813f0af61ddc2a482b909e202fc05c83cf03460674013840900ce014c21345a99a1a017a2bdc1b1107d0f460cd886483570f4404280bf0356329c58783b519d906ae1e88085017e06ac6a1925b24850f4613685170c3216a21e1c8d5132225bc65d89c885cb09f413341af89e218640d782e50aca06c41e191b30576217c05f83d119fa22d2172c57b035e0b9405c813f199515ee15e82e50a1e06bc2a985f103620f0c8d9826722160ae42bc82b70aa6099c2b2823b1d120edc1d88cf308c23472172c50f033606bc2a981b1078646cc05c80c104ce0b942f884ff086a095c159801b0d7a08c2159c02704360aca172c1af036208d42a983c3236602e406082e50af608c400d83bd057915ee0d781b104ce143c0cd855304ae21b21e1c1af034e433c93b81a903421a2c25b84b90172030405f80a70a1e066c2a9865b0aca06c41e8853b04ce002c123868f09e615ec12b81db0c3e304436982eb1b8e20b4441864110021e0c4bd83c306b120b65bf8b25126e32ec55046d384ae0af482286d3054a0b7466546d38aca173c4d883b108d91a3e0d785530a1e21c2278c26d0363066c042808910c906be0d880bf010a06c40d783d1017e03040d487770c1a04fc28785670a56445c15c8427880e066c45883fd058f25c413341af8c1a0f441d981b1017e0304369850f0172066c37f91610ace445c34785290a56217c91083b9080e13c416381af004e07141fe90ad0cbe109c45a46d3814e15240d4800a8cdb021413641b184da0f440d886ff010a32ac044866c8363))) (q (q (ReplayFast.packedGroup 6 0x2bd458540c783ce1c6c0df8169018e0324097812b0a8d03b6127814f0682223429881e701aa05ac0b48129025e04ac06f8a6f15b205b407a824704aa10e407682870ee21dcc3b281bb037d0a1e0b6831505320af2076c0ed018e03242a38e8083770354264869f10162bfa07ac16d03ce03548738aff09920334376870301ea029c132416b849e053c1a0853103ce035438b87190ec61db40b581bb01bf094c06f854c8377053c1a080d514de2b640b6834b0e3a03140dd82870d2e45ca1a5c0d509921a6c1a58afe82d71ac42dc8aff0992033438e816b02da47ec56c45699b160a442d3454d88722292298ca130ad223721b8ca5101aa14c42a68371057a09142f8850f106209f42074559870a012a2a6c23b14a114c6528823b0a620354528819b042e153461b862923bd15362d980e9048a1f342a4c3cf04d914c65fe8a5087af2b9c508918516990ea659d860b122d0e6604289868697423c87340d581aa0d2c9478a5086972d24545834b051e246a1a5ca51243e0356485840501a90d1e2cd923d068d0d262028563010a48f21a3c00b0b361b542a685dc843b0c0c10e428587ce31e20c1c00b0a1e117422c86c50d1a164c3c28d35050a01fc0428089110621c411d8347017a02dc15e8107020204744538183097d0a16005868d0a1e0a121a3c0890d1a1b143c5850f089e164c69a8ced0cc50d161a48ef7068e0d121a4c2e11df20d241a58e051d7a0d1c77683a70c3e3bba1a5c347076a3bb21a4c5c31d95083e0cd84ff04c2199410743479d7a002c1708ef915ba33d44b584f707ce0f7477984371cee3bd40508ef0864f0c9c77b80891c0a03ac1708ef907523bbc02a90711d790d161d98eec864f0ed470283a71dde03ac7568ebc85c30214440808501d6022470282e11dda473475e84531de60c9c1d38eee864f00bc1cc42e19d7a0ddc28583d71802059c76e42859956240c7b786d2843b066c31682e1125e08743088601152d0a0612982850502085c358908b197e0c9a19ccec31d72170c760432184a60c840e68810852b147c2ac422980523dc20fdc3b914a50756697843904d9073e0e78a4d1369073e55889b6838f14242828fcc81df01dc81240cf88ee2dda005c00b019e082c07781c7076a0ecc11f8cde838f002c067820b03aa1ab435d83b30eaa0e9c3288471115104de29888ad045103be09b88cf01de002c067820b03aa1aec1a58345038e08fc900808908e20ce4477847711e1071e09b80ef00160d2c1a288e100be279c5c24137919e1afa077c00b18fe0a540778d2d0a0a0d2461e856d1a160adc684810d1a1e04dc23d853d14f2064c0e341379a1e002c63f8349187a15b468582b71a1200e40778d2d0fa21cec3898505021a375409b858f038f349c93b8bfa81df0d2461e800b068e071c0e783451a1e30141db8ba902c60cac30c80ef239a49dc2a440ef8692073c0e3800b180a30f42b68d0b056e34240868c7f019e2fec077858f011a20d40fd4295869230f42b68d0b0016071c0e782950c9a343c60283b717520d1c1a28163129d0a5614a83498ada0d22467c3b3001515b64678d2d00160d1c1a2856d11da0edc5d4816712b218344ab8d0e91db233c69682eb0016033c10588ec8adb233c2b68d2c91db0edc11d456d85d6002c067820b076e08ec2b648e9910219b2467c53b05d6498c067853b05d6082c11e856c914b021413446bf8d7e1ab4318400b80162294336400b814e002a2c7c58f187922960448b8482c31f9c452400b82c2002a099c10d02651676016859c91671a1434588b2919b350493c438187ce0e02385c70b11d123061fa90b29137043422485aa90eb274c8c2486d90da064c0c88eaa90db295c808475b83ca1d6a386c0890115163e0c78d0e87af1b1403f42798b4a09e209dc3a71d9d04e603887fd02720e9c1da8e6302c63d8c2848c031f7104e61d38f0680e301c474540b187ae11341c3801100262e3a03cc6f90c7901de43a83dd07ca00a4758870d00e3142403887fd1cf501c61da83a71bfa160c759402990ea0f743868139119a01c4022803f005201e47808e5f0a12081c39d8713016201dc39b87e70dee1ccc3c98163026606242c780070c7902c6004810d1faa0adc4364079919a21d41ee870d00e20114780803f011e1cec37b80eb1cbe01e40b18e5e80ef10dc0b1889a80e321d41ee870d119a04e403885850a12099c082819b0162026c59b8849031206840d38f0107b200e4013820702161ccc39d86e30e2604cc09d83af2032059423b90a31fd21c147c1407190ea0f7446680b1027201dc0388f0108ba2302038c0770e1a142443a83dd119a397c01782070e6e1f9c39d86f70e6604e447685091cbe00bc10387370fce1cec38987330f26058c44d810f203a113c46780eb00e123b63c9887507ba233472f81390e1a142421b8163119e03ac03c48cf818602342c740778e1a142443a83dd119a397c0178207027206a47808e5f005e1cec0c486f702c601dc6ea486d9a8a3fa22c7c56b098612f433784830b1e0f242de886c919b49dc09c48c59056445209cc87507c20f7481087fd10ea0f741f0902107ca3ad40238bc710ea0f8478983dd204210dc22983b5074e40d4735813920551c3643a83e11eda21d41ee870d1ebd2306415814a8e1b1c3443a47af8f5e11ac84487c308da) (ReplayFast.packedGroup 6 0x3b203ec137029a03d409580c7080a032406f886701aa054c0b5833f02fe07840b6807d155e2b145619209157a195c12584c70c421e043bc81bf24a61db48f5407d829a0324063840501be04ac07a815302d605fc0f0886714a2035416b8215194216840cb876d0ede1de40dd8b0b06aa0bac3f8807c83770cfc0dd8b0d15fe2c0c32b84c90c421f6a0ddc2f324c9065e06380d514a2085465086b71a36091c0b580c9080a037c09580f5029a054c0bf816d062a0a6417b82e282ff219c52880d51426280450b89f1142a283c0f482d705e649942638621141a48443bc416b82a605340638a5101aa05ac10a8d1b04a62bac23c8ae482d703d40638a5101aa04bc554415381ea031c52880d502a604bc52880d5041a2aa20a9c197019205340a980f50256031c20280df10ce294406a816b140207a41aa89f10ef20854635876d062e346a0b5c197019205340a980f5018e05ac0bf419781ea037c52880d5041a2b120bfc0f50192294406a820d155d05ae52880d51c2e1de43b69185048e346c10a8abe82a7294406a82eb09ea1d720a6c0f5018e101406480df10ce294406a89451346262c4bb89a7067a0b5c10a816b1332346c4e584c90b46091c12989810cae46143b6876f0ef21f6c70b862105d613d44ce40f58192031c07a89450376037c4d3898b080a04ac4338a5101aa04bc4c0814d0f8e272a0a6c40513460afc3118929029a1de493d414d8eda03548c2824721ce451c4cc85a1232503d606480f5160d04de06387c714a103d652880c702561f1c07a412b818e032452880d5025e29ba07ac2ed03d2031c20280c901be219c06a83550ef21db407a8d1b048e094c1eb40f5841609d45a540df818e032452880d5033604bc53780df14da0dd444082470416085c05388390c1a03d44a28a0104ea285207ac2bf17d2101409589a31316272c4c081bb24f6188c0b6877d0f021de407a87650e4a1db40a68153059a065c8ae899d053204a44cf842902fd04ae15f8be9080a07840a78b0704ea04ac575816d01e904ae93d812a81eb1df43bc87650eda0c6c16840df8192035452880c7025e29bc1ba8881042a029c3068be9155227c45578977158605b40f292650f021c940cb81310c322aea063c1f9018e2d24148891a818f032406380d503f214c42978a6f049e2c243d5826d1a5e10e40619169008e0d1409882871a22170c67440c785f60a040fc80c910ce114429880c714a20354181824f01ea23e448f890904960cc413a8779041647a411f80df058503d606481f914a2031c127813706060bec140853101aa066c07a82fd1612260c5a7812b08f6082c6c583a9108e08fc04388bf0c36007c211892085fb032452880c7049e053c1a0830310ce114417580d505222c2c3118085130e2b640b6865713122bfc87391e9048e082c43a42fb850207e4064886708a214c40638a5101aa08d48f488470f9a0c0c4c38137049e29bc14382fb15b22c2c584890915fe2abc0b686570b590bee06382eb1c2e1de4161829101ea2ccc3908ae8858723e4482891f123a245431188d2850f03240fc853114a2031c12781310752035411a88470336181c304428183f2031c17b8a50841b0bdc27a41f9841a2d2c06481f914de083452880d503362c1c9439207010a158c1a4913505f2413c686823f1b26082c4d08275157d07e652880d5130e17642ca85990b5e066c1299163214e073410c84ff03f217d4194420d94a20354181815f8016066c2b087390db216bc265815f10b106ee0f2898a82d7294406a82fd042a18b43f8914f00fa031a064c0d5036a035452882ff13da03220b4c6050e8504be06e819b050104ae5608275169d03fe20582bc80fb03740cd91d9042a1aac12a8ca100fa24d2076c883018f031c52880d50193224c43b82fb218e46348278a4304ae032412287cd04da45a45e685be819310e433640c781aa031c12b840e818f002c06a8a51018e0dc406480e908a2066c076823d0ed6085c10c8be9081e094c12a827d186e0af4940927f0be236c413684ff034e186c28b83a907f222ac33a87a481db0324074819b0f9a34bc0408c370aba18243038d86819303242b2823c8193066c10c840f04ae23f2063c0d50732093c52880d50336031c0649069042a13d441d88471232156c23c891e819314c4063890502da247448486d1049e29bc09b88f905da0d543c087250192294406a819b156a082c2d3823b108e08f41d888bf01fe1822063c24f01da2c2409580f505da031a095ca5101aa066c834821509ea20ec4238b430ab631b2076ca5101aa03b410a820d117e08ea076c53105222b640b6824f14de03d406380ed0eba1c9406440f5955e0a4456040ed8a6205b419f824f14de1dcc063875d01aa0bb4584834b0c1a219c2288657230a0c6412382c321ce1f642d18afe818f14c412781e701aa031c5848ac101da1e0470b8b510a5e29bc932860d169d03b61278b090a62294406a8725010a261c5378ae902da03245a7827508f6362c10583a9047608f445f83b117890326127860d0c26114418083a8818f14c412781e714a203541488aaf018e01b4078823b0416021457a8987161629bc56c921902da1da40b18aac818f093c0a783410522223429881e701da384c5d980c90ed21c6c0638169031638ea064ca510476082c12782912432)) (q (ReplayFast.packedGroup 6 0x1b146cd83ed0ada363c24584b51b1210f45a9449183ca00342648c53011226ac0b18bbc8493314c26482490ac22862124c2490ac22842124c19b07fe13142b08a21144612246cd83ed0ada162c6c783f707961244513868b0c2e09222b0c18f1ad1132e14584c70996287c04f8401168202b449644cb801a132c26284c716da027c25b840107fe2d045ba808524462dc2265c00d03ca132c6c74373887a36242f7848b0ada366c289929d109e0dcc03d44cb894206ca006c1e500190b8e17191e10e4507d68af86fb0fad04b68cf8da680e70adc624400d801a0ecc1d383b51ce216ec1d983a7051601cc09681f51b66058c28286c700de30020fac4cd0f3a1be402a863c825b0e9c64b85bf099902a6223836c80e70ecc1d383b517b62e742658bc2801b0a2c1d983a7076a179c73885bb031e2ee40c784a11ade058c8cf836906da133402a812d0f3a1e5c37c87a100e602b4054915f001a07d42b045e787660e9c1da828b0b7606446548bd51b5a378c2eec1630bf516ee5cb8c5918de30c428290fa8b730e9c62c41e5851607941d383af0ad212045de44d38a261b146774481898e0aec6a58c910c7e059c926920f090107960f284678ffa35f20f2c7fd08ce143c2d6879d0e7a16e46cd84d30bae360c2ba927d19561a0c344819b02d635ec8fe89f507ee07922d6c4cd0b5916e63fe913f1921119e3fe8d95111e1e7439e846689a71e5c3d0879d0e7a132426280910792134c1048c9088cf36546388c908677223c2668bda851716e45f3828b0ffa301a145cbed12d6111460f843b18320cec606819b05161e8c39e8bed049a16ea19dc5b917ce17743cb87a108ce111421d8c1f183217bc19d8c13078a02546158bf90a261a34362924088cf1774371878708cd17762dc8be70aee13344478bf31722309411b812a88cf0cd45f6428b8b722f9c66085ef10b6119c19d848d18260f1404a8c2b17f2144c346828b0bb2490220ec5e9022610722e7c50306fd16e62dc8c07076a0ecc1d38b911be63094606888f0b7f058c3a08d9e8b7311242dc8c070b7e2e441d78c0d077230942a3c547197916fe2dc8c07098e0db4606816308fe1efc3c6881b0b770eb461245b9876a0e9c5c88c0d06db131c0b1836d0999016e45d8dac80b3016c02c86b48b6f0f9c03e45b38e7a0a6c65a455b813a026c2ad45ad87722ef22d3cb9718ea317c26683dd00051686018803b172d153e26484c708fe1eec3df86e30f1a153a2cdc59516711666264809f083e2d4a2cac4c5098e2d0420f8b468b1f131c5a045778992131c47f456d87ca0fac6c144b38122132426283e30f9e12ca2b4c3a7075a36522b0cc9d195202c4651455d911e13346eb83b9179d156e67880951b05154603e8d168a9f2d741c744b3898a0f8c259454d97a248322a3d093111d14fe2448b048a63100452c452f91c6291a27ad13d021e1b9a273c5070bcd133626484c7226d0f161ee83c4899731c439986e3111d10be28e84c9098e015c103842f072913062e18894891310040424451991a48f4486440f87660eb4205cacd08164024410840f1d3a3a044b58cf508923a845ca8e74881f28ec21080f1081e142c27b92591fd9108679e83eb1e91102e44b840b01e2108479e8f3f1e9201543a5442195ba103e7f58fe10a124962205ce3d15ba384a1fcc4e509e615dc12580d287b30f744018ec687af07ac75443cf80fe09b21d8d03d07750ea6111830684eb09d452e4355804e10a4417427595220d541a68275025e0374441864b0733185c302883084eb2a441aa893b07320dd4105860d136a2b2413a8b6687332a441aa87c7110604bc49d84051b960d340e7894d185a481c368927b0ef61fa450d8b690cfa2bba1b8c6c924710d561b8835513c61f1c5224371927e06d45484355962e06d454a434b8d9e14fc3ad40a1847e210c122400b8016028219fc00b0f5d0ca6005882a8637002c6d842df80160b7a18bc00b185d0c5600584cc85fb002c40c42fb80161cb2171c00b0ee9077600581dc85af002c32a42d18016173a145c00b05150a0e0058282833f002c0cf42cd80161302161c00b128d0abe0058b1e850f002c6dd411d80160472140c00b1ab1093e00587c48497002c4d8424980162b7a107c00b09cd08360058b1283ff002c59a41f9801628ca0f2c00b1221076e005872e83af002c4d641bf801617e20ddc00b0b6d065e00584ca82ff002c398416b80161222091c00b0245057e00583d882a7002c124414d8016076a09bc00b03ad04ae0449112822f47e420f8a2c80cf002c0ce8c370346019a07ac245001603d40ff81171b76154447e411780164a8c2f585ed0a1e25243918c1501ea026c2b1823b1b0e01141e78b29022a045c107893504fa076c0eb916903e21b7a07ac50f207a002c095813701361c8c95180f50b7637aa095c50f025603040a68c151b0e159c09f83cf10f9053600581378a9e3a0a095c257013603d40ff814881eb143c60a8d872546159c02283c7055e421402940ed99d620fa06fc1eb0522168c06687ad0cd503561b580848193002c462407d80fa032458340c7a40e0be4943407d81aa03b420280c700fa481c06f928681db031c06a80c900fa220c461824f08f615a41d480df810a066c0a38267028a095c210910f0c3613fa063ca51060601f452880d502be) (q (ReplayFast.packedGroup 6 0x2a6c3ce86f90b4e335415d86e91aa9064626686e30f0e1e7437c800519b62a6c3748c6503030aec6ab40e198d2338415d86e906e503560068bcf17aa002c5e440ab82360ef48b4407387b601f2001c4c9098e141c1ee83c500061e4c1c787871bb500de1da8517000a00343fe903d086e114c632836d179d00160028073086e10f401b80d5083a02aa039c00500e61ecc3ca80d501c2314c1b68bbd111e0ee46ca40e180e61ecc3ca83b3076a0cea06ac7b30f2a00143fe888f0b5a3652039c00509921314263913d083a105c20a800909b60e543cc87bf098e11f406a80e118a631141d98c6f0c7e01ca070c45f057234c206ac03701570ae43fe8d30806f00344f38c52800b132426284c7087602ac20b8415000a00da055c4c9098e1ecc3da87950f1a0e341c784d116b900de00484d51a6e0e3a019c449088a31a2006c4c501c2003451084c916ae0a2c2008033168d00360c880e1001a0ddc01b80ab089e123459c84c31342132459884c71682227c23d8b4b14a221842b281f918f902ae2638b4109922cc41cb89a123c211ac5a586b708f605f459c84c71682132459883970302227c5e2854d0a1e16a41dd4037851600dc056800d07d6064407080d506ee131c055819b033224b4042839703ea31d46dc848b07964a9c2a389271bda143c2a640ab851600dc00683eb0322035426484011356022405584d3256a31d2055c28b001a0f7c06a8c5f026225ac64e403781c2132450c80370802237a01bc28b001a038450883eb0992286442984c7143e064406a803706ee0d9c07580ab03ea02141cb848b18ea37746dc92a709ea151c02a8ded07722f820ccc4c914322cc405689228323064420080e101aa003414584c914322cc44d5819f07d204c46344191832203840428249033228420c8c0e1051600341f5807d142206940c88d28834b01f406a8c3e833f03540068377099216642308b52833303541458c750322379a070c0d50366038424480d5001a0a2c2628199168e47741f58c751b72067c25c844916c5067e8ee84c5098e2db4250869b0d2a12ec5be8437089e42248f086770a8e2b3c5bd87f91385066607083ff080212840c4800d05161a8434d84c7096e06640fa8b4100fa2d245a68397033e37342e485030e91067e145800d006e1324263850709ce1d243c3879f03ca36820ccc4b7096a03841ff84a103120354145800d006e132426383f50916066428383eb09ce1e1c371879f000e0e3c62c914b1b4d066606a800d06ee1a8434d869518ea36e4953854716ca2da42e387ed0ced038606a800d06ee0a2c26484c516ae038459883eb0332122c25a84b716a60cbc9538c748333132459884c516ae05ec06a824916c21b1420340e1898a13245ab80d5001a0a2c59883df05fa317c25a844916a50356006828b099206941fb80e107be0fac17e8dcd05721a3469d84c30baa35cc0cc8aed01aa0c2467d4199834a0384145800d07be0fac2448dcc81c30ac42f783f708620e8c0d284c91662067c0709133039606642f784310d6e45aa0ccc1cd09922cc41cb83fc81c30e8c0d2819f22aa2b9c1fb8b3902521a6c0de81b90d2a2d340cc819f113e132459883a3034a455c358849101c20ff2248c2b10bde0fdc21884c9072e2cc20cfc89f09922cc41fb84910986038415885ef07ee10c42648b31113e124426181a5033e11a41fe884f0c22481a070c0e501c230da248c68d04d90ac61fb83a3034a04a42c78b3909221264342849f039613241588b30893304a40d283a307ee2ce424884c91662163c26183970e4d12468ba8ae70d3606f40dc869514fa31845a68199833228421fbc3a3034a131c22e845705fa125c24c86af039647e45a043a3898a13245ab81a5080207d45a342fd801a0a2c1ef83e91b8907d6006828b07be0fac0428dcc834b069417e8249099207d45984373888a35720fac3f507ee069417e82490b1e0dcc006837703ea216c249817d113e481c3158153244201041af41f587ea069417e82490b1e0dcc262846b23c211b435781cb093607d45b14373834a0bf412484c508ae163c1b983f508d611b435781cb09362d1a1b9c1a505fa09241b942fd89123492135c5130d1217642cf41a584d62e5422e800d0516131426381a516822db45af83eb07960ffc65583a2834b09ac1fa83f7172a117415c800d0516055c8f086a70d5e0bf40cd81a507d6481a0d2c3f7001a13146ee84910a1e10ec0d283cb16c509ae15c845d172a12cc04f907502ae47842f5929d04d512ce006828b09922cc41d683eb09a61242197c5750d8a4a020ccc32f03311246145800d006e37746a38ded083a10ec87085ce874710ec6ee437389922cc2124c00d05160fac1f48de683cb001c8d84033815a24ca006c00d092210040428d9b051600340f28c530996092424883ff074600cc1cb84c50ada055c3158373096a12e45be858b16f10dce145800d03ca314c265824909220ffc1d18033098a0dcc5b18b65096e318a1b9c28b001a079462984cb049212441d1803303360e5c262837303eb2dec23d89c28067062401984c5168e12d459c843d1b1207d42458d82874700342658491072e066c14581e50492314c6c78bad21760e8c23684470bd612cc6c191fd1b360fb42cd44918516079400684cb0492314c2648491166213242628b57080e) (ReplayFast.packedGroup 6 0x19ec13681a7034203041338d2f0d0a1a2c04581af110622cc43280a904fa0e6403140a9845a214416b82cd0045027e0d5867b035e1ddc5cc808b11064234302860d0c2e186415d897f013e28a46e3409f835619ec15d897f04ce06bc3bb8b990116220c84688d70c2e1834302809e811742340d880e90116099c4d4896d0eee197c95681f90c2e0aec15b897f189e25c404fc3990751022e30681b104ce13c405c857901d206bc441908d013e02a430286170c320adc895808b060e0b6411188431a39022e38282f7080e022c073839881171acc050867301160ff2054c1b1035e215204fc1b1035e21540d781b104ce091c27880b9014e0f340d58883211a101c8f4809f077601b402f8d0d082202a45e28dcb12f611cc1e192a9105902a68fb8a7517764344065917b01e5027e1d783970c8902567668ed107ba3b62045c0e5080d018e13e81d680b30aa489540378a3a3de2019c17b04e100360bd9157093e12d418540058a1e065c27f4003806e022c0018037006600141d68bda800b0014006844902c6038201bc033000a0034224803702c62e345ce4037800a0034224803b098e1ef42e74033875e000e0018033178600140068449192e0ee45c68db28067000c002800d0892058c0708c96801b0014001800d006635f402383b5178e2f0c229812c80670e9c00283af177a467c6c481630ad2003426380590066360c1fa90b70916363c223847f006e1f0202cc7a3006f1cf48f24033801a0254678803304c6366a019c005099213142b583c9000e18f4378873523c900160018005006616e46294033800a003401980b9001a026c04e80452356016c22f82b91b12360c6788d3102e235a2019c033006e0e9c006804500b6362415c82bb1a6201646a5405b88ae49d202cc033001a011408985e9083a1ee43b0829f05820ca42da8ccc806f00cc006819b00cd00ce0018466800b0014019800d08ae011402c8037034649d202cc00d0336046c42d80450006025c45880270b32018c222805a806f003422b85ef086200dc0228059013206740614059801a115c2f784310336011409b8d49104d00de08d804524ea066c0ce81a3016a03640ad813680670014001800d18b200dc08381010246016421b80330616374c247846903fd0166200859923b900de01b808518e900de0018c5923ba00142648037013e166420f844501aa0f7459840378006316426383f5072e317c1ee8b40800b000c0028c59075e00140018c59006e0eb46374037800a2e5c2d08c65087602a401b8167189100de40d87870f62107415b8c44800b00dc002805902ce000c15d83ad1aa100de002805902ce00dc15d8d6080b300dc001805901560ebc6d940ab87720162002c0ab007a003405480e1086e0012070c4c70f7a0cd2054c4c7087602a423f40ab806e022e0458cae8153131426387bb0f7e1ec43c688cb0829022e00183ad192d00de01b808b00060ebc64b408b806e000c1d78a4b1b4d00de01b8059979e10ec5ce83350f0e1ec420e82b9175d00de28184c7006200dc1bf878d0f7e11fc0b3896b0576322201bc00d086e10ec002c4451ba206a40644003800600dc1c483bb0006001400684c9098e00fc04580a91bae31bc22b811b033601641c7804d1a92009a02cc003001a02a40458caf18de00146eb80590dc61e1c19a88bb088a378a054c059111e1b8c3ee851d011600140558c6501520602055c059111e1b8c3ee87990f7e147404580ab01c204140548c48820b00342638c89117618fc654844508f9038615d8c3081570164447879d0e7a0932054c63f21d1022e02c80030892151c65780590892151c001850b066a153c3c381650dc635842bb870519cd01660018037000a00346c48d95111e1e743cb873d0f42016422788bb0016314c6c1809519e2098c64888db1749016601b80031b2a363c02c8bbd015212046294059806e000c6ca888f0f2e1e84006855b000a3624082819b0872022c629805901f9022e01b80051b12000c6ca888f0f321efc00687970f42156c0458ccd1922141401c842e81170034082803f098e02ac02e8c53088e11fc0b2808b0466352a001c003006e0ee40708be11b3613342d9879c81c3038401b8389001a13242628085017e02f405b84890336027c5ab89ab083e488431988a281c3000c002800d1bba0ee45e784cd0f2e1e840708dbf012a098c68040e18a7e0032001c3b9000503560068c5f001631a2001c037000a000c21b80d51b122ef422b836d18a5035621b80050a0e03541f383790f0e1b8c2ca855c81ab10dc00280d50b420dfc3c386e3099a2f3c2278bd481ab117422b8dd0800700dc002800d000636245de8055099a1e7437c80d51b1e22ec31e8c5281ab00dc00684cd0f2e1e842ad80051b121614250855101520f846298d83020617bc2878389001a0114218885b0926054c946819b23664882001c0050006038406a844503230f9c59c40e18006141c2c280050712003401884cd0dc61e1c402837f07ce03840fe81911b7e374454d809d020610646328153008a1f0c4d7419181c214b40fe84cd0dc61e1c287800d0bde13fc54d8191001622ec2d341918bde07f40068dc518d202742be80450862216c0558355092a041c0ed40e180621334371878706fe1e7437c800d03222a6c0cc800b01c1066626686e30f0e))))) (q (q (q (ReplayFast.packedGroup 6 0xdac0448181034a1b7c3fe828308a637ec21b82b724260aac25789d913f63f4419380f31ea106960b585f31ede133c2b981f8830b055426e416b830a0ecc0cd8597010a05ac4c741858c32066c0c28597010a09ac1b580890912358c0ec83bb02d6221c2f7824f0bd611bc13941858b2e0214135836b0112122405b80bd239a046c0b58887049e17ac215827282d70224135868302d5060634681810362060e22e84c2830306040d8808508020dac91a868d097e130c5e9843708b2060c2278089077603ac1228591030a27544b1816505c105ae0b581bf077506060d8807f08b21a342614171830205c2061c0470185068e0428d2e8187030c0428d2a834328ac8fb829114e9067e842915901c6265c420860122c1067613780a083331d7c4dc4187807e09b2002c5db0d8a16bc0cd854b04ce095c002417b930e0caa06cc0d922ad00d62848034823b170c03b40e1897e33745304073a4ce1cec00484e0808701cc7758ebb0a12010c76f83b5030d01ce75d85811c060384021cec902f6010c775811d1cea01cc03e83df1dc615d4655417b80861b14775411d9d76010c77585811c0605ec774850b03363b24122868f1d8a098c04280eb020e04043759259023a338c770417b9d76010c77585d700e625ac21b92850d1a192432182ae8087141c0bd8dc300861e4439e82071d7505ee0bd83b91dd105ee2c2853b033d01ce0bd8e031d7601cc73a8ee71d9201f41f480e19dbe0ecc07085051dd105ee75d8581076a0ebc1dc8eeb1dbe3b840ce8ee880e73b9c0bd8edf033205ec76f8ee709122c1476480731dc5066677583e7033105ee773817b1dc60ed470183b31dd2068477591cd03461e7439e924d1d75068e1d38ee1076a380c26c84531dc906861f0819882f70ecc77483a7013a3b840bd8ba107a63bac1f883b51c0606841c8417b874e3b841d98ee9076a380c02a81a3010a3bac0bd83f10fa6068637181a082f702740d1921b02f642cc35c84e508a640f20d1c3b51c060e9c77083b31dd203ac7568eba83431f7492e8ec8833f0ebc77083b51dbe3bac7748ebb033b130476440438a0e0df4021837e833301f47644043886e010c76f83eb07ba0f9c73a8ee31dce002c3404043978e3aec0218509030f380c070c3a707663b8487d8ee8801b10140cd80e1010a0d24006826d1a5e030435e400d801a0bac1b28412830325cc1798aa682e321fc570400d8d8a00341758b5881c300340cd80e10d8a2212070c171001a1b1491e819b04da34bc060882919a100362b182eb0abe05c40c0805f0766014c29684050336008c07082a706de0af442c850f0c3a0a94697826704da265c2da8027232e4a5c4328c47001a1c420c0c56305d6017c1d98053080a02142a4417185d643ac40a416f8d0a1a2c0a6415f9f6228d47d4415b8a5e239a09bc137087a112472d41379c0e10ec705412da3c217bc8434127a16a1ae208dc3bb0a2e0ec208bc55f01a71b1411740c78d9e0f5a04bc07d1a41019e1cd8d4f12d610340798fd2802f0e9c2028085075a33740638bcd00ce0ffc1d7811b1a5e099c5718017047e442403080a10dba32341298097039611a48b684bf08c2034a04bc4050dba07cc646923d026e114408b8186802f101406383a7012e02141338ae3179a0a5c1ff83ad0236005c0e081cb23420c1c42a8127055a0adc2164127838246840e681cb04ce34bc91e8b5b04a60e940c3890d022f47e4069c9fb09de481a00bc405018e0e9c042826715c634bc1d68cdd052e0ffc00b84ed074a034c36e8c8d04a645b425f89ef14a1034e27989eb04c1005e2028097010a099c1d680170dba49e415b867e802f0eb41d38097018e10140428d2f0186099c5718cdd179a0a5c1ff811b002e138c1d2861b217a10cc30b916c802f33740cd801701a62e6495982b7064a29444ea8def09dd031e1d38405012e02141d688db018202e41d791a30312019c1ff811b0336049c11f923d004644242da8c9f05f2042c063842907a612ec6a7839b0a7a37542248116824f0c1c60d88a90c6e334208bc1630819025e1ff83a7075a0ebc0299109012e0ffc1d383af00a644240ef83ad023610140938085247a3374122879b055a057436e8451025a0f4c08b8a06825b294457c8614824f0ffc1d383af00a60eb4894910903360e846c6824506ad019e1ff83a7075a0ebc202819b0576014c093806722d1049e8848097812e026c8778245069d046e36283ad045d044e066816e820b20f479e40f382c64352074d07504cd039e017903e81c3030402540d9a0ea43ba06ac2d505ba08ea001c003058902ae00190c28153000c929409f800646d2045c0030e55018e00186ec80b301645f88f2680b300f401c8ecc804703a404f86850d1612e425b81ab0cf6022c0d78883033642341368d2f018206a40d080630046016427184eb09da034c47082890a420d8c60d82b70c66049a02cc023013e06ac33d826d034206a406082671a5e066c84680d518360b0c02c82570152194a02cc1ab0cf642340118883011606bc42a88e0804706ac33d8267013e12e404581af11064234055805901aa008c5cc8dc681ab0a046104059815606ac33d8d2f033609b4060809f0342069c0d78063047e057c013826709d6016413040ab835e06ac33d8c8d1106018c59340a998ce1d0a031c09f0356) (ReplayFast.packedGroup 6 0x39605d80bf0c9a1bfc28791610ace0eb40cd82bb056e101c0c5810305f6305425a90ad07fa074c07281790741040e0cd885f235a098418340fb835e3afa076c1bb04cd034603e8a1111ee03b40c98c5a815b169436685cc812706ec72481b907660eb471e8a3b1c7e0f9c1ee8df71c8a390404e81030832054c0058e4301261194056814d0bb61a2c8fb858b16e902b60dd81b9075a38fc1d98a3b1bee392471e83e71c8a0f74720800b1c861194049843b0206027420c81530bd6302415f80ad05ba066471840ad837606e41d98a3b1bee392471e83dd1c82040c1f38e45013a10640a985eb0126302415f83ad1c7e002c721846504263862049c1bb03720ecc71e8a3b1bee39241f38e4507ba39040058e430876040c04e8419075a38fc28781570d4e14a4301846d0396070c0e980271c320efc16f8e308017113c0054053880a0a5c029408b81d607fc49e896102262572041c1bb04d1018e523820f1461000e368829100060bb4049877f010605440f5833d0196022c18680628127032c36882910e0e1d3c3f787cb04f247cc06885890529018e00180930e121fcc031409382ce1f2a031c33d03d6032c0a880ad00c6024c148865d04f21b448f980d10b12094428f87df0e8d02b636882910e061de43f58899010647cc45c80ad066e438a001c0cb0da216940f582910cd627dc65d83d701f61fdc3be87790b121d9432e82790a3e0a542a191e70fba000c1f9418b839a412a04fc18b013d01ce284816300e6356a0afc5e30e3e057a0e8c0c1017221120d5c47b14d1006600780190442218a0d2c9a50536491c78040bb8abe15542a586c5080a066c2b185db0ba60eb41ff83b9076606ac1338307057641d41b091a304da34bc0d28005032e07040e18bcd01760fbc1fc857f08c611b48b684a3251a12bc21b806714a106ae1d68c470abe158c45441a58c9a158c69940ab82da195c055416b80ee01f2038c0711d6d036667281e4819b078c05681da810b158c6a0834680670744011816b03a2021425080330355021653581a5033612840d58263010a1b642af85ff0c6102160e881470942069453581ab04c6291c36588e703362be413283ff14b203343b38085014e25fc1eb815b19ba0362132c4250176199c5ff88a884c7299c24288e704c60992135cc29147d098e31d8a47052207ac4b18af913ee1a64131918717163252132c61314d106960d581a503a2128453b41d183a2276c256861914b9098e20f847914c5037e17980de84c31bfc2b7425da0d619fc1fe424f94e6101a00fc01f0569093602a859c84470f9c63d403587ca00d2010c021044506062eb818081cf00f40734025804a0be2100c2010629092600f8310846f140c544422f84020aca116c01f09f508ae1a68af084470064425420f851a0d4a106ceb700e214d20ffc8c7015a24f20fecd4d15f907e62d2872883eb18148e1907b0c6a1a420efc7fd076a077a0f9c3b507661ff40efc07d048a077a0f2c7511859077e5f1895a83bb1c0c349827683b7162c1b841d981121a1a0eac08903a906fe04481be83af112402141bf810a0752084c5a50196100c07c87090fe603442e686cd1659014e0848052837b011447441bb810a01fe202807e8177152c05d41b980fa387a071c35701c60ab20d1c6a92541067e1f68a1082bb01f47d2412b836637c4508405b8d8a016a092c0170775045600d9085022a04941d985651142158c1d682051e7a384c02181af1e7e367c37c879106fe141c02d8f48824b045445083b30086042c3518043040a058c4b58e3c822b0454340843700263a1a08ac125057901963038830804f143c82f802700ca074c0e181cb022a0574842820d106217c415e4115a0be019408a87c9004e0af208ac2db004e417c15e4109800a4562013d05f00ca04540dc81bb0256074c0e18027008a0424042812b04d2067c62b812b04d201f40cfd00915c6102a013c1fd022a019401381b922b209540cf850d04d228140d1419fa2b207f40cf41bba2b207f42888049033f009c12a819e837306e408a806520be074c0e181fd03460d4405a81dc834707f402281a3004d06e611b905f03a6070c0848085081d00a60148f16836300f41fd41af807600e46b641ab871629920d3c07720710696528816b94d612ac52e41219c1e064c736407f83020214044816b00fe016c3e381a5024214541d983a721ba184c1d887fd070e06cc00980b300f647840e58a611ba50696308927c8243021404483d1010a016c3e3807f02d634d42c9878506d6022413280b7017a04040d28121004e184c1e3836f0a2622442d8822b0396378405941a5810a0dac1328101017a02dc083805b00fe05ac2c98785034a18b4422882905ce44a432482ae834b0c6c30983170579016e0d2816b0dbe01fc04285930f0a0dac0448181034e0eb43e68903055e220c11d8265016e02f4608805b0cd23024236832308260d4202dc101020e0c5415e805b0652484c10741a7810a0dac132810102d602241e8807f048a069452886df1a6a164c3c28181250230e43608573037606ac4ea8a6b1846069a0d5c0bd016e022412e866918760e7c31c41a792c63f740b38e50834b01fc91a808480ff06945058085034a432c353836b00fe07641d383b3011245e443441a5810a05ac2f98f6f00fe49f42678d350b26)) (q (ReplayFast.packedGroup 6 0xdfc3e88f2680430e6418e82e4803307dc1a240118022183430c8a0700fe099c00c855300fe0044441808904da34bc0848101020e02f411a802107320b4411880a300360bba010c0bd020e040400881f5059e086c10080fe8033022400880210c2e2cf4008860510e100462028011243e299c00884010376099c83a826d014e07c490f81b52462220c4ed896314d629a45188a5114b207840ed847b0f5228fc52e8a65102e45d2008c011009a291a008c04d14d6013405b8883080a276c19880110032121403140198032013444189db00220cc40258321056e3e4a025c0190022013444189db016e2ed451f8a2f048e439c0598a508033013444189db0022385c3bc876d016e253420290b90376261c51f9185048e09a405381db14a10046026888313b60cc4437896300b602dc0108089080a0bac619862d017e42e41468019030a19e4149886b147e0a64152816d063220e43b9804b0e4a004412a83011082183c13a40bf809a220c4ed833100b602dc4a68405090a220c0fe8613165d016e0268a47110602dc026840500b642e444180b7009a29ac57c89db1c2e1dec3f4833108022964528880f096211041358a6480b72be44a6840500b612144fb405b8b4614c2026c0b71106008404487c700b60344122918f047614b40268231030a02fc4408101020e0ca4124817f0246118420440bf816e1f1c02d80d102a60136044823b0436104c0268089048a10140758093213a02fc5d38f2281a3022417b80030336220411f80d11072087c0108b9281a3022444080bd020e04040dd826700420adc6278003047e34bc15d82f71106006c09182310ce645d48508c150c4e12bc21b85d101a225ac6a7405b880a1b7c05b88830042022413780dd033624ec097841313f6016c0dd800305762204133823f068a041c13f821709ae048c0cb88310c36130c06c8275201a174202dc93b0336220c04482450476085c02d88390652045202dc089048a016c20740b7880a2e0405b84051106288c5918331139202243e38b7f08f60bcc5b280bf05ee000c8bf84e8817f01fc044824506a2103a025c8450232012a05bc40514cd02ce4b1815914b101ee5888b68804302cc30983b3074e145c3fe80b3070a1164229807b016e01fc04480bf08da0e740ca80211ac502fe059845908a60ecc1d385170ffa0e1403d80b7230e100403f8089115e099c6979075053a125c4098c350396036a05bc089016e07b492180bf039a06b205bc08901d6186425785f71f9101ee0598453070a01ec28b83a700fe02240bc8d63016e062c0cacaa50f85062e0c5861310d1062e0e984050c26475403288a882f302cc30983a70a2e01ec059845308da05e206dd197044a036a0bcc4050c0e22a443882ff23a902ce28b903d110101ee28b83a7011205040bc903d1ac602cc03d8a0682f307cc0a083b30066101453383a700fe11640bc92350c262cfc40a41799fea3e642e18ff6825b18ac096416980ee22720acc1e91011055e71781631db10556280906f106d054e0cd8839110105463718d78823306f408c4113837615ea084c089000608ea081c5630249039602083c70e1903060d482bc816b0b2c46c40ad88423a02039c1b3134204ac50881670329019e23b847b1261009e42e8c76800702ec326800305fe22a4326800305fe1bfc6e082b7004e443c05a81cb038626fa013c0030c9a0bfc06080bb0dfd000e1d680270336000c32682eb0a1e14ec4a688b512f6311c1838563046a372c368806700e6101c8f48ba704561fdc3be869d0b4a1fec3208aa080e7372c4bd894d08020dd45d387f70d3a02b2033d28d05c5009e3268239004e066c00181bb086e03b40398563046a0adc4b880e50576181c30c86090afe0ecc1d686df0496040c230841f095e019a081c44f097e48fc23640e585ee01ce076864d0472009c0cd80030376143c15d8307056e186408180bb00e6370413089710a520392081c64d0a1e02ec88b40e582aa05640cd88390ab20ecc17489fb0a6d01ce15b80ed0a1e19344a084370472009c0cd81bb12e2039415d83071b824584130852b17be2384081838502be113c03940e58a1e19344a080ed12e203940cd86070c12211c46b40e5886e08e401380030376040c00883850212057c8b4844f01c904261c2855908ba22f2081c003037618ba072c3ad00e502d60cd850f0c0e13fc0dd910f016a155c13640c18336143c45a8bd101ca05a430280c081cb143c30e928d0dc233dc23740c18a56149c5b78d1c816b070c9138bde804f0eb432680270c32481a013c19b0c9a143c013928d05c61eda013c50f0c9a02d45638027086e000c508807d250e107c253883e816b009c15d83b308c1009e15b807d0c9a0bac28784a3250e11b4013845908ba10dc0dd83b900e70164649896b1f623b340398e22815b1fdc2c6834b13c9000e47482bb0c9a143c29d80a701ca158c11a82ff00460eb405a84a3018210048f48003028a11b2001c2eb015a2dcc5bf8b4b13962a84592882d000624da056c41111920bd40568b71125a2a640848b40815b188432088010ffe1e0c3f78359164602b454240c181ca158c4418406816b0eb407282350ac6066c15d82b710be25fc0fd80c1080e07b48dd80b4818325fc0cd81bb018205dc163825d04cd03e62088a75177628ac47a82c901f1) (ReplayFast.packedGroup 6 0x11c08b8027014e06ec11f80b904ce091c515816700e22eec0fa82b7042e066a048c083010b49dc4744083820623a201bc51f006d01d651582d302cd01c6065889903ba0f5a015c0a7004e045c06391f507ad00a6049830307fe00a4692809b010601f42b181bb005201c41d3808503fa01dc0f29033205e00ac0788055012201d437986fd015e06242618183089a177a014c09b076a0e9c01480928137020c03e85630376035c81280ed016e40cc1ed81a704ce026c7b8817f203e25aa076c5630376020c03e83ff1a4a05a206bc563010601f403b80b787fe41d4076408387fe158c0dd80831336035c077408381260e9c1da80290376158c1ff80ef1d2e3f342de808320ea02da077cfcd0e2a01da06bc56303763f341ff8093002e00a41da899b01d201da05bcfbf0ad605cc798409397fa158c051805d012606ec1ff83b5149202dc04280d703b21c5206bc16901de01dc81983db034e08a419984c2816f3f347d7807707d6076474b40938ac607cc03e899a8053158c049807d005238b2049c56307fe06ec01480e9016d00a62b183bb008e045c1ff81bb069234bc06180e90212062415d89af250e01dc014824d205d01ce09481d702c600d600383b900690126002815a806b00d40038f951e7a3fa40dd8feb0b86252c7f483af1a7a3f8201ac3b5000f083c70980931c8e14240dc8e3d006a386c0248df7008e1ff45e38043074e114c5d28e3f1c8607dc39983690a3a11942e085c30e8a1b8c66c839321460e342f285e1000e035c6394049812608047234035837238f400c82111bee01cc00980490086063c01a8e4112da120c0958e4509be390c21e81b6825712841f6812a80e737dc0dc8e3d156e39141f68072842314ec0dc8e3d008e09140f98033156e3912100c201037238f455b8e4507da07ca100c201037238f40248043074e07dc71f41b98372083e0dd8e48837306e47228e13050a06e42228e448373083c10881591c820f740dc420f86ee083a108c377041e384c71e80430422088c72242119c7a06e41ee8e410016390c7098cf51c79083e2c28833037108062e18e1e80e71ff403941ff83121e7a0fec07700e2069c1f1903280c7018c6b541fb8376233200fc013003d07d628b8ac683e306ec66e40e9960a03a20f6c507070107a673e8f311e4e116c79441a380c63d2a0c0c62b0211056e0f681e90302056c0dd826d24f20adc0d141ed830202ec0f441eba346030a0f4c15b13da06020f2cffb076a05a20f1c34502c600620f0c549039507368b880da82ab49348ce8154836309f441840fb8c1a186445a80230399039e0d880e701f507360dd81cd04cd076e70690fb1e09073630c89e70006009c04d8185150e03020e3c055038e22da0e4c6471d7105866a7839b174a07dc39b9017204e058481640e183760ffc1dd81c30132054c07080c081f335947174011802203e20cdc19b0391072e0088992834300440d041c38022084200fc19b003d02160cd80848293066c0a441b58022093a061c011018506ce0cd83a082b700440ad41af80221c2a0d6c19b0c1106a60cd833e833f066c4904199802221920cbc011087d06560088ad6831700443304185802210e20c0c011191d05fe008884882f3004443d40678022019a0bbc19b0f8505b60cd8c1a82cf004453a415d802223ea0acc011111103f60cd80fc82a7004490d412f833605da091c01104f504660088900822b004446b410983364882083c19b0d790406008862481ff00445e640eb833613fa06ec01111e5036e00888e681a3004446a40cf80222362060c011080d02d640e89d1019e2daa033c92500ce02d446840bfa42a127205ec019068a0ed40dd870f2005006605e80bf00c214040608e4b003237e471085c31c2a31c439a86e5074e148c72640c19c4200646fc807d07d602f200cc0111c2a06ec72a8e210032394403e80c11c960a6c1ee873b1c9e1e3c44489bd0669030600c92771ca100660dd8e55017e018471085c31c2a0304725807d006609141d382bb00323932060ce21037616dc72a40bf800623a41d98e4b1c2a00440888345008a25ac22282b91ca203040c08992817b06ec72a40a5814a313a013c0bd0ac6017c05e8027017649dc2b1802300a502f60dd8854804f06ec3bb8b990376066c01340b780ee39ba051c1bb24790226196834480ff10dc53f406380c606ec7aa4063a372011c1d38f4d178e1ff41da8e15068a114c4398f4e80c306ec80a806100fe1ff40dd901500c602241a283b51ca601841d390070162403c22c8135087a2ce2044c34500c2029c0dd9015016e4042030c0611fbe3aac15d834501120ed472983a7200e011c5e3845310e6403a044c0891d55018e03b815c80c3057403080a320020fac0318eaa816f21b40d9819e814701841da8e53074e401c02a80a3068a348c7a940b382ce1492051c1bb04da1ff4044407f80fe4002044c063200101fe1f5815c80c700447d2807d00c20f9c8088077013a21241a2803b0a0e002c807810f08860dfc3c8873d17b210e472990c91ea501860dd901480bb018c0dd88e9030e099c6978549057a196c006805f022e0174202819b037648f41d783ff076a1af4910928720ea01843e482c30c29018e475805e80b71bbc49e405780ae1f4a026c47b0669012e1a1830f0a821f8c3f2878f0e7a))) (q (q (ReplayFast.packedGroup 6 0xae4361837a8197032c0698aa28197032c4f48a7b005203740668a8a81a721dc51840cb912628c2064c1ad0489031e0a481bb050e099a015c0d112ea0a4401540c585d62f0410a824280a7094c02940c1812222d205dc87902dd023607d88e88077003400340359a5e028a006c06d006a00344b5806d006a0234021803b001a06ec7a4850706fe1e243728f2307723d1c1d785c310ad02360368035001a25ac0368035011a00340dd83af07723cfc7a3851d015a02ec11b40ad86ee02b408283e702b23d1205dc5c31e450236006806d006a06ec4b58f48801b01b401a843b088a003421b83770376017c040808d1e923fdc7f98add11762e54804408d811a0104052c0a5027e06ca046c06d006a141c1bb808d15ba13dc8048701172a3a82046c04100da00d41bb8f43015a3a0407e9275011a07fa051c0a3218d029607f814a803b029400e40b98026077a05bc013134102c605384f707d607a2057c1d104d9028e35381068137162c0084005800a062a04cc0050341025e0028ba6812700145334091800a06d2045c005079d021600284848107001420d4071800a3142035c0050245017600291f680b700149174055800a0452029c00513f9012e00291da8093001436f403f800a261201cc005139d00c600289c8805700144be4029800a2a7a009c01303760042009c0291aee1ff493b802b00263ae47398e0107ca49347688733074e02c43718ecf09b23b4a009c029156e004c6bb92770056140401c803f00620f94024804b0162160c714404b87ca160c71340499e5a137c795403f805249dc01f83a71d2100fe0148ab700260f941d38fb509be3eca01cc0291aee49dc0158501021e10f41d380391e523a4453c8fa0807310f40878031026a384453c8018806337d42ee8e7c80570ecc01481391d2e01dc0588fc50ffa35dc76b81351c5900a61d987fd0b0a0e9c1da80291c5a3b5c79881c71f7100a60158047076a0e9c5e38453086e1ff428080291e5238947678fb502c604f2014c02b008e0ed45e384530ffa00a47088eb910e63cb2014c5850056011c1da87fd178e10dc229803101f2029c0148ead0bf6187c60b83e103ce1e9c8e240318a3a02740a9812703120fc460b8e011c5200e40878465071a310c3ce402b8b0a00ac73e820d074e3a443fe8e73076a17746fa402b87da3cbc7e483a71f6e00a63fe83b51c562fbc2fd4027800a26844e6858b1391009600280c0802300440138fb080233ccc0088e2f007a00947ce83b91f9a18fc82483af1f75009615d802480230044013c7fd0049004600885fd1e65004601287fd0021009676c80270052005c79983b31f9a38bc2fd80248053005c0ab4025874e3eea00bced900523f3400b83ab1f7614740158f9d004a3cca015ced900523f3400b83ab1f761c147998f7b00720adc01587d1209211d4681402b9db23ccc01c87051ef600a47e6801707563eec7c887d1209233140a88732802f005c7d84029876e009e79981111f61009601c863f24d5005e76c81111e6500467d88f330a16004476c8a9b0f221cf4799850b0062081a008cf33002e00447dd802502be34bc0bf402595c6099a00bcfb11e66142c74c881f117a005c19a87910e7a082200bc43b172a3f1a008cfb10a16015415d874d1f39001600288e8801b075c01a4005800a00a402f4005800a02ec092811700520014061800d008e07ac183899702b602e4008816d03660bac00b857100d60314515802b02cd00460618005001a06cc1ff81eb0052011c17580a7041601a408b8307132e311c0ad8010801b468c06981750576009c014830703ea1cfa002c11700520014012803f001a014a01fc005007e3e5402484371b5100fe01f8025824a00160248029008e012c0ad85af000a302c05188a9004a0424071887c8097012c00681f3005200cc93b8f98809701241d981f1038602640a981f306ee00a42de81af017e1ff45f183ff011501264f3804b004e130c02580c90092009c01481bb00ba01c44f6881500b6257c1b784ad13aa3e8a038c02913da295202ecf951f3a010c7cc844b0321012e006804907fe06ec013804b0cb2481a025c72321650126014815b000a005c08d403f809200a6014807100ba2ff2014c8e90b7a012c01384c301b203fc00b80710052158c0dd8bfd028200fc0ec88db012e052c0b0407180e206ec47482bb0096009c01485630b7a0ffc00b808301b2030c070826711b6025c83a8160810723a400b82bb0096045c2b180a30106217c23888b4810723a40388563010a0492038c8e90096009c2b181f107fe03a404187d500e2047c08940718096158c08b80a300e1020e0df804b0576045c2b180a310be01c66da88b48097012c03882bb17f901c602582bb11d2012c02281bb00ba072a025c071010610dc47480290ac616f400b83b500b2012c08b80291b5607240b28c5c8097012c1198036810723a4038803f010602040df812f002e158c05182330a7206cc012809120fa211c0e98c670c3603aa048c563022e07ec03a40838376158c03883b511b601f44748017004e07c401485bd00ba06140ec8099017e12fc257816080e3020c04288e90106011c0dd81cb0ac60e0c00b8071022e07ec051897f10be11c4032807480e3020c0a088e90106030c04888e90106005c47485630146217c23891a305d6) (ReplayFast.packedGroup 6 0x41a40144069930e00a2032c26f00d5016e137805a809709bc02540638002353a030c831005101760008f3080b3000479e405780023d1a029c257005101460008f5e809f0004793404d80023d22024c0011d7101160008f2e80870004790403f80023c9201ec0011c2100ee0008f22806f000473e402f80023ca2015c0011d8100860008f2a80330004796401788260032009c3030061003e17f8030800f00040d18063068a3cd40f1912e800300c40dd8001000e09b400b823b001701140f040078002001c15e40018576005c00581bb0002004c14d873b0f1e00f428585871c1d000615d800b0376003c009829b0e761e3c39987450a16000417b8303002e000c11f83bb137625ac21b845511d203ec39188c100322a6c21b826f03760c0c17f83451e1e22d41ec898708d209f416186d680332a6c1cd40138016000417b82ff0376001c00b8e611fae00bc101873b0e2623a415d8f032006000c07d823f1376058c099818902f5003e0dd804300170aec000801701ce356c39d878f001e004c00c8021109a0f740888001002e3834704800b026e25aa00cc013001e005c00080e71ab61cd437287330eae142417b81bb000e381c719810d0006397c00c802b1cba388c11f85c30332099c01b8e590ad620dc2a0851909b608c4150826f065a1d4a01bce5f15c6148c72b402b8002005c0098e070032001c71985090075004e007801700020c0c0098003005603ec56e8077013a25ac21b872306be0f52015c017002600040738d5b0e761e3c2848a9b002625ac21b8303001e005c00080e71ab61cec3c78c8501f6305439183e70376000c11f87350dca142417b834500560664118826f0776230404a811d0a8a05543a98987009a00da015c017073623040ed40218e761e3c1f3884c8027000c00980170002039c6ad873b0dee1c4c28482f706060bfc0dd800702c600847ea810d0266499c0c48447087a408480e80611b3e40640508533017605ea010c01302c6034400780a7002e00040738d5b0e6a1b9439d86f70a120bdc18182ff037618f4027805100de065c11f80211376170c01589cb0b8a331c4c38155007e0d04311851b015500867cf8d13013d004e00780170002039c6ad87350dca1ccc3ab850905fe06ec0038edb068a000c78090fb1df608fc76680a100d2170c663826f0042099c029815509b61d4c0d9832d02160a82007c08b00030aec1d981bb000e005c00080131cde38e4707850511d249dc05e8e6d0242003a009c5090002005c0dd800711d249dc00c8059009238dc70680c313ce062403f4001876606ec00388e9002600047ec8f1701e6111c93b9038800306ec00988e9005e080c39a86e50e761bdc38987330dc61414338805702c618f45598000802723a41d981bb000e004c93b805d02d6016602c826680bb001c76b8f8f1f92111c079401391d2011c01783b3002e0c0c17f81bb24ee145c00985c31a5e055433781f50186279c4bf8065014205dc03a40598a2e054c8938c4f12fe019202bc3a71e11004e01782030e661b8c39a86e50e761bdc2848671002626840b1813a8093023c39b87e7000e005c33a90771c1238d401dc193001f111c53f40078062001c1d9800e806f0cb401f40338b86024a003c031056e00cc0038017047608642f8850f037637a407540338062003e00b82b70489001e15b8031002e091415c85f1001e1b6c88392a3004e10dc4b58006801f005c122823b0a5a17c428780eb037600cc118822d001e006c21a822e8067005c06a82a3048a08ec29685f10a1e03ac0dd8d2f04ce1acc8cb8287029a012430c80c0800f193c00381651c0d005e00b82bb002e06ec01883b9047a15240ea4017876a005a00ec02324ee0adc0fa885f0335005e1d78031010e020401983b9034a1ccc37182ff046606ec01283f123d200ec47481bf031204bc0d982670216007402a88db002e016404a80770a7a375401b847b24d500ee119807d15ba266c7d380571eed00ce0dd8071006601b401d805d0122104a02ec05d006622d202ec3af006600c40dd861900ba2f14089405da50e026402e809b063d01c687581d480670ee40188087037601b401d86130c1a0c146db8025075e01cc5c3807b00e22ae40198011052203440ca815c80f706ec697882280e704b40be8180806701ec2c58070806301cc01889db152600c403989db245a258c2138031011201cc4ed81ab14ba29a447281ef01b6024c3648101028e0214019918d226200a405384f8806729440198085146e053c51f8bb5044e188c04986c9101a201c3b280a9242e16942d1820b005247a452c4089884e29aa039c42714d6294404986c90b1600c406d84fd005203348c68a3e808701f400840318376109c0498085039a0042013c963005221dc01880d103760a3c0138010805328c40148a8501960c1455081bb04ce096c4b782ff04be487453881c105e200344f580c8805325bc0218aa100522a8c23d8619152100a6545804301ba00a455084870efe1fbc3bd87e9069a01545f280df0b1627a454684790b962a6434c839708f62a440a381450fea2a7425282268087184c4b78a3106062a440dd8043026201cc4f482ed14e218b444580ae80872a4402184771531010e518860d15460c0c02182ed14e2087483c8a7b05720222021c5650606184400680430482)) (q (ReplayFast.packedGroup 5 0xc003c007001a003c875400d802a004c0068007060a184c0724015801a004c02080070062431c08986a70286005445a400d801e001c0dd800d00260af42f88a0b04ce0d740c3805f0d4e00d412c8c988027003c1228030801b001c00781bb001a006c133801300be020404382bd1a5e028c12c80728027003c122800f0036003403f8d1501720eea006c00d001f003c003c0070376006400e81bd0026006c3099129014a09b200ec01d003606ec13380071a5e0af430880310c022bd4089808104b201ec1528072803b004c0034019800e06ec136861313cd005e02d807a800f001c175801d003e005c02d804b05e2019415c907900e1005e003805d003e18fc00e82eb0036082c018824500da06ec0de8549004649d456980190086005c15f90791372019c4c687590dca07e42a2401785d6005a011c00705d6007c01880250489007e003801d05d600c4122806d003e016c02581650c7e00aa00fc2eb0036082c02e80490c7e05944ca803903f2033a00ec00705d606ec00e81bd0036008c018806b0052152408c808305220ebc016814b003e2632016c031004b050c0894023800e0bac00d801d0376004402e80690a9200c431f806b005204640b8831300da0ed41d7804f005e02c4930803701ee1f743f081790e061d143f380210eda06344019184803b001c0dd803100d600a40418075076a05944e5863f003a073c2248050803b001c175800d803600c40dd861b0c0e01ec13340078376001c006401b847a00c2003c2bb0376007400d82b711d2099c4f388db1a5e01f407d80070e46008c382897100c6175437a80248047046c5418024800f06ec00e81d500ee001c03486d6803706ec15b88e9003a186c30382670062006c697802d010e044c02a809900a6108c0cf401b837634bc13386070c3600741c28ab708a6030c4bf885f0336006c686823f004601840d48070805b0eec011c23f033a01ea00ec03b011a0aec0dd802311b6013c024801d03120adc44d8042803b0124011804f003a06ec00882b7008600fc08681ed008a00fc36b92ab0979008e0168023018623a2016c01d03760044474872303ea145c93b8d2f007e011c0cf80450cea02d200ec03b057606ec008805d0a0210dc024802d00be020404382b711d2010c1338d2f021a007402785ab03122cda00ec01d018500b60dd801100ba140401e802d086e058c05b804f06fe28e43c8800900f10036006803b009a015c1228032804f09bc0134029818a00a2000c001015901fe137815a80f706c4014400584de001203bc26f012d01d6000833880e709bc339405584de0152038c26f00e901be000820480d7) (q (ReplayFast.packedGroup 2 0x6f422e8825020e018c0028c57095220fa000c007077206ec00188e9006208ec0058003000e143c018823b0aa600040dd826707660af400685f1002200f402780492216141c1e0802100120f740594001800e000c0dd82670766013402c803b0a1e00c411d8001001b0af403785f1002d0006000807c8007) (ReplayFast.packedGroup 1 0x383b9000e00c42a98001000643ac883850f018e0ecc0dd90c711d20d6c1338d2f0d4e1a9407a81c1038a10dc30380612216009c05f806f10b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31120 : (runProg 6 (evenMask 217) (s31120,get4 s31120 0) p31120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h44 h48 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h112 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R Z7694 u94 94),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5139 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6054,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z6734 u88 88),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u100 Z177 100),Z4466,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1176 u88 88),Z5457,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R Z6180 u82 82) u88 88),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R Z3203 u58 58),(R Z6905 u82 82),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u104 Z383 104),Z4836,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1433 90),(R Z5718 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2542 49),Z6327,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,Z7134,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4993 u76 76) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1737,(R (R Z5870 u48 48) u112 112),Z1737,Z1737⟩,⟨(R u113 Z2745 113),Z6538,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,(R Z7349 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3974 u76 76),Z7763,(R u65 Z29 65)⟩,⟨Z960,(R (R Z5183 u48 48) u112 112),Z960,Z960⟩,⟨Z2112,Z6088,Z2112,Z2112⟩,⟨(R u63 Z3024 63),(R (R Z6795 u88 88) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4608 u48 48) u102 102) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1260 u26 26),(R (R Z5504 u48 48) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2348,(R Z6210 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3244 63),Z6976,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4875 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1494 u94 94),(R (R Z5743 u48 48) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2606 49),(R Z6372 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3454,(R (R Z7202 u82 82) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z706,(R (R (R (R Z5025 u48 48) u76 76) u102 102) u112 112),Z706,Z706⟩,⟨(R u100 Z1801 100),Z5966,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2806,Z6571,Z2806,Z2806⟩,⟨Z3665,(R (R Z7513 u88 88) u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4114 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1020 u82 82),(R Z5257 u20 20),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2143,(R Z6116 u88 88),Z2143,Z2143⟩,⟨(R Z3093 u58 58),Z6821,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4720 u48 48) u112 112),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1343,(R Z5622 u102 102),Z1343,Z1343⟩,⟨(R Z2399 u102 102),Z6242,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3262 127),(R Z7050 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z492,(R Z4909 u76 76),Z492,Z492⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5803 u48 48) u102 102) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6436,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3500,(R Z7230 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z742 79),(R Z5046 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1875,Z5994,Z1875,Z1875⟩,⟨Z2870,Z6608,Z2870,Z2870⟩,⟨Z3732,(R Z7544 u88 88),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4202 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,(R Z5296 u20 20),Z1075,Z1075⟩,⟨(R Z2184 u108 108),Z6140,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3154 127),Z6846,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4769 u20 20),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1388,Z5661,Z1388,Z1388⟩,⟨(R u49 Z2524 49),Z6279,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z7109,Z3317,Z3317⟩⟩,⟨⟨Z579,(R (R Z4932 u20 20) u76 76),Z579,Z579⟩,⟨(R (R Z1656 u88 88) u94 94),Z5842,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2691,Z6483,Z2691,Z2691⟩,⟨Z3561,(R Z7255 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z759 15),Z5090,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1932,Z6023,Z1932,Z1932⟩,⟨(R u49 Z2926 49),Z6690,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3795,Z7643,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R Z7708 u94 94),(R u1 Z9 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5146,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2083,Z6064,Z2083,Z2083⟩,⟨(R u122 Z3002 122),Z6740,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4500 u48 48) u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1181,Z5463,Z1181,Z1181⟩,⟨Z2319,(R Z6187 u82 82),Z2319,Z2319⟩,⟨(R u122 Z3214 122),(R Z6913 u82 82),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4850 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1452,(R Z5722 u102 102),Z1452,Z1452⟩,⟨(R u49 Z2548 49),(R Z6350 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,Z7143,Z3397,Z3397⟩⟩,⟨⟨Z671,(R Z5001 u76 76),Z671,Z671⟩,⟨Z1765,Z5891,Z1765,Z1765⟩,⟨Z2765,Z6547,Z2765,Z2765⟩,⟨Z3633,(R (R Z7490 u88 88) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4034 u48 48) u112 112),Z7773,Z35⟩,⟨Z964,Z5191,Z964,Z964⟩,⟨Z2122,Z6094,Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R Z6800 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z249,(R (R Z4658 u48 48) u112 112),Z249,Z249⟩,⟨(R u90 Z1267 90),(R Z5589 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,(R Z6219 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z6984 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z459,Z4886,Z459,Z459⟩,⟨Z1499,Z5750,Z1499,Z1499⟩,⟨(R u113 Z2622 113),(R Z6387 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,(R (R Z7206 u82 82) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z715,(R Z5030 u76 76),Z715,Z715⟩,⟨(R u100 Z1847 100),(R Z5974 u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2834 127),Z6580,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3682,(R Z7523 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4138,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1037,(R Z5265 u20 20),Z1037,Z1037⟩,⟨(R u44 Z2151 44),Z6123,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u122 Z3108 122),Z6827,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4736 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1357,(R (R Z5634 u48 48) u112 112),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6250 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7083 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4915 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5811 u48 48) u102 102) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2678,Z6454,Z2678,Z2678⟩,⟨Z3521,(R Z7236 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,Z5999,Z1897,Z1897⟩,⟨Z2881,Z6618,Z2881,Z2881⟩,⟨Z3738,(R Z7561 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4218 u20 20) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R (R Z5308 u20 20) u48 48) u112 112),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2230,Z6155,Z2230,Z2230⟩,⟨(R u127 Z3165 127),Z6870,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z349,(R Z4781 u20 20),Z349,Z349⟩,⟨Z1393,(R Z5677 u102 102),Z1393,Z1393⟩,⟨(R u113 Z2529 113),Z6286,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,Z7115,Z3324,Z3324⟩⟩,⟨⟨Z586,(R (R Z4936 u20 20) u76 76),Z586,Z586⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5849 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R Z6495 u94 94),Z2700,Z2700⟩,⟨Z3578,(R Z7269 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5098 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1942,Z6032,Z1942,Z1942⟩,⟨(R u49 Z2932 49),Z6696,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3823,Z7649,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R Z7727 u94 94),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5161 u48 48) u102 102) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2095,Z6070,Z2095,Z2095⟩,⟨(R u122 (R u90 Z3006 90) 122),(R (R Z6750 u82 82) u88 88),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4538 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1202,(R (R Z5490 u48 48) u112 112),Z1202,Z1202⟩,⟨Z2329,(R Z6195 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3232 63),(R Z6950 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4856,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1464,Z5732,Z1464,Z1464⟩,⟨(R u113 Z2570 113),(R (R Z6359 u88 88) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,Z7161,Z3417,Z3417⟩⟩,⟨⟨Z689,(R (R (R Z5008 u48 48) u76 76) u112 112),Z689,Z689⟩,⟨(R Z1788 u36 36),Z5955,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2776 u22 22),Z6556,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3641,(R Z7499 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4046,Z7812,(R u1 Z39 1)⟩,⟨Z969,(R (R (R Z5218 u20 20) u48 48) u112 112),Z969,Z969⟩,⟨Z2133,(R Z6103 u82 82),Z2133,Z2133⟩,⟨(R u127 Z3057 127),Z6806,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4680 u48 48) u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1280,Z5601,Z1280,Z1280⟩,⟨Z2368,(R Z6224 u82 82),Z2368,Z2368⟩,⟨(R u127 Z3254 127),Z6998,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z472,Z4892,Z472,Z472⟩,⟨Z1516,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z6411,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,(R (R Z7212 u82 82) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R Z721 u94 94),(R Z5036 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1854 100),Z5982,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2846 127),Z6590,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3697,(R Z7529 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4170,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1048 u22 22),(R (R (R (R Z5281 u20 20) u48 48) u102 102) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2169,Z6130,Z2169,Z2169⟩,⟨(R Z3122 u108 108),(R Z6835 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4744 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1366,(R (R Z5647 u48 48) u112 112),Z1366,Z1366⟩,⟨(R u49 Z2509 49),Z6260,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),(R Z7087 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4920 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1621,(R Z5815 u102 102),Z1621,Z1621⟩,⟨Z2682,Z6459,Z2682,Z2682⟩,⟨Z3543,(R (R Z7244 u82 82) u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z750 79),(R Z5056 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1918 u102 102),Z6008,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 Z2888 104),Z6659,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3756,(R Z7584 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4250 u20 20),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1130,(R (R Z5439 u48 48) u112 112),Z1130,Z1130⟩,⟨(R Z2240 u108 108),Z6160,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3186,(R Z6884 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z365,Z4807,Z365,Z365⟩,⟨Z1404,Z5692,Z1404,Z1404⟩,⟨(R u113 Z2533 113),Z6311,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R Z7120 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z634 15),(R Z4963 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5857 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6500 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3593,(R Z7290 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z792 79),(R Z5118 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1977,Z6038,Z1977,Z1977⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6713,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨Z3830,Z7665,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,Z7738,(R u65 Z24 65)⟩,⟨Z950,(R (R Z5168 u48 48) u112 112),Z950,Z950⟩,⟨Z2107,Z6079,Z2107,Z2107⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6767,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u65 Z225 65),Z4550,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,(R (R Z5495 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2343,(R Z6200 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z6957 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4870 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,Z5737,Z1470,Z1470⟩,⟨Z2594,(R Z6364 u88 88),Z2594,Z2594⟩,⟨Z3434,(R (R Z7174 u82 82) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z694,(R (R Z5021 u76 76) u102 102),Z694,Z694⟩,⟨(R u100 Z1797 100),Z5960,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u86 Z2792 86),Z6562,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3647,(R Z7508 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4072 u76 76),Z7849,(R u1 Z43 1)⟩,⟨Z1016,(R Z5245 u20 20),Z1016,Z1016⟩,⟨(R u44 Z2137 44),Z6110,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3068,Z6816,Z3068,Z3068⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4712 u48 48) u112 112),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5607,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2393,Z6234,Z2393,Z2393⟩,⟨(R u127 Z3258 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4900 u48 48) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z5798 u48 48) u102 102) u112 112),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2645,Z6418,Z2645,Z2645⟩,⟨Z3493,(R Z7219 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z730 15),(R Z5041 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5987 u94 94),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u127 Z2852 127),Z6595,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3706,(R Z7536 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4182,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1057 86),(R (R (R Z5288 u20 20) u48 48) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u122 Z2179 122),Z6135,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3140 63),Z6840,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4749 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,(R Z5654 u102 102),Z1376,Z1376⟩,⟨(R u49 Z2514 49),Z6270,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R Z7093 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4926 u20 20) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1631,(R (R Z5833 u48 48) u112 112),Z1631,Z1631⟩,⟨(R u100 Z2687 100),Z6472,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3555,(R Z7249 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5064 u20 20) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,Z6018,Z1923,Z1923⟩,⟨(R u104 Z2899 104),Z6664,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3773,Z7630,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4454 u48 48) u112 112),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1154,Z5447,Z1154,Z1154⟩,⟨(R u44 Z2252 44),(R Z6170 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3199 u58 58),Z6897,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4829 u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1424 90),(R (R Z5704 u48 48) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2537 113),Z6318,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z7126 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z647 79),(R Z4984 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1733 u36 36),(R (R Z5863 u48 48) u112 112),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6524 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R Z7311 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5131,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2007 104),Z6043,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),(R Z6720 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3859,(R Z7688 u94 94),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R Z7695 u94 94),(R u1 Z4 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5141,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2066 104),Z6056,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u122 Z2997 122),Z6736,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z179,Z4470,Z179,Z179⟩,⟨(R Z1177 u88 88),Z5458,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,(R Z6182 u82 82),Z2295,Z2295⟩,⟨(R u122 Z3208 122),(R Z6907 u82 82),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z390,Z4838,Z390,Z390⟩,⟨(R u90 Z1435 90),(R Z5719 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2544 49),Z6328,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,Z7135,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z659 79),(R Z4997 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1752 100),(R (R Z5871 u48 48) u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2750,Z6539,Z2750,Z2750⟩,⟨Z3619,Z7359,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3982 u20 20),Z7764,(R u65 Z30 65)⟩,⟨Z961,(R (R Z5187 u48 48) u112 112),Z961,Z961⟩,⟨Z2113,Z6090,Z2113,Z2113⟩,⟨(R u63 Z3025 63),(R Z6796 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4634 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1262 90),(R (R Z5505 u48 48) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2354,(R Z6211 u82 82),Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z6978,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4879 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1495 u94 94),(R (R Z5747 u48 48) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2608 49),(R Z6378 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3455,(R (R Z7203 u82 82) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z708,(R (R Z5026 u76 76) u102 102),Z708,Z708⟩,⟨Z1808,Z5968,Z1808,Z1808⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3670,(R (R Z7518 u88 88) u94 94),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4116 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1021 u88 88),(R (R Z5259 u20 20) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2145,Z6118,Z2145,Z2145⟩,⟨(R u122 Z3099 122),Z6823,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R Z295 u102 102),Z4730,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1345,(R Z5623 u102 102),Z1345,Z1345⟩,⟨(R (R Z2400 u102 102) u112 112),Z6244,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3263 127),(R Z7051 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4910 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5804 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6438,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3505,(R Z7232 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1885,Z5995,Z1885,Z1885⟩,⟨Z2872,Z6614,Z2872,Z2872⟩,⟨Z3733,(R Z7553 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4206 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1112 86),(R (R (R Z5299 u20 20) u48 48) u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2189,Z6146,Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z6853,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4773 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,Z5662,Z1389,Z1389⟩,⟨(R u113 Z2525 113),Z6280,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,Z7110,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R (R Z4933 u20 20) u48 48) u76 76) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1657 u88 88),(R (R Z5843 u48 48) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2692 100),Z6484,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3572,(R Z7262 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z760 15),Z5091,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1933,Z6024,Z1933,Z1933⟩,⟨(R u49 Z2927 49),Z6691,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3799,Z7644,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R Z7710 u94 94),(R u1 Z12 1)⟩,⟨Z917,Z5147,Z917,Z917⟩,⟨Z2084,Z6066,Z2084,Z2084⟩,⟨(R u122 Z3003 122),Z6742,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R Z188 u76 76),Z4510,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1190,(R (R (R Z5477 u48 48) u102 102) u112 112),Z1190,Z1190⟩,⟨Z2326,(R Z6188 u82 82),Z2326,Z2326⟩,⟨(R u122 Z3215 122),(R Z6914 u82 82),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z406,Z4852,Z406,Z406⟩,⟨Z1454,(R Z5723 u102 102),Z1454,Z1454⟩,⟨(R u49 Z2551 49),(R Z6354 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,Z7148,Z3399,Z3399⟩⟩,⟨⟨Z677,(R (R Z5003 u76 76) u102 102),Z677,Z677⟩,⟨Z1783,Z5915,Z1783,Z1783⟩,⟨Z2767,Z6548,Z2767,Z2767⟩,⟨Z3635,(R Z7491 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4036 u48 48) u112 112),Z7791,(R u1 Z36 1)⟩,⟨Z965,Z5192,Z965,Z965⟩,⟨Z2125,Z6095,Z2125,Z2125⟩,⟨(R u127 Z3050 127),(R Z6802 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z251,(R (R Z4660 u48 48) u112 112),Z251,Z251⟩,⟨(R u90 Z1268 90),Z5591,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2365,(R Z6220 u82 82),Z2365,Z2365⟩,⟨(R u127 Z3251 127),(R Z6989 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z460,Z4887,Z460,Z460⟩,⟨Z1503,Z5751,Z1503,Z1503⟩,⟨(R u113 Z2623 113),(R Z6388 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3463,(R (R Z7207 u82 82) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5032 u48 48) u76 76) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1848 100),(R Z5976 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2837 127),Z6586,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3684,(R Z7525 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4142,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1044 u22 22),(R Z5266 u20 20),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2154,Z6124,Z2154,Z2154⟩,⟨(R u122 Z3110 122),(R Z6829 u94 94),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4738 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1362,Z5636,Z1362,Z1362⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6254,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7084 u88 88) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4916 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5812 u48 48) u102 102) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2679 100),Z6455,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3522,(R (R Z7238 u82 82) u94 94),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z6000,Z1911,Z1911⟩,⟨(R Z2883 u40 40),Z6620,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3739,(R Z7562 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z139,(R Z4228 u20 20),Z139,Z139⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R (R Z5309 u20 20) u48 48) u112 112),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2236 u108 108),Z6156,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),Z6878,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z353,Z4800,Z353,Z353⟩,⟨Z1394,(R Z5678 u102 102),Z1394,Z1394⟩,⟨(R u113 Z2530 113),Z6288,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,Z7116,Z3325,Z3325⟩⟩,⟨⟨Z618,(R Z4953 u76 76),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5852,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6496 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3579,(R Z7270 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z766 15),Z5099,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1943,(R Z6034 u82 82),Z1943,Z1943⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6702,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z3826,Z7650,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R Z7728 u94 94),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R Z5162 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2096,Z6071,Z2096,Z2096⟩,⟨(R u122 (R u90 Z3007 90) 122),(R Z6752 u82 82),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4540 u48 48) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5491,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2338,(R Z6196 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3234 63),(R Z6951 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4857,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,(R (R Z5734 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6361 u88 88),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3418,Z7167,Z3418,Z3418⟩⟩,⟨⟨Z690,(R Z5009 u76 76),Z690,Z690⟩,⟨(R Z1789 u36 36),Z5956,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2778 u22 22),Z6558,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3642,(R (R Z7501 u88 88) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4050 u76 76),Z7815,(R u1 Z40 1)⟩,⟨Z1004,(R Z5219 u20 20),Z1004,Z1004⟩,⟨Z2134,(R Z6104 u82 82),Z2134,Z2134⟩,⟨(R u127 Z3061 127),Z6808,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4696 u48 48) u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1287,Z5602,Z1287,Z1287⟩,⟨(R Z2370 u48 48),(R Z6226 u82 82),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3255 127),Z7006,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4894 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5793 u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2634 113),Z6412,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R (R Z7213 u82 82) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R Z722 u94 94),(R Z5037 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5983,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u127 Z2847 127),Z6591,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3699,(R Z7531 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4173 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1051 86),(R (R Z5282 u20 20) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u122 Z2170 122),Z6131,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3124,(R Z6836 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z317 15),(R Z4745 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1369,(R (R Z5648 u48 48) u112 112),Z1369,Z1369⟩,⟨(R u49 Z2510 49),Z6262,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R Z7089 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4922 u20 20) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1628,(R (R Z5819 u48 48) u112 112),Z1628,Z1628⟩,⟨(R u100 Z2683 100),Z6460,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3546,(R (R Z7245 u82 82) u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z751 79),(R Z5058 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),Z6014,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2891 104),Z6660,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3763,Z7593,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4354 u48 48) u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1141,Z5440,Z1141,Z1141⟩,⟨Z2241,Z6162,Z2241,Z2241⟩,⟨Z3192,(R Z6887 u88 88),Z3192,Z3192⟩⟩,⟨⟨Z374,(R (R Z4809 u48 48) u112 112),Z374,Z374⟩,⟨Z1413,(R (R Z5698 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u113 Z2534 113),Z6312,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R Z7122 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z643,(R Z4979 u76 76),Z643,Z643⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5858 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6503 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3595,(R Z7308 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5123 u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z2001 u40 40),Z6039,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6714 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3831,Z7676,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,Z7745,(R u65 Z25 65)⟩,⟨Z951,(R (R Z5174 u48 48) u112 112),Z951,Z951⟩,⟨Z2108,Z6080,Z2108,Z2108⟩,⟨(R u122 (R u90 Z3011 90) 122),Z6781,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R u65 Z226 65),Z4551,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1248,Z5496,Z1248,Z1248⟩,⟨Z2344,(R Z6202 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3239 63),(R Z6971 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4872 u48 48) u102 102) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,(R (R Z5739 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2595 49),(R Z6366 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3437,(R Z7176 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z695,(R (R Z5022 u76 76) u102 102),Z695,Z695⟩,⟨(R u100 Z1798 100),(R Z5962 u82 82),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u86 Z2794 86),Z6563,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3649,(R Z7509 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4080 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5247 u20 20),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u44 Z2138 44),Z6112,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3071,(R Z6818 u94 94),Z3071,Z3071⟩⟩,⟨⟨Z284,(R (R Z4714 u48 48) u112 112),Z284,Z284⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z5618 u102 102),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6236,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3259 127),(R Z7041 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4901,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1553,(R Z5799 u102 102),Z1553,Z1553⟩,⟨Z2647,Z6419,Z2647,Z2647⟩,⟨Z3495,(R (R Z7227 u82 82) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z732 15),(R Z5042 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5990,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2855,Z6596,Z2855,Z2855⟩,⟨Z3725,(R Z7537 u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4186,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1058 86),(R Z5292 u20 20),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2180,Z6136,Z2180,Z2180⟩,⟨(R u127 Z3151 127),Z6842,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4757,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1381,Z5656,Z1381,Z1381⟩,⟨(R u49 Z2515 49),Z6271,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),Z7097,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4928 u20 20) u76 76) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5834 u48 48) u112 112),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2688,Z6478,Z2688,Z2688⟩,⟨Z3557,(R Z7251 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5069 u20 20) u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1929,Z6019,Z1929,Z1929⟩,⟨(R u104 Z2902 104),Z6666,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3774,(R Z7633 u94 94),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4456 u48 48) u112 112),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1155,(R (R Z5450 u48 48) u112 112),Z1155,Z1155⟩,⟨(R u44 Z2258 44),(R Z6172 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3200 u58 58),Z6898,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R Z378 u40 40),Z4831,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1425,Z5706,Z1425,Z1425⟩,⟨(R u113 Z2538 113),Z6319,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,Z7128,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1734 u36 36),(R (R Z5864 u48 48) u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2739 113),Z6534,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R Z7318 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5134 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2009 104),(R Z6046 u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),Z6727,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3860,(R Z7689 u94 94),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R Z7701 u94 94),(R u1 Z5 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5144 u48 48) u112 112),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6062,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z6737 u94 94),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4478 u102 102),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1179 u88 88),(R (R Z5460 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,(R Z6184 u82 82),Z2300,Z2300⟩,⟨(R u122 Z3209 122),(R Z6909 u82 82),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4840 u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1438,(R Z5720 u102 102),Z1438,Z1438⟩,⟨(R u49 Z2545 49),Z6336,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3393,Z7141,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z660 79),(R Z4999 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1753 100),Z5879,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2753,Z6540,Z2753,Z2753⟩,⟨Z3620,(R (R Z7400 u88 88) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3984 u20 20),Z7766,(R u65 Z31 65)⟩,⟨Z962,(R (R Z5188 u48 48) u112 112),Z962,Z962⟩,⟨Z2115,Z6091,Z2115,Z2115⟩,⟨(R u63 Z3037 63),(R Z6797 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4636 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1264 90),Z5506,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2356,(R Z6212 u82 82),Z2356,Z2356⟩,⟨(R u127 Z3248 127),Z6980,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4883,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1496 u94 94),(R (R Z5748 u48 48) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2610 49),(R Z6380 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3456,Z3456⟩⟩,⟨⟨Z710,(R (R Z5027 u76 76) u102 102),Z710,Z710⟩,⟨Z1817,Z5970,Z1817,Z1817⟩,⟨(R u63 Z2815 63),Z6578,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3671,(R (R Z7519 u88 88) u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4118 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5261 u20 20),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u44 Z2147 44),Z6119,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u122 Z3101 122),Z6825,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z300,(R Z4733 u76 76),Z300,Z300⟩,⟨Z1355,(R Z5624 u102 102),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6246,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,Z7056,Z3264,Z3264⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4912 u76 76) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5805 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6442,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3517,(R Z7234 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z744 79),(R Z5049 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1892,Z5996,Z1892,Z1892⟩,⟨Z2877,Z6615,Z2877,Z2877⟩,⟨Z3735,(R Z7554 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4210 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R Z5303 u20 20) u48 48) u112 112),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u44 Z2191 44),Z6147,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3163 127),Z6859,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4775 u20 20) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,(R Z5674 u102 102),Z1390,Z1390⟩,⟨(R u113 Z2526 113),Z6282,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,Z7112,Z3320,Z3320⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4934 u20 20) u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1659,(R (R Z5847 u48 48) u112 112),Z1659,Z1659⟩,⟨(R u100 Z2693 100),Z6486,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3575,(R Z7266 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z761 15),Z5094,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1934,Z6030,Z1934,Z1934⟩,⟨(R u49 Z2929 49),Z6692,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3800,Z7646,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R Z7719 u94 94),(R u1 Z18 1)⟩,⟨Z934,(R Z5157 u102 102),Z934,Z934⟩,⟨Z2086,Z6067,Z2086,Z2086⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6744,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨Z194,(R Z4519 u102 102),Z194,Z194⟩,⟨Z1191,(R (R Z5484 u48 48) u112 112),Z1191,Z1191⟩,⟨Z2327,(R (R Z6190 u82 82) u94 94),Z2327,Z2327⟩,⟨(R u122 Z3220 122),(R Z6947 u88 88),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4853,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1455,(R Z5724 u102 102),Z1455,Z1455⟩,⟨(R u113 Z2568 113),(R Z6356 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3412,Z7149,Z3412,Z3412⟩⟩,⟨⟨Z683,(R Z5006 u76 76),Z683,Z683⟩,⟨(R Z1786 u36 36),Z5943,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2774,Z6554,Z2774,Z2774⟩,⟨Z3637,(R Z7497 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4038,Z7792,(R u1 Z37 1)⟩,⟨Z966,(R Z5210 u20 20),Z966,Z966⟩,⟨Z2130,Z6096,Z2130,Z2130⟩,⟨(R u127 Z3051 127),(R Z6803 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z262,Z4668,Z262,Z262⟩,⟨(R u90 Z1271 90),Z5596,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2366,(R Z6222 u82 82),Z2366,Z2366⟩,⟨(R u127 Z3252 127),(R Z6990 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z466,(R (R Z4890 u48 48) u112 112),Z466,Z466⟩,⟨Z1504,Z5752,Z1504,Z1504⟩,⟨(R u113 Z2624 113),(R Z6390 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3464,(R (R Z7209 u82 82) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z719,(R Z5034 u76 76),Z719,Z719⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5978,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u127 Z2840 127),Z6587,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3686,(R Z7527 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z88,Z4146,Z88,Z88⟩,⟨(R Z1045 u22 22),(R Z5267 u20 20),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2167,(R Z6126 u94 94),Z2167,Z2167⟩,⟨(R u122 Z3112 122),(R Z6830 u94 94),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4740 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1363,Z5637,Z1363,Z1363⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6255,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7085 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z512,(R (R (R Z4917 u48 48) u76 76) u112 112),Z512,Z512⟩,⟨Z1606,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1606,Z1606⟩,⟨Z2680,Z6456,Z2680,Z2680⟩,⟨Z3536,(R (R Z7239 u82 82) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1912,Z6006,Z1912,Z1912⟩,⟨(R Z2884 u40 40),Z6623,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3741,(R Z7564 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,(R Z4234 u20 20),Z141,Z141⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z5431,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨(R Z2237 u108 108),Z6158,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,Z6879,Z3175,Z3175⟩⟩,⟨⟨Z356,Z4802,Z356,Z356⟩,⟨Z1400,(R (R Z5683 u48 48) u112 112),Z1400,Z1400⟩,⟨(R u113 Z2531 113),(R Z6294 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R Z7118 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z621 15),(R Z4955 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5853 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6498 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,(R Z7287 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z786 79),Z5101,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1944,(R Z6035 u82 82),Z1944,Z1944⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6703,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,⟨Z3827,Z7658,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7730 u94 94),(R u65 Z22 65)⟩,⟨Z948,(R Z5163 u102 102),Z948,Z948⟩,⟨Z2104,Z6072,Z2104,Z2104⟩,⟨(R u122 Z3008 122),(R (R Z6753 u82 82) u94 94),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u1 Z213 1),Z4542,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1204 u20 20) u22 22),Z5492,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2339,(R Z6198 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3235 63),(R Z6955 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4868 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1468,Z5735,Z1468,Z1468⟩,⟨(R u113 Z2573 113),(R Z6362 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,Z7168,Z3420,Z3420⟩⟩,⟨⟨Z691,(R Z5010 u76 76),Z691,Z691⟩,⟨Z1791,Z5958,Z1791,Z1791⟩,⟨(R u86 Z2783 86),Z6559,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3644,(R Z7502 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4051 u76 76),Z7837,(R u1 Z41 1)⟩,⟨Z1005,(R Z5236 u20 20),Z1005,Z1005⟩,⟨Z2135,Z6106,Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z6810,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z275,Z4706,Z275,Z275⟩,⟨(R u90 Z1317 90),(R (R Z5604 u48 48) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2381,(R Z6227 u82 82),Z2381,Z2381⟩,⟨(R u127 Z3256 127),Z7031,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z481,(R (R Z4898 u48 48) u112 112),Z481,Z481⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5796 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2635 113),Z6414,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,(R (R Z7216 u82 82) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5038 u48 48) u76 76) u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5984,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u127 Z2849 127),Z6592,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,(R Z7533 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4174 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1052 86),(R (R Z5283 u20 20) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2171,Z6132,Z2171,Z2171⟩,⟨(R u63 Z3127 63),(R Z6837 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1371,(R (R Z5649 u48 48) u112 112),Z1371,Z1371⟩,⟨(R u49 Z2511 49),Z6263,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R Z7091 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4924 u20 20) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1629,(R (R Z5824 u48 48) u112 112),Z1629,Z1629⟩,⟨(R u100 Z2685 100),Z6463,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3547,(R (R Z7246 u82 82) u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z752 79),(R Z5061 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1920 u102 102),Z6015,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2896,Z6662,Z2896,Z2896⟩,⟨Z3765,Z7594,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4356 u48 48) u112 112),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1142,Z5443,Z1142,Z1142⟩,⟨(R u44 Z2245 44),Z6163,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3197,Z6889,Z3197,Z3197⟩⟩,⟨⟨(R Z375 u40 40),Z4811,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1421 90),(R (R Z5702 u48 48) u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2535 113),Z6314,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3355,(R Z7124 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z645 79),(R Z4980 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5859 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6518 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3602,(R (R Z7309 u88 88) u94 94),Z3602,Z3602⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5125,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2004 104),Z6040,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),(R Z6717 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3832,Z7682,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,Z7756,(R u65 Z27 65)⟩,⟨Z952,Z5177,Z952,Z952⟩,⟨Z2109,Z6086,Z2109,Z2109⟩,⟨(R u122 Z3012 122),Z6789,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4593 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1256 u26 26),(R (R Z5499 u48 48) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2345,(R Z6203 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3241 63),Z6972,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4873 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,Z5740,Z1490,Z1490⟩,⟨(R u49 Z2597 49),(R Z6368 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3446,(R (R Z7177 u82 82) u94 94),Z3446,Z3446⟩⟩,⟨⟨Z702,(R (R Z5023 u76 76) u102 102),Z702,Z702⟩,⟨(R u100 Z1799 100),(R Z5963 u82 82),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u86 Z2797 86),Z6564,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3651,(R Z7510 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5249 u20 20) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u44 Z2140 44),(R Z6114 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3088 44),Z6819,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4716 u48 48) u112 112),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5619 u102 102),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6238 u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3260 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4904 u20 20) u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5800 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2668 u36 36),Z6426,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3496,(R Z7228 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1873,Z5991,Z1873,Z1873⟩,⟨Z2859,Z6606,Z2859,Z2859⟩,⟨Z3726,(R Z7542 u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4194 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1059 86),(R (R (R Z5294 u20 20) u48 48) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u122 Z2181 122),Z6138,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3152 127),Z6844,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4759 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1382,(R (R Z5659 u48 48) u112 112),Z1382,Z1382⟩,⟨(R u49 Z2518 49),Z6272,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R Z7107 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4929 u20 20) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5838,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u100 Z2689 100),Z6479,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3559,(R Z7253 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z757 79),(R Z5071 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1930,Z6020,Z1930,Z1930⟩,⟨(R Z2907 u88 88),Z6667,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3793,(R Z7639 u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z173,Z4462,Z173,Z173⟩,⟨Z1167,Z5453,Z1167,Z1167⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z6174 u82 82),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨Z3201,(R (R Z6903 u82 82) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4834 u48 48) u112 112),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1429,Z5707,Z1429,Z1429⟩,⟨(R u113 Z2539 113),Z6320,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3375,Z7129,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z656 79),(R Z4988 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1735 u36 36),(R (R Z5865 u48 48) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2743 113),Z6535,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,Z7333,Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5135,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,Z6050,Z2029,Z2029⟩,⟨(R u122 Z2992 122),Z6728,(R u122 Z2992 122),(R u122 Z2992 122)⟩,⟨Z3861,(R Z7691 u94 94),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R Z7702 u94 94),(R u1 Z8 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z5145,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6063,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u122 (R u90 Z3001 90) 122),Z6738,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4498 u48 48) u112 112),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1180 u88 88),Z5462,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2317,(R Z6186 u82 82),Z2317,Z2317⟩,⟨Z3211,(R Z6911 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4845 u48 48) u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1445 u76 76),(R (R (R Z5721 u48 48) u102 102) u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2547 49),Z6338,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,Z7142,Z3395,Z3395⟩⟩,⟨⟨Z669,(R Z5000 u76 76),Z669,Z669⟩,⟨(R Z1763 u102 102),(R Z5887 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2756,Z6546,Z2756,Z2756⟩,⟨Z3632,(R Z7401 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4006,Z7772,(R u65 Z34 65)⟩,⟨Z963,(R (R Z5189 u48 48) u112 112),Z963,Z963⟩,⟨Z2116,Z6092,Z2116,Z2116⟩,⟨(R u127 Z3045 127),(R Z6798 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,Z4646,Z247,Z247⟩,⟨(R u90 Z1265 90),Z5587,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2357,(R Z6218 u82 82),Z2357,Z2357⟩,⟨(R u127 Z3249 127),(R Z6982 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z455,(R (R Z4885 u48 48) u112 112),Z455,Z455⟩,⟨(R Z1497 u94 94),(R (R Z5749 u48 48) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2621 113),(R Z6386 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,(R (R Z7205 u82 82) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z712,(R (R Z5028 u76 76) u102 102),Z712,Z712⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5972,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2826 63),Z6579,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,(R Z7522 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4122 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R (R Z5264 u20 20) u48 48) u112 112),Z1023,Z1023⟩,⟨(R u44 Z2149 44),Z6122,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3106,Z6826,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4734 u20 20) u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1356,(R (R Z5628 u48 48) u112 112),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6248,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z7080,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4913 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5807 u48 48) u102 102) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6443,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3519,(R Z7235 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z745 79),(R Z5050 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1893,Z5998,Z1893,Z1893⟩,⟨(R Z2880 u40 40),Z6616,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3737,(R Z7555 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4212 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R Z5307 u20 20) u48 48) u112 112),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2229,Z6148,Z2229,Z2229⟩,⟨(R u127 Z3164 127),Z6860,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4780 u20 20) u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1392,Z1392⟩,⟨(R u113 Z2527 113),Z6283,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,Z7114,Z3323,Z3323⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4935 u20 20) u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5848 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2695,(R Z6494 u94 94),Z2695,Z2695⟩,⟨Z3577,(R Z7268 u82 82),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z763 15),Z5095,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1941,Z6031,Z1941,Z1941⟩,⟨(R u49 Z2930 49),Z6695,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3813,Z7648,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R Z7720 u94 94),(R u65 Z19 65)⟩,⟨Z935,(R Z5159 u102 102),Z935,Z935⟩,⟨Z2087,Z6068,Z2087,Z2087⟩,⟨(R u122 Z3005 122),Z6746,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u1 Z200 1),Z4527,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1192,Z5486,Z1192,Z1192⟩,⟨Z2328,(R Z6194 u82 82),Z2328,Z2328⟩,⟨(R Z3227 u94 94),(R Z6949 u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4855 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1456,(R (R Z5728 u48 48) u112 112),Z1456,Z1456⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z6358 u88 88) u94 94),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3413,Z7150,Z3413,Z3413⟩⟩,⟨⟨Z688,(R Z5007 u76 76),Z688,Z688⟩,⟨(R Z1787 u36 36),Z5954,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2775 u22 22),Z6555,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3639,(R Z7498 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4042,Z7794,(R u1 Z38 1)⟩,⟨Z967,(R Z5211 u20 20),Z967,Z967⟩,⟨Z2131,(R Z6102 u82 82),Z2131,Z2131⟩,⟨(R u127 Z3056 127),(R Z6804 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4678 u48 48) u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1277,(R Z5599 u102 102),Z1277,Z1277⟩,⟨Z2367,(R Z6223 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3253 127),Z6993,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z470,Z4891,Z470,Z470⟩,⟨Z1510,(R Z5789 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2632 113),Z6410,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R (R Z7211 u82 82) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z720 u94 94),(R Z5035 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5979,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2841 127),Z6588,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3688,(R Z7528 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4158,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1046 u22 22),(R (R Z5277 u20 20) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u122 Z2168 122),(R Z6128 u94 94),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3115,(R Z6831 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4742 u76 76) u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1364,(R (R Z5643 u48 48) u112 112),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6256,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7086 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4919 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1617,(R Z5814 u102 102),Z1617,Z1617⟩,⟨(R u100 Z2681 100),Z6458,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3540,(R (R Z7242 u82 82) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z749 79),(R Z5054 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1917,Z6007,Z1917,Z1917⟩,⟨Z2886,Z6624,Z2886,Z2886⟩,⟨Z3742,(R Z7578 u94 94),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z4238 u20 20) u48 48) u112 112),Z146,Z146⟩,⟨Z1129,Z5432,Z1129,Z1129⟩,⟨(R Z2238 u108 108),Z6159,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,Z6881,Z3177,Z3177⟩⟩,⟨⟨Z359,Z4806,Z359,Z359⟩,⟨Z1401,(R (R Z5689 u48 48) u112 112),Z1401,Z1401⟩,⟨(R u113 Z2532 113),Z6310,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R Z7119 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5855,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6499 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R Z7288 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z787 79),Z5116,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1946 u40 40),(R Z6036 u82 82),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6704,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨Z3829,Z7663,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,Z7737,(R u65 Z23 65)⟩,⟨Z949,(R Z5164 u102 102),Z949,Z949⟩,⟨Z2105,Z6078,Z2105,Z2105⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z6754 u82 82),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u65 Z221 65),Z4548,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1208 u20 20) u22 22),Z5494,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2342,(R Z6199 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R Z6956 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4869 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1469,Z5736,Z1469,Z1469⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6363 u88 88),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3432,Z7170,Z3432,Z3432⟩⟩,⟨⟨Z692,(R Z5011 u76 76),Z692,Z692⟩,⟨(R u100 Z1796 100),Z5959,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u86 Z2788 86),Z6560,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3645,(R Z7504 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4070 u76 76),Z7840,(R u1 Z42 1)⟩,⟨Z1006,(R (R (R Z5243 u20 20) u48 48) u112 112),Z1006,Z1006⟩,⟨Z2136,Z6108,Z2136,Z2136⟩,⟨(R u127 Z3063 127),Z6814,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4710 u48 48) u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u122 (R u90 Z1318 90) 122),Z5605,(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2384,(R Z6228 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z7034,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4899 u48 48) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5797 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2636 113),Z6416,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,(R Z7217 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z728 15),(R Z5040 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1860 100),(R Z5986 u94 94),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2850 127),Z6594,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3704,(R Z7535 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4176 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1053 86),(R (R Z5284 u20 20) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u122 Z2172 122),Z6134,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3128 63),Z6839,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4748 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,Z5650,Z1375,Z1375⟩,⟨(R u49 Z2512 49),Z6264,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3294 127),(R Z7092 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4925 u20 20) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1630,(R (R Z5828 u48 48) u112 112),Z1630,Z1630⟩,⟨Z2686,Z6471,Z2686,Z2686⟩,⟨Z3553,(R Z7248 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z753 79),(R Z5062 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1922 u102 102),Z6016,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 Z2897 104),Z6663,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3771,Z7595,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4428,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1153,(R Z5445 u102 102),Z1153,Z1153⟩,⟨(R u44 Z2246 44),Z6164,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3198 u58 58),(R Z6890 u94 94),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R Z376 u40 40),Z4827,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u90 Z1422 90),(R (R Z5703 u48 48) u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2536 113),Z6316,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R Z7125 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4982 u76 76) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,Z5862,Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R Z6522 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R Z7310 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5127,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2006 104),Z6042,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),Z6719,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3854,Z7683,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,Z7757,(R u65 Z28 65)⟩,⟨Z953,(R (R Z5179 u48 48) u112 112),Z953,Z953⟩,⟨Z2110,Z6087,Z2110,Z2110⟩,⟨Z3018,(R Z6794 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4606 u48 48) u102 102) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1259 u26 26),(R (R Z5503 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2347,(R Z6204 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3242 63),Z6974,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4874 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,Z5741,Z1491,Z1491⟩,⟨(R u49 Z2598 49),(R Z6370 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,(R (R Z7188 u82 82) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z704,(R (R Z5024 u76 76) u102 102),Z704,Z704⟩,⟨(R u100 Z1800 100),(R Z5964 u82 82),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2800 u102 102),Z6570,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3661,(R (R Z7512 u88 88) u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4108 u48 48) u76 76) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z5254 u20 20) u48 48) u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2141,(R Z6115 u88 88),Z2141,Z2141⟩,⟨(R u44 Z3091 44),Z6820,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4718 u48 48) u112 112),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1341,(R (R (R Z5621 u48 48) u102 102) u112 112),Z1341,Z1341⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6240 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3261 127),(R Z7043 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4908 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2669 u20 20),Z6428,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3498,(R Z7229 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z741 15),(R Z5045 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1874,Z5992,Z1874,Z1874⟩,⟨Z2860,Z6607,Z2860,Z2860⟩,⟨Z3729,(R Z7543 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4196 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,(R Z5295 u20 20),Z1063,Z1063⟩,⟨(R u122 Z2182 122),Z6139,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3153 127),Z6845,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4764 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1383,Z5660,Z1383,Z1383⟩,⟨(R u49 Z2522 49),Z6278,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R Z3316 u112 112),Z7108,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4930 u20 20) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1655 u94 94),(R (R Z5839 u48 48) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u100 Z2690 100),Z6482,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3560,(R Z7254 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z758,(R Z5072 u20 20),Z758,Z758⟩,⟨Z1931,Z6022,Z1931,Z1931⟩,⟨Z2912,Z6668,Z2912,Z2912⟩,⟨Z3794,(R Z7640 u94 94),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4464,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1168,(R Z5455 u102 102),Z1168,Z1168⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R Z6178 u82 82) u88 88),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R Z3202 u58 58),(R Z6904 u82 82),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z380,Z4835,Z380,Z380⟩,⟨(R u90 Z1431 90),(R Z5717 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2540 113),Z6326,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,Z7133,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z657 79),(R Z4991 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1736 u36 36),(R (R Z5869 u48 48) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2744 113),Z6536,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,(R Z7343 u94 94),Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5136,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6052,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u122 Z2994 122),(R Z6731 u82 82),(R u122 Z2994 122),(R u122 Z2994 122)⟩,⟨Z3862,(R Z7693 u94 94),Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31120 ok31120)
