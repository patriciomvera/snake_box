import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s28312 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3228003) (lf 9003056040948131495986) (lf 90117)) (node (lf 1400875) (lf 13825064976) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 9298239982621621616704) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 12818677840) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7453250302387237781643) (lf 123156241842192) (lf 8560280145480326545468) (lf 7453250302387237781643)) (node (lf 7583686697) (lf 136349911810076) (lf 7583686697) (lf 7583686697)) (node (lf 16711950553) (lf 1044957718492545036) (lf 16711950553) (lf 16711950553)) (node (lf 16846315739) (lf 891789696731381772) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 1080963977066709046) (lf 1098999263142969436) (lf 14429642899)) (node (lf 67623924949035) (lf 8264925065921484406828) (lf 67623924949035) (lf 67623924949035)) (node (lf 876611) (lf 860290894061338662) (lf 876611) (lf 876611)) (node (lf 17249018097) (lf 9002893894868871446548) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269903) (lf 864776894657298448) (lf 1269903) (lf 1269903)) (node (lf 1597507) (lf 136351119769646) (lf 1597507) (lf 1597507)) (node (lf 1117024664621449384) (lf 107757508788287) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359035) (lf 115454224498724) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3228021) (lf 108857020432440) (lf 1335431)) (node (lf 8633913991695749628042) (lf 1135026961187029008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465169) (lf 136353804124246) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 990910678095855704) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 783718698635870248) (lf 972885277557784644) (lf 5301985295)) (node (lf 11216124825265393434640) (lf 8855211866882985787432) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 9224371956933029609626) (lf 1004418175557320724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 891789697402585100) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 1080969471201927232) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 8855301941074556616748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 91266713640998) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1098959680724369428) (lf 3350935) (lf 3350935))) (node (node (lf 12953329821) (lf 1008898681950502928) (lf 12953329821) (lf 12953329821)) (node (lf 5302181895) (lf 8265006136212335362102) (lf 5302181895) (lf 5302181895)) (node (lf 13429788193594314407980) (lf 122608700719172) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293509) (lf 891803990382542886) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1220741) (lf 3416479) (lf 134148203872312) (lf 1220741)) (node (lf 7315365933) (lf 6420241642551826022428) (lf 7315365933) (lf 7315365933)) (node (lf 133605361377491) (lf 8855446081551400173658) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 127556167499880) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 13087637548) (lf 1098987168514834502) (lf 10403094675)) (node (lf 16443220147) (lf 9297978760649094119464) (lf 16443220147) (lf 16443220147)) (node (lf 15101304989) (lf 105015977410596) (lf 15101304989) (lf 15101304989)) (node (lf 1007711) (lf 81367618846740) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280084) (lf 14631329882) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 9150666019036560490540) (lf 12685107357) (lf 12685107357)) (node (lf 7449944167) (lf 882810542271004722) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 97861903990820) (lf 3522847) (lf 3522847))) (node (node (lf 10773348921001831055364) (lf 837765192095219728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047159879) (lf 105565599039546) (lf 7047159879) (lf 7047159879)) (node (lf 16040943791) (lf 1044943972181205062) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 909820588183715882) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384583) (lf 94562496643088) (lf 7969876248729490063420) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 100066027552796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415303) (lf 860280996711710732) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 882782497342259212) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1220755) (lf 963877534318641198) (lf 990910671452045392) (lf 1220755)) (node (lf 135801968418983) (lf 131952670539816) (lf 135801968418983) (lf 135801968418983)) (node (lf 106389051217826615441096736) (lf 118760074313764) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1958079) (lf 945837291111645204) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615890572) (lf 1008926176385433690) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516155) (lf 8855274920576303972398) (lf 516155) (lf 516155)) (node (lf 8121098345) (lf 127556167467064) (lf 8121098345) (lf 8121098345)) (node (lf 3457327) (lf 1044938474622779428) (lf 3457327) (lf 3457327))) (node (node (lf 8486322021408760414342) (lf 1080963973643681808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772278987) (lf 9298086860234290741312) (lf 15772278987) (lf 15772278987)) (node (lf 17181843694) (lf 1044946177043005514) (lf 17181843694) (lf 17181843694)) (node (lf 3359067) (lf 972870985248866346) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 90119) (lf 3309929) (lf 990895278289027128) (lf 90119)) (node (lf 102816082665643) (lf 1135020364117164048) (lf 102816082665643) (lf 102816082665643)) (node (lf 100948774286038799349235726) (lf 123159127523406) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724936103172250681444) (lf 134155384815696) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 24740957921293) (lf 136350381572112) (lf 891820483728162884) (lf 24740957921293)) (node (lf 4362444841) (lf 8855419025868775440412) (lf 4362444841) (lf 4362444841)) (node (lf 67626206978123) (lf 122605478903828) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 990868890009927692) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237141) (lf 864793393975787578) (lf 1237141) (lf 1237141)) (node (lf 94905178124558541550600218) (lf 7084369473998944649260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 1004413778718703654) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 909808493958610964) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564823) (lf 981870486713761808) (lf 1564823) (lf 1564823)) (node (lf 680003) (lf 8265123225404600696878) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 945863686705791044) (lf 7181262891) (lf 7181262891)) (node (lf 3522875) (lf 7248412708) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3252619) (lf 108858899480632) (lf 1597579)) (node (lf 3020251149) (lf 1117024657037197328) (lf 3020251149) (lf 3020251149)) (node (lf 7584096337) (lf 138553095848026) (lf 7584096337) (lf 7584096337)) (node (lf 8121147447) (lf 1044953867785855064) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 864783491928686632) (lf 7969939303522319876164) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 6862972514117985091624) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555816989) (lf 1044916484390510612) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 972854491232206860) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627475) (lf 1135012670153392192) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 8855364991469339918380) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 882810541734133802) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 972868784883023908) (lf 3375377) (lf 3375377))) (node (node (lf 15101075617) (lf 783720896249823248) (lf 15101075617) (lf 15101075617)) (node (lf 127008023109831) (lf 119858981978166) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 909835989198389318) (lf 7584211047) (lf 7584211047)) (node (lf 3227975) (lf 1044926379994841126) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 990910671452045368) (lf 13221666949)) (node (lf 59926403915789) (lf 6862972507520915324956) (lf 59926403915789) (lf 59926403915789)) (node (lf 981902380672499858) (lf 9298239996915272777818) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077753) (lf 1099005860212703327) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 1080958479508570156) (lf 1098987168515063878) (lf 14161207443)) (node (lf 16376103090) (lf 9297996775047603634216) (lf 16376103090) (lf 16376103090)) (node (lf 794719) (lf 108864469516324) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 972858889278357524) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186381) (lf 16107462768) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559213) (lf 7600878309163263246382) (lf 12953559213) (lf 12953559213)) (node (lf 6912794663) (lf 122607492530226) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 108856349229092) (lf 3260709) (lf 3260709))) (node (node (lf 88859811084653856798556166) (lf 963865983540641808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159889) (lf 8855301948771138011194) (lf 7047159889) (lf 7047159889)) (node (lf 8855513644349823500462) (lf 122608834936902) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342673) (lf 846770193803214890) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2885787659) (lf 107214597963792) (lf 7969885255928744820796) (lf 2885787659)) (node (lf 131403384938639) (lf 8264979100320919928860) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 882782499154460684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284696) (lf 990868890009763852) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1220741) (lf 1080959575597105187) (lf 1044956066809086032) (lf 1220741)) (node (lf 1107989974220062870) (lf 9150548923247225389096) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 141302345474265) (lf 120952655151140) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067569) (lf 81371108671508) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 1080987066810892384) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 105564793733166) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487820840) (lf 882810542942093372) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195187) (lf 909834881834975268) (lf 3195187) (lf 3195187))) (node (node (lf 31338833174565) (lf 12482723856) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 131954281152576) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 1098989367538212938) (lf 7852679251) (lf 7852679251)) (node (lf 3244381) (lf 97861904039986) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 909834881834975288) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 16643981328) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813078204559) (lf 8855401038958056620110) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407238955417700) (lf 990907373118521426) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 11610988683) (lf 10940022812) (lf 891820485607211076) (lf 11610988683)) (node (lf 7583834157) (lf 9298275991627431346204) (lf 7583834157) (lf 7583834157)) (node (lf 104576584825608357357895706) (lf 882786897200971796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084829) (lf 7305757406889440149516) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14563942549) (lf 1080966176089964602) (lf 14563942549) (lf 14563942549)) (node (lf 103916399583387) (lf 8855256905078282829868) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 945860936248999974) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1044916484390387732) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 774711497837576208) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 9150666020136072118318) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 1004421477313478724) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 1098997064119549988) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3449251) (lf 972888576092618808) (lf 1089541)) (node (lf 59926403964965) (lf 6420223628153316507676) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396716473473078771728) (lf 136355548954736) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130791) (lf 122610042896472) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035389081661512728588) (lf 1080956280485314600) (lf 1044942872938086468) (lf 10035389081661512728588)) (node (lf 16308953267) (lf 8264925063722461151272) (lf 16308953267) (lf 16308953267)) (node (lf 1567305453124927516) (lf 1099000914557960212) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1153060609606975676) (lf 1098955282677628940) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698373275) (lf 1008919577168183374) (lf 14698373275) (lf 14698373275)) (node (lf 35738221912093) (lf 136350985551916) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564549) (lf 105014769614890) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 846770192460890148) (lf 3293461) (lf 3293461))) (node (node (lf 352291) (lf 927836086473162768) (lf 352291) (lf 352291)) (node (lf 1035941177349128326) (lf 138550679928886) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927759) (lf 108858027147334) (lf 7449927759) (lf 7449927759)) (node (lf 3490121) (lf 7969876236634862157862) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1237127) (lf 3506559) (lf 1044956066809086008) (lf 1237127)) (node (lf 11611226252) (lf 7895990175650529263644) (lf 11611226252) (lf 11611226252)) (node (lf 1761367) (lf 12818571320) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 666609714423037964) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 111057922818122) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8265006128515753967656) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 111057050353700) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 9002758786880050085908) (lf 2056439) (lf 2056439))) (node (node (lf 121508719763613) (lf 16644595832) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472877) (lf 8264961095818015064110) (lf 139101174472877) (lf 139101174472877)) (node (lf 15638257831) (lf 1044932977064927282) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 127550328602660) (lf 3211559) (lf 3211559))) (node (node (lf 127005338443943) (lf 1135002771930857488) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 8043744288718243676218) (lf 1663051) (lf 1663051)) (node (lf 7584194665) (lf 111057050402890) (lf 7584194665) (lf 7584194665)) (node (lf 3277139) (lf 7969876238833885413418) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10403029131) (lf 107215269134352) (lf 990895278289190972) (lf 10403029131)) (node (lf 1071961176664227982) (lf 8043645193033766928412) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1777753) (lf 909804096918732812) (lf 1777753) (lf 1777753)) (node (lf 8389615723) (lf 747674509326467084) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838659603) (lf 1116988373153112110) (lf 1099005860212703312) (lf 5838659603)) (node (lf 66524279136297) (lf 9150593959243499175976) (lf 66524279136297) (lf 66524279136297)) (node (lf 1153045214564941984) (lf 12818677796) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 846758099175309332) (lf 8658034785) (lf 8658034785))) (node (node (lf 778263) (lf 1117024662070427760) (lf 778263) (lf 778263)) (node (lf 4362575929) (lf 9150449847353957941294) (lf 4362575929) (lf 4362575929)) (node (lf 136905372803301) (lf 972880879981101116) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326259) (lf 107759387836452) (lf 3326259) (lf 3326259))) (node (node (lf 57728185999399) (lf 927847081589604368) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832722061) (lf 8855401031261475225664) (lf 14832722061) (lf 14832722061)) (node (lf 16846332147) (lf 118760074313808) (lf 16846332147) (lf 16846332147)) (node (lf 3375457) (lf 7969876243231931924530) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 990899676335603768) (lf 1335429)) (node (lf 6862972516324592599178) (lf 1080981565829988368) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071978770998018190) (lf 9150666037728258162766) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980582645) (lf 115455969452114) (lf 16980582645) (lf 16980582645))) (node (node (lf 774704907278172292) (lf 1134996726765027356) (lf 8560199085085080240196) (lf 774704907278172292)) (node (lf 7583637521) (lf 7084324435803647606824) (lf 7583637521) (lf 7583637521)) (node (lf 120410684874907) (lf 1004413777510744084) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 846753703007846412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 1008911880586788928) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 7600923344060025405484) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 990896932522786854) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 9002983966861419020308) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 864783491727163408) (lf 4362346513) (lf 4362346513)) (node (lf 125357547602052) (lf 102266795671606) (lf 125357547602052) (lf 125357547602052)) (node (lf 68727060930661) (lf 1044942872669577284) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178821) (lf 1099005860212703268) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 118753162035256) (lf 2483200005)) (node (lf 4094009381) (lf 92369446043676) (lf 4094009381) (lf 4094009381)) (node (lf 12470404365078690807826) (lf 8855419057754612645974) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880247) (lf 1044956066809110620) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 878304193461829676) (lf 972886377069412422) (lf 5570207763)) (node (lf 102816619585683) (lf 7084369471799921393704) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980353243) (lf 105015306240036) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 990868891083964428) (lf 1056887) (lf 1056887))) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559227) (lf 8855419034664868462636) (lf 12953559227) (lf 12953559227)) (node (lf 15638241477) (lf 1044940128319766570) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 972870983906312228) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 1080958476085461008) (lf 1466531) (lf 1466531)) (node (lf 5973270597) (lf 8855446061760190873654) (lf 5973270597) (lf 5973270597)) (node (lf 16175194343) (lf 972886377539240006) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 1098969576328790054) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 89620666875920) (lf 134148204101688) (lf 13355835527)) (node (lf 1433647) (lf 9150368772665060474908) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215052822) (lf 118760074371160) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554777) (lf 9002677717688710758412) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 151734014066692) (lf 11677319203) (lf 990907372917112912) (lf 151734014066692)) (node (lf 65424633258023) (lf 8265069178910537269288) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843297) (lf 14965932068) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 882786895388934164) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 1080981569252753494) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091037) (lf 7600896323561772761134) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 122608700391480) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 909830483788398628) (lf 3244331) (lf 3244331))) (node (node (lf 127005875364007) (lf 12214255632) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 9298276008120105762874) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 111225898279995991999184976) (lf 972888576562495562) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3424599) (lf 972870983906623530) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624270987) (lf 1597456) (lf 8560235109484052758588) (lf 13624270987)) (node (lf 3154485265) (lf 8855364982673246896156) (lf 3154485265) (lf 3154485265)) (node (lf 8120967257) (lf 972882532268441612) (lf 8120967257) (lf 8120967257)) (node (lf 16980599027) (lf 8117333081340843999244) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237127) (lf 927848737836482614) (lf 9003002018643323879512) (lf 1237127)) (node (lf 1405189058732695592) (lf 6715398563727063498796) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 942181) (lf 134148203995172) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 7305793440084505690132) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319055) (lf 774704900767711248) (lf 1319055) (lf 1319055)) (node (lf 106115624304800) (lf 9298086850338686091310) (lf 106115624304800) (lf 106115624304800)) (node (lf 1117024664621465828) (lf 1004411581708681284) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211577) (lf 1044943972181000228) (lf 3211577) (lf 3211577))) (node (node (lf 7046897705) (lf 1008911876090232848) (lf 7046897705) (lf 7046897705)) (node (lf 14765605004) (lf 8855446067257749012544) (lf 14765605004) (lf 14765605004)) (node (lf 16577880243) (lf 122610311200848) (lf 16577880243) (lf 16577880243)) (node (lf 3490145) (lf 972875381953134642) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 1098976173398786098) (lf 155653)) (node (lf 90067113590792198824411146) (lf 1008919572671741968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 61028331806795) (lf 9298276011418640646208) (lf 61028331806795) (lf 61028331806795)) (node (lf 2007157) (lf 7248535632) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 123158389325840) (lf 990895279363031100) (lf 1155085)) (node (lf 4362461201) (lf 138548935098396) (lf 4362461201) (lf 4362461201)) (node (lf 136354476007638) (lf 1098955282677751820) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846315707) (lf 76971183112204) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 1080971125167358006) (lf 1099005860212736104) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 8855220876281263800364) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106994141370981130044981282) (lf 882810541465698342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 891794095449096212) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564827) (lf 927827290380009488) (lf 1564827) (lf 1564827)) (node (lf 565315) (lf 138550143057966) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 107764957970500) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 118753162035236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3277173) (lf 972886377069330488) (lf 1597575)) (node (lf 1417261) (lf 1080987063388209168) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 123159932829786) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147507) (lf 990910671653404760) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222795) (lf 878297596123529256) (lf 1044942872669454404) (lf 11745222795)) (node (lf 1466419) (lf 9150359772062875484200) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 972882532805312532) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 891789699281633292) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 1080971125838446656) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 9150449846254446313516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 1098983323579875366) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 91263223513124) (lf 3244301) (lf 3244301))) (node (node (lf 15100813469) (lf 1080956277062172688) (lf 15100813469) (lf 15100813469)) (node (lf 6912925767) (lf 8855301946572114755638) (lf 6912925767) (lf 6912925767)) (node (lf 13429788191944845590572) (lf 1098986074036666436) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3342661) (lf 91264834273318) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1613957) (lf 3506557) (lf 972892974139195448) (lf 1613957)) (node (lf 7315234829) (lf 94568469331996) (lf 7315234829) (lf 7315234829)) (node (lf 120410953375891) (lf 9150593986731289870426) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393785) (lf 127550597431391) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12013707411) (lf 981891932693938220) (lf 8560262136579375169606) (lf 12013707411)) (node (lf 16443138197) (lf 7084387486198430908456) (lf 16443138197) (lf 16443138197)) (node (lf 16980353181) (lf 107764957872164) (lf 16980353181) (lf 16980353181)) (node (lf 974943) (lf 846758097832935444) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280076) (lf 15033720928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 9298239971626505338924) (lf 16980091067) (lf 16980091067)) (node (lf 7986815079) (lf 1004410480989077554) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 1098976173398310948) (lf 3178789) (lf 3178789))) (node (node (lf 10773348923200854310916) (lf 864786790262095888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973352517) (lf 7896071256936496496698) (lf 5973352517) (lf 5973352517)) (node (lf 16040911055) (lf 1044957722384859206) (lf 16040911055) (lf 16040911055)) (node (lf 3490127) (lf 93463857528874) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384581) (lf 107213926793232) (lf 8560172059089269456956) (lf 1384581)) (node (lf 96218744414351) (lf 8855256896282189807644) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 860285394758287372) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185305) (lf 891789696731217932) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537312403) (lf 981891932828155950) (lf 1044953867785797712) (lf 10537312403)) (node (lf 855784546461073558) (lf 136350717116456) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 106390194929471084095537184) (lf 118753631862820) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445859000902036996286) (lf 972858889278521364) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270359) (lf 1080983768276009050) (lf 270359) (lf 270359)) (node (lf 516151) (lf 9150422825756193669166) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 12818677816) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211569) (lf 103361341259812) (lf 3211569) (lf 3211569))) (node (node (lf 8486322024707295297670) (lf 1116992771199516688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893197963) (lf 117660629778496) (lf 13893197963) (lf 13893197963)) (node (lf 140753663541480) (lf 1044946171204460618) (lf 140753663541480) (lf 140753663541480)) (node (lf 3490139) (lf 990885383758381098) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155655) (lf 3178861) (lf 1044938474622779448) (lf 155655)) (node (lf 96218878664843) (lf 14630469648) (lf 96218878664843) (lf 96218878664843)) (node (lf 100949364644900102929465358) (lf 131955220676686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936103172250681444) (lf 972892981051457618) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887652990688889487364) (lf 138549404860432) (lf 7969885260326791331908) (lf 9887652990688889487364)) (node (lf 3020234769) (lf 8855446047466539712540) (lf 3020234769) (lf 3020234769)) (node (lf 51133398212635) (lf 860278798225293332) (lf 51133398212635) (lf 51133398212635)) (node (lf 9298289549712696230074) (lf 1044912086343680012) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14563860629) (lf 12483584058) (lf 14563860629) (lf 14563860629)) (node (lf 94905178124557991190806554) (lf 7600878308063751618604) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876163) (lf 105014501179430) (lf 1876163) (lf 1876163)) (node (lf 17248821441) (lf 9002920916466635718676) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826967) (lf 1008892084880637968) (lf 1826967) (lf 1826967)) (node (lf 1614019) (lf 8855446057362144362542) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 945863680263340100) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 134148203872292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3375481) (lf 1098987168514752568) (lf 1335443)) (node (lf 7315234859) (lf 1135039055815114768) (lf 7315234859) (lf 7315234859)) (node (lf 6510223377) (lf 131956428636256) (lf 6510223377) (lf 6510223377)) (node (lf 7986798647) (lf 1044957723592818776) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892968591) (lf 13087604776) (lf 8560262135479863541828) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 7084333443002902364200) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605853) (lf 1044957719029415956) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719037) (lf 990868890010124300) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111123) (lf 13825761358) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 9150512896649229615148) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 882798991828877354) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 990883183660941348) (lf 3457297) (lf 3457297))) (node (node (lf 1335331) (lf 819749693805658128) (lf 1335331) (lf 1335331)) (node (lf 118211393151111) (lf 123157516910646) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 909835982755938374) (lf 7584211023) (lf 7584211023)) (node (lf 3375433) (lf 846767994779959334) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1044953867785797688) (lf 1105927)) (node (lf 59927477723149) (lf 7084333436405832597532) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089988771729391762) (lf 9298240000213807661152) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 1099005867393450088) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013756563) (lf 1080958476085649452) (lf 972888576092667978) (lf 12013756563)) (node (lf 16376021140) (lf 7600923341861002149928) (lf 16376021140) (lf 16376021140)) (node (lf 778331) (lf 108858027065380) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 81371108507668) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730843) (lf 16107044931) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953559197) (lf 100067235512366) (lf 12953559197) (lf 12953559197)) (node (lf 16040927463) (lf 1004418177570586674) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 5369167908) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120682653817520134) (lf 1008901980485435408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477237857751449668) (lf 9150449853951027707962) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 1974385) (lf 1098987168514957382) (lf 1974385) (lf 1974385)) (node (lf 3162451) (lf 8560136020396645777450) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5033271307) (lf 102265520603152) (lf 8560181066288524214332) (lf 5033271307)) (node (lf 855780147877691534) (lf 8855274910680699322396) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 1004410478438940684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521933528) (lf 1044912086343516172) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10537312389) (lf 1080959575597277230) (lf 120953527566416) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 8265123222106065813544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564942040) (lf 122610311200804) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067553) (lf 7231970434992514236436) (lf 8658067553) (lf 8658067553))) (node (node (lf 221199) (lf 1080987068958376032) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 7896071250339426730030) (lf 1564855) (lf 1564855)) (node (lf 136905372803303) (lf 882808887433527356) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227955) (lf 107757508788260) (lf 3227955) (lf 3227955))) (node (node (lf 57727112241189) (lf 1080966172666970128) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 136352327729216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 1099000918181838922) (lf 7852679219) (lf 7852679219)) (node (lf 3277149) (lf 972875381952938034) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 107757508788280) (lf 1106053)) (node (lf 129204227498123) (lf 16912449552) (lf 129204227498123) (lf 129204227498123)) (node (lf 1071978770998051014) (lf 8855446074954330406990) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1675407239156768868) (lf 1004423677276291154) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 10537246853) (lf 13087506460) (lf 9002902928456405270596) (lf 10537246853)) (node (lf 7583670289) (lf 6420241649148895789096) (lf 7583670289) (lf 7583670289)) (node (lf 121510733439179) (lf 1004410478975811604) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558109) (lf 7453331359479384997900) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1777813) (lf 927847087293972544) (lf 1777813) (lf 1777813)) (node (lf 138001394393259) (lf 9150404810258172526636) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892547) (lf 972882534013272102) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 81371108868116) (lf 3219847) (lf 3219847))) (node (node (lf 2214830097) (lf 783718697226534928) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 9298239972726016966702) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 990899682979577924) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 1044956066809085988) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1044946171204288568) (lf 1409392645)) (node (lf 33538124898317) (lf 6715371533333206204444) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 138554572243056) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1098997069152944216) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 1080956277062393896) (lf 9003056050843736145988) (lf 1204243)) (node (lf 12550824083) (lf 8855220874082240544808) (lf 12550824083) (lf 12550824083)) (node (lf 1567320846489067548) (lf 105014500835364) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1153060609606779068) (lf 8560262104693537964044) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8043618171440365453450) (lf 1008919579315667022) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 8265105209906579554348) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564517) (lf 972882534281707562) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 882798990016725028) (lf 3326229) (lf 3326229))) (node (node (lf 417827) (lf 11543085072) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 8043744286519220420662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927727) (lf 122608834707526) (lf 7449927727) (lf 7449927727)) (node (lf 3162443) (lf 972868784883367974) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 3539327) (lf 1098999263142838328) (lf 1368199)) (node (lf 103365704237196) (lf 8043564128240474112028) (lf 103365704237196) (lf 103365704237196)) (node (lf 48934106587207) (lf 107764958093380) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 7231790286609372577804) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1220629) (lf 878301994572759086) (lf 1098989367538090058) (lf 1220629)) (node (lf 31339772796967) (lf 8855301938875533361192) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 122609103093796) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 6936741465019331723284) (lf 2056431) (lf 2056431))) (node (node (lf 103914386137229) (lf 16913031292) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472861) (lf 8855256906177794457646) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911047) (lf 105015977410616) (lf 16040911047) (lf 16040911047)) (node (lf 3260711) (lf 7248216100) (lf 3260711) (lf 3260711))) (node (node (lf 100616656707719) (lf 837769590141796368) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979639883) (lf 8265123232001670463546) (lf 58829979639883) (lf 58829979639883)) (node (lf 8657969261) (lf 945866978798223434) (lf 8657969261) (lf 8657969261)) (node (lf 3293523) (lf 882798992701292586) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11476770955) (lf 113260637044752) (lf 1044938474622943292) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 8265006121918684200988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510288983) (lf 76972189941772) (lf 6510288983) (lf 6510288983)) (node (lf 8389615707) (lf 765688906225369100) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175943) (lf 1116999921649516590) (lf 134148204101712) (lf 3691175943)) (node (lf 66524816023593) (lf 9150666016837537234984) (lf 66524816023593) (lf 66524816023593)) (node (lf 1153045214564909216) (lf 7248535588) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034753) (lf 7969840197942238478356) (lf 8658034753) (lf 8658034753))) (node (node (lf 86441664369572614215221262) (lf 1135039058432458864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4362543137) (lf 9298023799943902789678) (lf 4362543137) (lf 4362543137)) (node (lf 132506789388457) (lf 1044957721713770556) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359031) (lf 1098986069003108388) (lf 3359031) (lf 3359031))) (node (node (lf 3825541157) (lf 12885426192) (lf 3825541157) (lf 3825541157)) (node (lf 14832672909) (lf 9298122889031309770816) (lf 14832672909) (lf 14832672909)) (node (lf 16443662547) (lf 118753631862864) (lf 16443662547) (lf 16443662547)) (node (lf 3408225) (lf 9002893911361545863218) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1044942872669356088) (lf 1597573)) (node (lf 8633913991695816810658) (lf 1135024762163740688) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092016033906830) (lf 119861129461846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 1098993770618060882) (lf 16712114405) (lf 16712114405))) (node (node (lf 1171471) (lf 774711505823563816) (lf 909834884116725828) (lf 1171471)) (node (lf 7583834129) (lf 7600833269868454576168) (lf 7583834129) (lf 7583834129)) (node (lf 9224371956933029675210) (lf 81370236452884) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68726792364093) (lf 882782498147827724) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 1008913531800387648) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 105564659515436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 1004423674323501094) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 9003001981259928535060) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 927833887449874448) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 8855274924974350483510) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 1044957722250641476) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195205) (lf 134148204101668) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 120952453726264) (lf 4630683653)) (node (lf 3020201997) (lf 8855193845887406506012) (lf 3020201997) (lf 3020201997)) (node (lf 12470512451469747699730) (lf 9150566962934502342742) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781975) (lf 1044957723861254236) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 864785697394393132) (lf 990900775847329862) (lf 5570256915)) (node (lf 133603213598867) (lf 100066832859176) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832853149) (lf 122607492284452) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 1044912086612508684) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569877) (lf 14362632278) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187757) (lf 9150566939844758159404) (lf 106115557187757) (lf 106115557187757)) (node (lf 16443547845) (lf 122606955888682) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 990885382684229668) (lf 3522845) (lf 3522845))) (node (node (lf 10773096719422698307588) (lf 1116987273641295888) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7047012421) (lf 9150593966940080570422) (lf 7047012421) (lf 7047012421)) (node (lf 16175194319) (lf 1004421477447696454) (lf 16175194319) (lf 16175194319)) (node (lf 3342667) (lf 8560280133385698639910) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208417415) (lf 92369915805712) (lf 7305793462074738245692) (lf 11208417415)) (node (lf 3154468903) (lf 9297942725255005323292) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748167) (lf 860268902083624972) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 765688905285795852) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1243008891726479364) (lf 11678277678) (lf 1044950569250865232) (lf 1243008891726479364)) (node (lf 93696104730989123407855638) (lf 8855364989270316662824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555800657) (lf 115461539381284) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023647) (lf 891794094777892884) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 1080981571400237142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100905906333) (lf 102266258800686) (lf 139100905906333) (lf 139100905906333)) (node (lf 15503777959) (lf 14965932088) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 103359462211620) (lf 3309867) (lf 3309867))) (node (node (lf 6715398561535624495238) (lf 963870381587218448) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328513094792527882) (lf 113262583201856) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753663541480) (lf 1004421477716131914) (lf 140753663541480) (lf 140753663541480)) (node (lf 3473751) (lf 1044928579018293290) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11476885643) (lf 117660831105040) (lf 8560262131081817030716) (lf 11476885643)) (node (lf 7583686701) (lf 119857237147676) (lf 7583686701) (lf 7583686701)) (node (lf 136904298930391) (lf 972854491702034444) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599019) (lf 765688909715030028) (lf 16980599019) (lf 16980599019))) (node (node (lf 1499287) (lf 12215148598) (lf 1044953868054364248) (lf 1499287)) (node (lf 1531963) (lf 6862972516317008347180) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 134155384815652) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 882786896194338836) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564833) (lf 783712100156669968) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151776) (lf 117659421818926) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1080992019110461608) (lf 909834889686761540) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3277113) (lf 108858899480612) (lf 3277113) (lf 3277113))) (node (node (lf 10920940896786378440740) (lf 1080969471201902608) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 120959836651660) (lf 9150593972437638709312) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846315731) (lf 127556167467088) (lf 16846315731) (lf 16846315731)) (node (lf 3514795) (lf 990889780731052082) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3342691) (lf 103359462211640) (lf 286725)) (node (lf 90068884478223274941366282) (lf 1080977167783411728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028197556295) (lf 117661569302606) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867123) (lf 14966161488) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559947) (lf 131952334995472) (lf 1044938474891575356) (lf 15944059559947)) (node (lf 7583834159) (lf 8043744272225569259548) (lf 7583834159) (lf 7583834159)) (node (lf 1794139) (lf 105013292859412) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 945832893065134092) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 1135007172595253302) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 9150368781461153497132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892581) (lf 1004410480183771174) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 8560181044298291658772) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826971) (lf 10469212176) (lf 1826971) (lf 1826971)) (node (lf 581699) (lf 8855401021365870575662) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 107758515519556) (lf 7315742795) (lf 7315742795)) (node (lf 3473723) (lf 120952453726244) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3309941) (lf 990900775847247928) (lf 1204363)) (node (lf 3020251173) (lf 1117015860944044048) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412305) (lf 131956025983066) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147495) (lf 1004423677678944344) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706443) (lf 864783491727163427) (lf 107759387934788) (lf 13892706443)) (node (lf 11289668611578869858322) (lf 9297933724652820332584) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810525) (lf 972858889748545556) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 909804095912099852) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550643867) (lf 1116998268757737507) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 9298023798844391161900) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 860285396771553322) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 846767993437601828) (lf 3293453) (lf 3293453))) (node (node (lf 1581217) (lf 1116985074618007568) (lf 1581217) (lf 1581217)) (node (lf 5839052807) (lf 9298023804341949300790) (lf 5839052807) (lf 5839052807)) (node (lf 13429788193594314358828) (lf 1098986069003329604) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3162439) (lf 972868784883171366) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 1044950569250865208) (lf 10000375941)) (node (lf 33538124849165) (lf 8855211860285916020764) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605092909203) (lf 9298167939321234718810) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926621122617) (lf 127558314983528) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14161191059) (lf 1008900885470511148) (lf 9003002008747719229510) (lf 14161191059)) (node (lf 16443220117) (lf 8855274917277769089064) (lf 16443220117) (lf 16443220117)) (node (lf 1135030266232520860) (lf 107758515421220) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 882786895388770324) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736230924) (lf 15033983072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399599773) (lf 6863008546213539004462) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047274567) (lf 1004411580500721714) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 103358120001572) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 927837185984806928) (lf 1368103) (lf 1368103)) (node (lf 7047094341) (lf 8043645209526441345082) (lf 7047094341) (lf 7047094341)) (node (lf 16040911023) (lf 108864469827654) (lf 16040911023) (lf 16040911023)) (node (lf 3539279) (lf 972870983906426922) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11275387012) (lf 107214061027344) (lf 882808888305942588) (lf 11275387012)) (node (lf 131403384971431) (lf 9150404801462079504412) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 105012756152332) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360920) (lf 76971182948364) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537312389) (lf 1008901984982138926) (lf 118754504278096) (lf 10537312389)) (node (lf 1107989974220161190) (lf 138549740404776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 106390194929471084095471648) (lf 122610042732580) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 990873288056438804) (lf 2105473) (lf 2105473))) (node (node (lf 270351) (lf 1117012562409111587) (lf 270351) (lf 270351)) (node (lf 516143) (lf 9297996778346138517550) (lf 516143) (lf 516143)) (node (lf 7584161833) (lf 7248535608) (lf 7584161833) (lf 7584161833)) (node (lf 3244337) (lf 1098981670956531748) (lf 3244337) (lf 3244337))) (node (node (lf 1384489) (lf 1135007169977434128) (lf 1384489) (lf 1384489)) (node (lf 15772377291) (lf 119859653066816) (lf 15772377291) (lf 15772377291)) (node (lf 17181843688) (lf 1044957722653294666) (lf 17181843688) (lf 17181843688)) (node (lf 3539291) (lf 1044928579286925354) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3244397) (lf 1098981670956531768) (lf 155659)) (node (lf 129204361732267) (lf 15033171984) (lf 129204361732267) (lf 129204361732267)) (node (lf 100949364644900102929432590) (lf 8043744299713359953998) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675407239156768882) (lf 972892974609006674) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 9887652997285959254020) (lf 878296495806578716) (lf 8117459212916736180292) (lf 9887652997285959254020)) (node (lf 7583670313) (lf 9298167905236374257692) (lf 7583670313) (lf 7583670313)) (node (lf 104576584825608357357961290) (lf 747678908379611156) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 76973062160396) (lf 2072701) (lf 2072701))) (node (node (lf 1777815) (lf 13087752250) (lf 1777815) (lf 1777815)) (node (lf 103916399648939) (lf 100067101294636) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 91265841102886) (lf 1876131) (lf 1876131)) (node (lf 9482761497348356702400) (lf 945837291111841812) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564815) (lf 1080949679992307728) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 9150593962542034059310) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 1004418178778546244) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 1044953867785797668) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3408249) (lf 111056043720760) (lf 1597587)) (node (lf 33538124898341) (lf 1135043453861691408) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965201) (lf 136354475212896) (lf 7583965201) (lf 7583965201)) (node (lf 7986667575) (lf 118760074477656) (lf 7986667575) (lf 7986667575))) (node (node (lf 927837190347636870) (lf 981891932425502760) (lf 972885278900027460) (lf 927837190347636870)) (node (lf 12550856883) (lf 7600842277067709333544) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057693) (lf 122605479493652) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 1044912086343876620) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 13826023502) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 123156845821996) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 1004410480452206634) (lf 7315693637) (lf 7315693637)) (node (lf 3227925) (lf 1044926379994693668) (lf 3227925) (lf 3227925))) (node (node (lf 303139) (lf 837764092583575568) (lf 303139) (lf 303139)) (node (lf 1035945575865442498) (lf 131953610063926) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584210991) (lf 1004413780866187334) (lf 7584210991) (lf 7584210991)) (node (lf 3424585) (lf 8560136018197622521894) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 118754504278072) (lf 4765048839)) (node (lf 103915460059277) (lf 7600842270470639566876) (lf 103915460059277) (lf 103915460059277)) (node (lf 1089990970752647314) (lf 105014769737770) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66527500640313) (lf 134148204101727) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161240211) (lf 1080971124496269356) (lf 990902974870585418) (lf 14161240211)) (node (lf 134153036513428) (lf 105564391079976) (lf 134153036513428) (lf 134153036513428)) (node (lf 778327) (lf 122608834625572) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1098959680723779604) (lf 2105567) (lf 2105567))) (node (node (lf 88521223348365) (lf 16107724912) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980123837) (lf 7896026214343152943150) (lf 16980123837) (lf 16980123837)) (node (lf 16577798375) (lf 972882534818578482) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 118753161838628) (lf 3326245) (lf 3326245))) (node (node (lf 100617059377319) (lf 1080959575597105168) (lf 100617059377319) (lf 100617059377319)) (node (lf 1477237858288402502) (lf 131953878499386) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 7584211053) (lf 1099000917913403462) (lf 7584211053) (lf 7584211053)) (node (lf 3195219) (lf 846770195682263082) (lf 3195219) (lf 3195219)))) (node (node (node (lf 5033517067) (lf 105564055535632) (lf 891816087560699964) (lf 5033517067)) (node (lf 1071961176664260774) (lf 9150422815860589019164) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061472918) (lf 891817738975625228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315186392) (lf 76973061996556) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1237015) (lf 1080971124630487086) (lf 1098999263142838352) (lf 1237015)) (node (lf 35737953558569) (lf 8855419032465845207080) (lf 35737953558569) (lf 35737953558569)) (node (lf 1013431976714764448) (lf 127556167467044) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658067521) (lf 7305757411287486660628) (lf 8658067521) (lf 8658067521))) (node (node (lf 778267) (lf 1117015865977405536) (lf 778267) (lf 778267)) (node (lf 1564847) (lf 8265006131814288850990) (lf 1564847) (lf 1564847)) (node (lf 132506789404841) (lf 103360469008444) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277107) (lf 972885277557686308) (lf 3277107) (lf 3277107))) (node (node (lf 3825541159) (lf 1116994970222805008) (lf 3825541159) (lf 3825541159)) (node (lf 14832722117) (lf 138551351017536) (lf 14832722117) (lf 14832722117)) (node (lf 7718199347) (lf 115455096930384) (lf 7718199347) (lf 7718199347)) (node (lf 3293533) (lf 846774591849726002) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 945863679390810168) (lf 1138821)) (node (lf 102816082649227) (lf 981902372551442448) (lf 102816082649227) (lf 102816082649227)) (node (lf 999912930287337614) (lf 9150593980134220103758) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114419) (lf 1044950569250971730) (lf 16712114419) (lf 16712114419))) (node (node (lf 11610988677) (lf 1008913529384468508) (lf 909834882237677636) (lf 11610988677)) (node (lf 4362412049) (lf 6715389554328785485864) (lf 4362412049) (lf 4362412049)) (node (lf 121510733439131) (lf 1004411578487455764) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 846753701128798220) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1777825) (lf 13087801408) (lf 1777825) (lf 1777825)) (node (lf 102816351084699) (lf 8855274919476792344620) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 972868785353195558) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 1098959680724140052) (lf 3252619) (lf 3252619))) (node (node (lf 4362346525) (lf 819747494782369808) (lf 4362346525) (lf 4362346525)) (node (lf 1459221259480481796) (lf 9298276001523035996206) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1126030764498567338) (lf 990899676537126980) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3522881) (lf 120953527566372) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 1098989367538040888) (lf 2483134469)) (node (lf 59927477723179) (lf 6862945485923151052828) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618214931) (lf 138555109113976) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130743) (lf 1098997064119607384) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 878297596391964716) (lf 1098986069003436100) (lf 1543675923)) (node (lf 16308986035) (lf 9297942731852075089960) (lf 16308986035) (lf 16308986035)) (node (lf 15101305051) (lf 105014769303588) (lf 15101305051) (lf 15101305051)) (node (lf 1139548161054572732) (lf 972854492574449676) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1286173) (lf 1080977171206242382) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 8855401020266358947884) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 990885382885965866) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 891806189405683748) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 963864884028997648) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 8855401025763917086774) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 945864779774967878) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 1044926379995037734) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 105564055560256) (lf 127550597431352) (lf 1630343)) (node (lf 103365704237196) (lf 8264925057125391384604) (lf 103365704237196) (lf 103365704237196)) (node (lf 65426780905495) (lf 115461539487826) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445145505848) (lf 666609716033650700) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243008891726479364) (lf 878307492130979886) (lf 8560262138778398425162) (lf 1243008891726479364)) (node (lf 31339772796951) (lf 9150449844055423057960) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827031) (lf 12818448420) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 9002776801278559600660) (lf 2056415) (lf 2056415))) (node (node (lf 121506572181645) (lf 981902379597906006) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 9297978763947629002798) (lf 12684992669) (lf 12684992669)) (node (lf 16040911015) (lf 107764957872184) (lf 16040911015) (lf 16040911015)) (node (lf 3506473) (lf 134148203675684) (lf 3506473) (lf 3506473))) (node (node (lf 127005875314855) (lf 864791188308672528) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829979607051) (lf 9298167921729048674362) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584194641) (lf 1004418179181199434) (lf 7584194641) (lf 7584194641)) (node (lf 3342675) (lf 891806190077001770) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13624254603) (lf 113262784528400) (lf 103361341423676) (lf 13624254603)) (node (lf 3154485289) (lf 8855301932278463594524) (lf 3154485289) (lf 3154485289)) (node (lf 66526963769431) (lf 945860934504169484) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615675) (lf 6936741460621285212172) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 1135014320159031342) (lf 1098993765584830546) (lf 5838921751)) (node (lf 1405158271937331240) (lf 9298239969427482083368) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 843877) (lf 14966161444) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 8560136008302017871892) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319067) (lf 1135043458626453624) (lf 1319067) (lf 1319067)) (node (lf 8657575993) (lf 113261375242286) (lf 8657575993) (lf 8657575993)) (node (lf 136904835899561) (lf 1098983325056270396) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424567) (lf 108857020432420) (lf 3424567) (lf 3424567))) (node (node (lf 7046766629) (lf 963875879145439248) (lf 7046766629) (lf 7046766629)) (node (lf 14765605060) (lf 8265123235300205346880) (lf 14765605060) (lf 14765605060)) (node (lf 16443662515) (lf 122610042732624) (lf 16443662515) (lf 16443662515)) (node (lf 3440993) (lf 9002902918560800620594) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 107759387836472) (lf 1138823)) (node (lf 8633859947400709554314) (lf 1008926169741606928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223439) (lf 123159664394326) (lf 6510223439) (lf 6510223439)) (node (lf 16980549861) (lf 1098993765584724050) (lf 16980549861) (lf 16980549861))) (node (node (lf 3154255887) (lf 783718697226534947) (lf 9002920942854914785348) (lf 3154255887)) (node (lf 11215908652483279650832) (lf 94569274638376) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 8191345281055680184474) (lf 122605479264276) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 7748515293456293724172) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107144219) (lf 1080969471201902627) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 7896071249239915102252) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 1044926379995160614) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 1044916484659019796) (lf 3318163) (lf 3318163))) (node (node (lf 6510092321) (lf 11274616848) (lf 6510092321) (lf 6510092321)) (node (lf 5839118407) (lf 9297996782744185028662) (lf 5839118407) (lf 5839118407)) (node (lf 110016824881924623630630956) (lf 107764958199876) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227973) (lf 846767993437749286) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 127550328799288) (lf 4630814725)) (node (lf 7315234853) (lf 9150341751067296202780) (lf 7315234853) (lf 7315234853)) (node (lf 12470512453668770955282) (lf 9298140915524447191126) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781943) (lf 122610311331932) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 927836092177694764) (lf 1044943972181082182) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 8264961092519480180776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103053766813) (lf 12818251812) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 9003056020057410568204) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569869) (lf 14362894422) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187741) (lf 8855446056262632734764) (lf 106115557187741) (lf 106115557187741)) (node (lf 134155989721284) (lf 1098983323848310826) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359007) (lf 1044928579017981988) (lf 3359007) (lf 3359007))) (node (node (lf 10773348923201055662114) (lf 1135001672419213328) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5973352519) (lf 9298239977124063477814) (lf 5973352519) (lf 5973352519)) (node (lf 16175194287) (lf 990900776048754758) (lf 16175194287) (lf 16175194287)) (node (lf 3359055) (lf 1098969576329019430) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 107213658325008) (lf 7453367414664683094076) (lf 13355901063)) (node (lf 7449468971) (lf 6863008536317934354460) (lf 7449468971) (lf 7449468971)) (node (lf 135804250415315) (lf 105012755988492) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283625) (lf 76969572335628) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 151734483853316) (lf 11677491246) (lf 115455969345616) (lf 151734483853316)) (node (lf 93696104730989123407757334) (lf 117659019165736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555735073) (lf 115455096930340) (lf 53332555735073) (lf 53332555735073)) (node (lf 2023615) (lf 909808493555810324) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615939732) (lf 1135024766928781398) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9298023808194401632412) (lf 7896044228741662457902) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266164902) (lf 118760074313784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 972880879511109668) (lf 3326251) (lf 3326251))) (node (node (lf 8486322024707362447522) (lf 981884780365135888) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519691862294538) (lf 8265069192104676802624) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140753663541480) (lf 990902975072010314) (lf 140753663541480) (lf 140753663541480)) (node (lf 3490135) (lf 93465736773674) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13624369291) (lf 119857706909712) (lf 972880880853516348) (lf 13624369291)) (node (lf 4362461225) (lf 123155772080156) (lf 4362461225) (lf 4362461225)) (node (lf 15101272279) (lf 990868890211549196) (lf 15101272279) (lf 15101272279)) (node (lf 16980599003) (lf 801717704855011340) (lf 16980599003) (lf 16980599003))) (node (node (lf 1761431) (lf 13087719478) (lf 1098997064119713880) (lf 1761431)) (node (lf 33539064487979) (lf 7084333445201925619756) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 860280998456541222) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 7969876226739257507860) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826977) (lf 819740897712504848) (lf 1826977) (lf 1826977)) (node (lf 1153027620231151776) (lf 123156980039726) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117020816129425576) (lf 909834883244310596) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309881) (lf 111056043720740) (lf 3309881) (lf 3309881))) (node (node (lf 15637749927) (lf 1116998268757737488) (lf 15637749927) (lf 15637749927)) (node (lf 14765555852) (lf 9298167925027583557696) (lf 14765555852) (lf 14765555852)) (node (lf 16846315699) (lf 127550328922192) (lf 16846315699) (lf 16846315699)) (node (lf 3539297) (lf 1098976173398556722) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 548869) (lf 3211625) (lf 972880879511109688) (lf 548869)) (node (lf 90068884532266470469812234) (lf 1117005965339246608) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028197556239) (lf 119860592590926) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867109) (lf 134148203995216) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15944059559941) (lf 131954482479120) (lf 9003056046445689634876) (lf 15944059559941)) (node (lf 7583686673) (lf 8265123215508996046876) (lf 7583686673) (lf 7583686673)) (node (lf 51133398278219) (lf 81370236092436) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 972854491232010252) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 1135014320695902262) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 9297942734051098345516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 909832139229970470) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 9002902902068126203924) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237135) (lf 963856087935844368) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 9298122879135705120814) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 122608700489796) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 127550328799268) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3342709) (lf 1044943972181000248) (lf 1335435)) (node (lf 4094009387) (lf 1135030259721961488) (lf 4094009387) (lf 4094009387)) (node (lf 62127843434513) (lf 136354072559706) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147479) (lf 1044953873624399960) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 864783498371137576) (lf 1098986069003206724) (lf 11745222791)) (node (lf 11289920815357227327522) (lf 6715398561528040243240) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725987057755) (lf 1004423673115541524) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245757) (lf 945832893065330700) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698127515) (lf 1116998268757762112) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026797) (lf 8265069181109560524844) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258181) (lf 105014769418282) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 91264834125860) (lf 3326221) (lf 3326221))) (node (node (lf 1843361) (lf 1134999473395925008) (lf 1843361) (lf 1843361)) (node (lf 98531217821735768159698950) (lf 8855364996966898057270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1099000917779185732) (lf 1957999) (lf 1957999)) (node (lf 3211591) (lf 990883183661088806) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 115455969345592) (lf 13221601413)) (node (lf 59927477723173) (lf 6715398554930970476572) (lf 59927477723173) (lf 59927477723173)) (node (lf 1089990970954113218) (lf 9150666044325327929434) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077785) (lf 1099005865245966440) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013723795) (lf 1080958476085461027) (lf 9003056051943247773766) (lf 12013723795)) (node (lf 12617924756) (lf 9150422822457658785832) (lf 12617924756) (lf 12617924756)) (node (lf 1826911) (lf 122608700391460) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 81369229459476) (lf 2105595) (lf 2105595))) (node (node (lf 86322065875085) (lf 16107044899) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021037) (lf 7084369475098456277038) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047274535) (lf 97862910869554) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 107756703383588) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120685952419553314) (lf 11677319184) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047159877) (lf 8265006138411358617658) (lf 7047159877) (lf 7047159877)) (node (lf 16040714415) (lf 108858899685446) (lf 16040714415) (lf 16040714415)) (node (lf 3293521) (lf 1098971775351849002) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1138699) (lf 100066497314832) (lf 891816085681651772) (lf 1138699)) (node (lf 131403384971407) (lf 7084387479601361141788) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571270) (lf 882810539720867852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315284712) (lf 972854491231846412) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1286293) (lf 1008913530592428078) (lf 1098997064119550032) (lf 1286293)) (node (lf 1107989974220161174) (lf 8265105207707556298792) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106390194929471083827036192) (lf 120959097602084) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067577) (lf 1044916484390191124) (lf 8658067577) (lf 8658067577))) (node (node (lf 778273) (lf 1135026963804553306) (lf 778273) (lf 778273)) (node (lf 1581247) (lf 7600923345159537033262) (lf 1581247) (lf 1581247)) (node (lf 8121032745) (lf 134153237332024) (lf 8121032745) (lf 8121032745)) (node (lf 3162419) (lf 891820483057057828) (lf 3162419) (lf 3162419))) (node (node (lf 2751782949) (lf 864793387331960848) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 123158187999296) (lf 14698504331) (lf 14698504331)) (node (lf 1990771) (lf 122609103372362) (lf 1990771) (lf 1990771)) (node (lf 3178845) (lf 1098971775352274986) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 286739) (lf 3309933) (lf 891820483057057848) (lf 286739)) (node (lf 102815948431499) (lf 16107044880) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717255) (lf 8265105228598277226574) (lf 131405532717255) (lf 131405532717255)) (node (lf 1675405039932162148) (lf 1004421478253002834) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10537246859) (lf 864780749122306076) (lf 8560181070686570725444) (lf 10537246859)) (node (lf 4362444817) (lf 9298239962830412316700) (lf 4362444817) (lf 4362444817)) (node (lf 104576584825608357357961242) (lf 882810540257738772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 1098955282677432332) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319061) (lf 1008913531397734458) (lf 1319061) (lf 1319061)) (node (lf 103916399648923) (lf 8264961094718503436332) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 122606687223846) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 990873288056635412) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627507527822) (lf 1134992876326060048) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 9298167915131978907694) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 972885278027612228) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 118754504278052) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 945866977925742648) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 6346436651858344083484) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 138553498501216) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130803) (lf 118754504335448) (lf 16712130803) (lf 16712130803))) (node (node (lf 5435957261) (lf 1080956277062172707) (lf 9002983993249698086980) (lf 5435957261)) (node (lf 12282388627) (lf 95668786282536) (lf 12282388627) (lf 12282388627)) (node (lf 1567320846489067610) (lf 1098959680724262932) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153060609606975708) (lf 76973062357004) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111115) (lf 963883583041880142) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 131952938975276) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 891817740988891178) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 93462246801444) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 864785690750451728) (lf 319523) (lf 319523)) (node (lf 963883583311200390) (lf 136351656640566) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449960527) (lf 108864469598278) (lf 7449960527) (lf 7449960527)) (node (lf 3457353) (lf 882796791798988838) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1171591) (lf 3473791) (lf 1098997064119550008) (lf 1171591)) (node (lf 12617883818) (lf 95667980976156) (lf 12617883818) (lf 12617883818)) (node (lf 8929206034056095482002) (lf 105015306608690) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943320) (lf 666609713080860684) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161436819) (lf 1135001675037114412) (lf 1044946171204337738) (lf 14161436819)) (node (lf 16376103060) (lf 7896071247040891846696) (lf 16376103060) (lf 16376103060)) (node (lf 778319) (lf 111063492804644) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 6936723450620822208532) (lf 2105535) (lf 2105535))) (node (node (lf 103914654638221) (lf 16643981347) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557073053) (lf 8043600166933097791534) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638257863) (lf 972875382422962226) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 120952453529636) (lf 3162407) (lf 3162407))) (node (node (lf 96218610196615) (lf 1116988373152940048) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477237858288402500) (lf 136351925076026) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 62129722695761) (lf 111063492853834) (lf 62129722695761) (lf 62129722695761)) (node (lf 3227987) (lf 882798990822244394) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9597722763) (lf 105557613084688) (lf 972880879511273532) (lf 9597722763)) (node (lf 1071961176664260750) (lf 105563585773596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 891789698409218060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968664) (lf 1098955282677268492) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 3691175955) (lf 1116988373152940067) (lf 127550597431376) (lf 3691175955)) (node (lf 66524816023607) (lf 8855446054063609479208) (lf 66524816023607) (lf 66524816023607)) (node (lf 9445746397716005191840) (lf 127550328922148) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034801) (lf 7453331363877431509012) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 1117024659922944112) (lf 188431) (lf 188431)) (node (lf 1581121) (lf 8855301942174068244526) (lf 1581121) (lf 1581121)) (node (lf 136904835915945) (lf 972882535489667132) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309875) (lf 1044942872669356068) (lf 3309875) (lf 3309875))) (node (node (lf 7046766631) (lf 1135009369000722448) (lf 7046766631) (lf 7046766631)) (node (lf 13624713357) (lf 8043744292016778559552) (lf 13624713357) (lf 13624713357)) (node (lf 16577896691) (lf 122609640030288) (lf 16577896691) (lf 16577896691)) (node (lf 3318163) (lf 882803388868755506) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 972885277557686328) (lf 1204357)) (node (lf 129205167055019) (lf 1008923970718318608) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998050958) (lf 9298167932724164952142) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549875) (lf 1044957723190165586) (lf 16980549875) (lf 16980549875))) (node (node (lf 11611119757) (lf 1080971123422527516) (lf 7969903274725300846660) (lf 11611119757)) (node (lf 7583834153) (lf 6862963506918730334248) (lf 7583834153) (lf 7583834153)) (node (lf 121510733373595) (lf 909808494965243924) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 8560136003903971360780) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 118757994446996) (lf 963875884313002048) (lf 118757994446996) (lf 118757994446996)) (node (lf 138001260109995) (lf 9150422824656682041388) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 1004421475300212774) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 9002956945263654748180) (lf 3260675) (lf 3260675))) (node (node (lf 6509830173) (lf 837761893560287248) (lf 6509830173) (lf 6509830173)) (node (lf 15369543813) (lf 7084387493895012302902) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930667) (lf 1044942878508122180) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 127550597431332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 115454224498744) (lf 4630618117)) (node (lf 59926403964941) (lf 7084306414808068325404) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470512453668972421186) (lf 8265123247394833252438) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880279) (lf 1099000919121363032) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 837764099630121004) (lf 909835981749305414) (lf 3422724115)) (node (lf 16308920467) (lf 6863008542915004121128) (lf 16308920467) (lf 16308920467)) (node (lf 139103322218715) (lf 122606955348004) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609204125884) (lf 9002983962463372509196) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 33537050976269) (lf 1080977173353726030) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 9150548925446248644652) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 1004423674591936554) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 93463857414180) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 1008900880973791248) (lf 1400995) (lf 1400995)) (node (lf 5436399685) (lf 8265123229802647207990) (lf 5436399685) (lf 5436399685)) (node (lf 16175194347) (lf 1004418178912763974) (lf 16175194347) (lf 16175194347)) (node (lf 3260747) (lf 91266713518118) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208351879) (lf 1597475) (lf 1099005860212703288) (lf 11208351879)) (node (lf 12617883788) (lf 8855220867485170778140) (lf 12617883788) (lf 12617883788)) (node (lf 103367511432038939215151126) (lf 122610042732607) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554793) (lf 666609717912698892) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 151734483853330) (lf 927848737299611694) (lf 1098989367538319434) (lf 151734483853330)) (node (lf 30239992635415) (lf 9298023796645367906344) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 6375997476) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 846758097833099284) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730829) (lf 1008923977362178134) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091053) (lf 7084387489496965791790) (lf 16980091053) (lf 16980091053)) (node (lf 16577781959) (lf 107758515421240) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 882808885621522468) (lf 3162411) (lf 3162411))) (node (node (lf 100617059360903) (lf 927841584031383568) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519692063694914) (lf 9298239979323086733370) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584161873) (lf 972888583004946506) (lf 7584161873) (lf 7584161873)) (node (lf 3359063) (lf 891806191956049962) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11476787339) (lf 1335312) (lf 1098981670956695612) (lf 11476787339)) (node (lf 4362461229) (lf 9150449837458353291292) (lf 4362461229) (lf 4362461229)) (node (lf 8120901719) (lf 945832893937762316) (lf 8120901719) (lf 8120901719)) (node (lf 8255135803) (lf 765688907835981836) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237139) (lf 864791194952532022) (lf 8560280160873489334360) (lf 1237139)) (node (lf 1405189058262908968) (lf 9298275998224501112872) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 876645) (lf 134153237332004) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 846758101054357524) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 756690501989793808) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 8265069182209072152622) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803241) (lf 891820484734795844) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178809) (lf 972886377069330468) (lf 3178809) (lf 3178809))) (node (node (lf 57728185999397) (lf 981890277923356688) (lf 57728185999397) (lf 57728185999397)) (node (lf 13557596300) (lf 8855419045659984740416) (lf 13557596300) (lf 13557596300)) (node (lf 16577880275) (lf 120952655151184) (lf 16577880275) (lf 16577880275)) (node (lf 3473761) (lf 9002920932959310135346) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 1098986069003108408) (lf 1204359)) (node (lf 8633913990596238000266) (lf 1080983764853276688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965263) (lf 131955757547606) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863588) (lf 1099000918718709842) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 783718705078321192) (lf 945863679390908484) (lf 5301739535)) (node (lf 11216124835161132335144) (lf 8264916056523206393896) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 9224371956933029675162) (lf 945837291984273428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 882782500026875916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107389979) (lf 1080969474624847936) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 8265006130714777223212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 105014501408806) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 9003056024455457079316) (lf 3326211) (lf 3326211))) (node (node (lf 1319069) (lf 963862685005709328) (lf 1319069) (lf 1319069)) (node (lf 6912860231) (lf 105565330604086) (lf 6912860231) (lf 6912860231)) (node (lf 13429734148749317144620) (lf 107759388057668) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260741) (lf 882796790993584166) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1155205) (lf 3391869) (lf 7248412728) (lf 1155205)) (node (lf 4094009357) (lf 9297915703657241051164) (lf 4094009357) (lf 4094009357)) (node (lf 102158438020456222074355730) (lf 8855446079352376918102) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577650871) (lf 1099000919389798492) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 11544059948) (lf 108858899562566) (lf 10134659219)) (node (lf 12685041813) (lf 8855256902879259574312) (lf 12685041813) (lf 12685041813)) (node (lf 16980386013) (lf 14965735460) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 1098955282677858316) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 14631067738) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107373) (lf 9150593961442522431532) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 105015306289202) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 93465736462372) (lf 3490079) (lf 3490079))) (node (node (lf 88255274378863047984037892) (lf 819750793317302288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094343) (lf 7600923351756606799930) (lf 7047094343) (lf 7047094343)) (node (lf 16040943823) (lf 1004423676470984774) (lf 16040943823) (lf 16040943823)) (node (lf 3440975) (lf 882798990016839722) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13356032135) (lf 94568939094032) (lf 882808886426894396) (lf 13356032135)) (node (lf 7449468967) (lf 7084369465202851627036) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 860278797688422412) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283609) (lf 846753699786424332) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537312403) (lf 13087653934) (lf 1098993765584617552) (lf 10537312403)) (node (lf 100617327796375) (lf 123156577386536) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471084095537232) (lf 122609640030244) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1958111) (lf 81369229623316) (lf 1958111) (lf 1958111))) (node (node (lf 8117414155484147122316) (lf 1008926174237950042) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 532543) (lf 8264979110216524578862) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 122610042732600) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 990895278289027108) (lf 3359023) (lf 3359023))) (node (node (lf 8486285992611741450374) (lf 1008906378532012048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698537163) (lf 8855365002464456196160) (lf 14698537163) (lf 14698537163)) (node (lf 16175186152) (lf 1004423676739420234) (lf 16175186152) (lf 16175186152)) (node (lf 3539287) (lf 1098971775352045610) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13624500363) (lf 119859854393360) (lf 9002983988851651575868) (lf 13624500363)) (node (lf 3154452497) (lf 131951865233436) (lf 3154452497) (lf 3154452497)) (node (lf 16711885015) (lf 1044912086343999500) (lf 16711885015) (lf 16711885015)) (node (lf 16980598971) (lf 9002812825677532119052) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 1008913531129298998) (lf 9003056064037875679324) (lf 12282159251)) (node (lf 32439015923739) (lf 95669054717996) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 860285396503117862) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 8560172037099036901396) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269911) (lf 837755296490422288) (lf 1269911) (lf 1269911)) (node (lf 140750441922720) (lf 131953073193006) (lf 140750441922720) (lf 140750441922720)) (node (lf 1117024664621465768) (lf 1004413780731969604) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3326265) (lf 972888576092618788) (lf 3326265) (lf 3326265))) (node (node (lf 15570641062) (lf 1135012667535654928) (lf 15570641062) (lf 15570641062)) (node (lf 1695823) (lf 9150666030031676768320) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 127558314950736) (lf 16309182643) (lf 16309182643)) (node (lf 3162467) (lf 9002983983354093436978) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p28312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xed61c683b487630e341d843ad871a0eb21d7c38d075d11361c8844c88cf1354233446989aa11a21bcc36706f113be26884eea3eb16ec88f44a389a6128a24fc4d3093d1276269849c8943134c25044ed89a213b2275c4d109d513c626884f0a3c70e348f151b9872246e28d4c1b7235144fe26a913ea2b70dac8ad47318fde1cc406c47dd8ff61f723bac8310ee947ce8f7860ea3e316f42ee51ef8f4220928f6c1a106f947ae0d2837ca3d3464c41251e780ae47840ef51e58ab2154433351e380be156c1da51e1814e028c01751df86d618d407d82e6a3bb132437b84e2a22304b488851db85160a344fd444b8722112a8ecc1950652475e08d81408e771e5c39d51d5a3aa264414889a2a3ab0a3c14d8aa08cff19fc18e44e78992139a1ccc0430731474e26a84d1090547462a8857ca39f16e42db851ea39b048401751cb8c9e47263fa882f906220ba8e3c6c90da21aba225c5ff0895471637d86b08897033c22551c3871e164c28f431f86d20c7a3aec58700d2140c10288050f161d728e0c19f02fe05728dfc0c5089946f68db91bb80a607828dcc4d309aa111a8dbc5590aaa1b8a154c1b3055146d61438b70a3670e44062844aa36319fc18f514d8df645328d7c391089546b607d82e8a3570e342a783b083bb06d42a881dc86f70d9c0d2834d06f50c861b48320a353164c03f821e84e30db413851a786ce06841bc51a5844e39ea101c1b100d2080a8d1c26d234317142e0851e86ff1c2c1bf519f8da21b1c336519d8dd21a828cdc0fd08d5466601b83958a5a0e523d0c7ef0f41465e05c80392282465689d80d8a3271fbc39851918f461cce3c587328d17143c288868aa243156c890518f8e1606a41be518d8dda0dda8c5c4c90dea10bc27248078a56201a8c4d1310e85461e33c86f90dc513ce38584f2a30b01b4102476790721d9a8c1c281052e270a279c4d1035213ca7b9cf730a6614bc85a4f739ee214ac7b95181a302429429890f2a30314ac29690a6889f033c22742db86c60b6a603c443180d45f626a810522cf00bc090818e8ebf21243af51658fe61cde42087368cf319ec33c851e83bf06d40ef5121836a44828b1c36706fd458608e8490882f135c0558416a2ab1e4c3fcc7fb0ff1454602280bf005d453e33b811f060d45362db86e2a09f134c1b486890dc505860d4837e82bf057c0ba8160a09714a40e0471d8b7a17820a6c521029a412c29c8f4d202e06b401e871d038645947a65043848e070a38ec74b0e3a1e840a6904b0a72405c1c18f4d007a14841ca466f8cfe1b8a335c66f0d9219aa406d16b0e8d1c6634a85a2829b41347a6814d22c6157c29e880d0e313fae281880b10721ffa406c58522991c660a6903100ea3a1c03f8fc50b0e453c0d6852122a21c568aa8746829b458c82791670a1a142c7a69161202e010c017871503ea053238ac5e90bd6410c0678fea829b3d340a68ee30072458c82781ad0a4207043a4871910461d1c38a880d22c2405c8be904ca2ff1a54308414d9e9a458c82791670a1a142c8b09017008600bc0618feb0bd61484826918122fe06b48ae8e87037a088c123814d200d46060fa8f4ca2bb06b401a915ca2ff1d1c3a487150e322034411917d8c221a5482483f307da3a1c81c903122f709248bcc5cf22ef16142cf51619e9a00f40d6852122e61e8438e874b22c145d60d6822d038545ce1c18394a2e3069408b516f833e045a0a6c1530131051e04c8147029a063a8b6c79d22d720a44065169829e02628b3c05520460efc81c5165847a41328b1c53b202e0f1481c516183ea07028afc719104618428aec2490385456e31f810705cd45260389148a2b30f148255157a0460edc81c47b38f6620e43cc51558e2a20348a5515383ca01928a8cf4d006a070a8a6d04d1e9a453c29c904b0a42141403383872072173c8a6859f225a0f6a8a7c23104923f140398e86a29b00a400e83ff08020ec4811514b8ba2167a8a4c06f228f043c084818ea28b14c401d8394a28702e406d51418a66070a89fc63f020e11aa89ec0db22771d24397c8130e5d44e632b865d0dc544de2dd85e0a26b16f413845e580e602622d2c4d109e5168632d86630dc513de2d284f70b41177e2ef86cb0bc944be2c285a2817f030405f818e882f171c20b426f86da09ba35bc4d70b8e106a35ac6b50d8e1ada003c007000244ba899c4d7082d44ae07c818e8eaf44ac3ab47a590721eca388c7110f4944c641c8756800b001400085870409201e34b85a28eff03f40c747218e421dfa3e8c7190fa11c4e38988068edb1c643b647a78e261e9a897c58507b51d463a8883b0ed144b63d9912b9072202a894c83b0ea109ae1b6826a8f731c743dc51279cc214e4735474f90721d3a3b5c38b07311d663b588290eb144963fb872b90321caa082c101020a00ba891c10301fe00ba07cc0f901ee00ba1bec36706f9448602f81e0a23f134c1ef8416a23b1e04424883ca23708f411d82251cf544667c782431ccd39be7cd82431cdd445e1148fcca22b175c2ea9054a2270f2483141bf835a06fa888c6cf0d8e083c190510d8d9e1b1c092831e91ab23b44918871050e2352476d10d11da0a0c44349c1850a0a6c4e0510f8baa175c842510d850a0a6c432510b8d9e1b34884c05700b6063a883c2850536273a882c19d06ed) (ReplayFast.packedGroup 6 0xfc04c52a38b8e4a8a175c26b030e0baa95cc591043d4ade33986a2a56b102c959c7c10fed4ac604b8158a55f1e048a752ad820e11b2955c0fd08d94aa614c8293154546b627191ad0d4146f637591bca54f478413852a587220e3c24e52a3815609c2950c12502b94a7e31682daa53b105c8d491faa52f0f9c09784a0a4830f7c94b47bfa4821efa3e2c73d0f894a6e07a862d22e94a66095818ea52f1b1c365929589424a4e0c09132908b21140a15291808a0262947c20b04dd4a361b087810e3e0c1c07682a305cd4a2e0c084a0a5130734136826b0db24a12943c1cd04e24a160c382e88eb7464c3ad52838ab6017c1d95281841247ee05591fa8e371c6c3ad527f8082460c017527da35a138a93dc593226549e607d8116a4ef04c418f5269841e49a293ac7d90fe949ce383871ca4e31bec38e526f8fae49b63f884e6a4d703f42375269857200ba926c11b2499499e0908123005d4936197924ca4cb1b2436886b2a4c718dc37145f98bf21b8a930c1a124bf1c241be525d8e261d1292dc7930ff2139a92cc11b0652050a92bc7f50f5a0f3292ac19324a616ce19785b2a4a712b437584e4a4a31bfc8f5524f8da60c82926c6750611492e29d876a8eff13543bf51a38e0e468a924c7090bc5491e411878ea48b1ebc3fb524381ca037c0174803900649063ec8458a41f026c0b5920ea47f09ac13885c1043d48f63a687a28b2b08342ca523ba2460ba291cc0a1081948de34484a28c5711cc1ce862d01ea11622d9c67502360d8425686eb032e13243f887f30f021cdc4118309060e05040a186a30d42441403485870bd602dc2cf880b22621d9c3ff8205055218ac2d98800a46b03ec17352098b564822919c20904dd48c609884a0a45f0fac1fb48458e762112916c2491ced124608f8490a4570884128522984020942913c05303bd48962d385e0a37b46f427252238aa2077a910c4bf09e1468e0d191a2a43f049c250521d823a12ac90dc6730921486629792178492457490ac80d0b4502061f18080a4270f7c20b521182621a24250520f86120804137520da2ca050a905d15509c9482604f840aa40f14dc2be52058b56480e1ce840ca4030e741e651ffa30601928fec5bd04dd47ee2e3826ea3cf15448dd51dd8a72153c2be51db8fa21e7a8dec6a3235b208c3f941a986ce06a28d1c4c109e1465e3d0873ea31b20043f851858342458a8c1c04f00a2063a8bfc1a522c545d60b98804a2d316ec2ed48298ce620a28b0c6eb095a138a8a6c5bd04d945063c487fc8eab1fe43aa51058d4214ac3514147808a051a3aec1b10eb9412e1b591ac90a70db48d14851836a46f2427c1b523cd2136295917e8e3314ac38c48498512476a420c67b229920fe14c918290770d7c8c64839835a465a1cac383072916262c4918490631c242f04829899645820b0c70702c1206601c91408ff714cc8ba47ef835a412a3f1c03f22d10a960d982a4837706b40dd42078362081a102c1b10409139626484e485bb0d8c16e41cb835e072a0e3c1af038d07260d781c887b70e1c1ed430586c20c12130c36504c107060d681c0837b06b40de41c3835a070a155c1b305550a9e0d982a68f2f0d7c882437786be0dda21dc38908750e9e1c283a6886f0e2421b443f871210fa21cc3890871124626584908817133c205448d8996123239ec7970e791e563cb87948f131e5c3c441738ff605ca39cc7fb0e711f0e3fd87c28f631fec3f1478b8ff61ec2008c78b00211d363c5874c8e4f1e2c39347718f161dc238dc7ef0e351fb63f787ec8f8f1fbc3e347258fde1c923e9c7ef0fa5205e40c88168f8320643e047af90321eba3b0c8190ec11f6641887d88f5b20c43d64823908220fa3c1c8410f05200642488008e3f212438f47e190921f823ebc8490fad1ef642487bc8f0321243c0477390921dca409c81310451fae40987ea8ef7204c3bd47e990521fa23dac8290f691d9641487648e4720a4391477990761de23b1c83b0ec51ffe41c87fe8e1f20e438747cb90721f2a362c84f0d89212e42986c4908f212c362480590a21b12401c84d0d89200642386c48a07200428147ff8ffe140a3a0c8050a051cfe401850282e71cfc0b9473d8e8205ca38fc73d02e5004638f80108e371c6c00847178e2e0042387c70f0021410e0d6852b20850c2e1b0830a86070d84181430786c20c1a184c3610611123e265848e88af133422b4459899a1162204c4cf08111036267840c87b30e1c1ec43dd870e0f721ebc38707ad10f61c4843c89c7132427144df8992137a270c4c909c119fe0ce91dc87330da433f437f87160e620d4c1a906fd46ee0da91baa33713548cd51c3836e470a8d8c369236146fe1c891bea3f314e47b8518b8336462a227c5ff089d45161c19144a2bb14bc8ae514f86c2453a89ac36d226947de29c876a84db0db4136427386da09ca20dc4d7083508660db8218843b06dc10e421b836e086a24dc4d309350fae1c783ea882b135c20a441389ae104a20cc4d708310b961b582e485d30dac17442eb86d60baa223c391088d0c8e1b48322863b0da418e431b86d20c6a0f0c1b503c1078e0da81e2843f06dc10f4449872211220edc1b503b50ece1c683b288df1354237446d89aa11b2235c4d508d50b8e1b582e285cf0dac17342bd83720af2110c1b70441)) (q (ReplayFast.packedGroup 6 0x34f66d182c1049d34e600081e706d60db41b3932f1a52089412d89a915262bf457c829b160615dc58282ef1aa91fee67e93190a2e0afc3fd8c671aaa35a46e78d29045a373c6948d691a72373c1274d3980020db41b3825b06e22bf23fdc001007a1fec413874d03ce07023fdc03d00021fec6d78c648ff70afc98c85090a2e144416182a31a7219046e78d3d0ff6349c32581131a651fee3fd8d530c96044c6b747fb807a34bc3fd4d3d807a00047238d671aea34f40f4822d03821d1c3b285790b960dc412d829e9b9f0da41b68d189a7300f40008d391b5f07a46d4cd2f038134e698c85e70546183c6b34d318c92183a67eccfd007a00040f587ef1a5f4d2c3a54cfd98ce00040f58cfd0fde06f401c8223191e4cbc15f933099fb1d143898d9d0ba200042a381eb0abe071437086cf06ce15a467e8da3058235a46aa85dd03fe0dc45694cfd8c923552664c249037d1c662c387188e2b01ac24383dc8003000469c41dd804a0af2000ccc903ba000467e8de11b52342c11e87151a62161c1df8d2e9a6307742e78cc90a52380238acde11b52342c69885870e2936a666481dd0a52000467e8dcf1b5e36a42e785851c02088c1188c5f1a5d38060de8dfb901a167a6e7c1dd077e33240008dcf0b0a1c54111823118be34c238ac1dd199214a438a81bc9bc307740fa8cc89b8b07d40df4d398002077467e8dc5077e38020eeccc903ba000498781e51a7239042978de1037a1d1c8b5859f0baa37ea69cc1dd00023324111822518be34e26f0c5870b0a34e46858de0999f0fc46674ced84f20a3c5b74cc983ba33b40008cfd19920efc66a535d8a6e1daa9adc0b901b107761b5800106da07f40ee533b8d364cea6b3cd67058634fa9acc51704414d5e33085789c3702e41b4836b267e0af42fa8e1aa6ab02dc05c8cb9267e336a62fc36906d60db410d8c5f04314d4e549828315314d463898568a66334a41168d68a6330da41b580c30579497614d91b3850e2da25d7c2ed175d358624984469a4717cc8d94d1fa4ba15a268cc0730441344e034808a9a23143c0f14d0b86d20db4683c59300fe0882681d31b109934063a181bc99ff1f7422c4cfd86d60db4659c55b00be078a645cc8b196638cc3248e26996719343258e46991735746b086471acd317e287801d03c500066598d1f0a5e4cc468080010f4a202c67e85a28003344c6818cb31a4600d462f8d1f2662060c68586d707de128468380011a3233fc64583dd090e34448df850906fd348e68f8d131a0632cc6918c5f07de341c680933b19fb4c641188cfca67714bc0e1880d225d34066858d1919fe322c34a8d009a474cc4659852f1a16346467f8c8b049245743a3916b0b461c64680c69b1a020b146914d0b9a164cec6598d131a060fb41f98d1f1a0e317c2979331006a4574035934f8e861d2c3a387a50e4a45ac1ed808b084e167a689cd0b19fe322c1e181131a254d1e0359346a69b116c9a2c055076533fe67f8cb30072465499d8cb300724d140e1534b8f4245ca9a4d19503854d1e3a587250119182e3a488130c154cee659933b2633088c659932f26314d162978d1ea68717cc30f4cff817202dc688933f19fd4d0601c80d8a67f0da41b5933d819e17fc15e5229810648a299dc22519f94ce602491f6a663161c9988cfc8eb3000400182070eb20aaa997c36906da4cba99bc5eb016e1cc417791e88e630aa4398876ea3d303648f4860ea66b148c8a5533380d20232998c36906da160c2c2822100fe341a391c7230e8d4cbe0398218a6571d14389874722d614a411e85d126554cb62e881bd0e8e1d148b587132657167c994c4fb0ad14c9e01c932581b244ec0e0532388b646ca990c5ed017a10ea98fc04124954c760e1860f2637204c3a453199a3e092462f531780921daa98ac53b06fd4c4e29c837ea62317cc8df530f86d60db4986c05303b54c2e1b0867510014ac60bc81812561111628883b108894c260db81b504d91116222846ea60f1c248bf45fd8e0215dc2ee45f98bfa17e2351c6750d454c1615b80d10be60b2a947c02f23c24a3a981c03903754c061378271041a074428f52ff834e03f427786c908d94bf638385a4a56b05fc25147db8d921b642ee47c18336027c95a84e68d77027c3ed87d70f821fc420686bb25dd4bee0d28378a5f304c4344849ea35b1bac8d652f78e0619a297ac1a724431bf491052f3823619d418352f18dee4bbe0cd842b09cd4bb631680f505b94bae19b832f16294ba62568142a5cf04a410f52e5895a2b92971c70522c54b86967802ea247448c01782af05cd454603981b722a14b7e2558c2e94f310a420e8a78a5bb065c08e84a9241b48342714b9b8ac22e6a96dc243047a39aa96cc243047a3972746ce8d04763d4a96bcf9704763aea96ad2d520aa192c88152d58c8e193482c5119848208e47cb5069a0d241841dd907a9d6b446411e823b1d694b4e083846ea5a3189c32952cf819a03240c752cd8aca0f32965c6cb22c54b261a591a6a58f04941a08158a58b0da4092818e983304941904a07940e10842168c18940f28a420f8a06a5871b1c2f0527b843a16fc93d52c18b8e02ac20c4081814a020294fc0f5253d4afe3c1878e892319dc2484c158b0228942108c148b0310ac20e8a068aff15fc2828580a57b029c0eb8270a577) (ReplayFast.packedGroup 6 0x1a4c21a47b98b0a38c238ac3bf1be910d626884d509a61c5471b84351c3d1c5606a86d50d9a134c3238e0f090e1abc6558e308d2719048e9454381aa150c348cdbf1bb5150e1e093691b59150626a84d70a8e151468491e31b59122e3e2840a801f121c1c387150f6e1ee43e8873f001e10f2078c4870bd214941c387150f6e1ee440987d10e7e182421b843d0a82150c2a286910d2603c44014489891612248ba447589aa135c68b91e31b7510d62438c2308ea306a008cd9b002200d467540119c7e4d2c70985e901aa346c2928ddf00d60e1c36684d50db6134c71e85851b7e199471286471842309c4a7843508a61d046e180109b7f1b3436d87189a37135426b85470a8a346c8f18dbe9b87385c6df4d9b81aa370c98f8d9a9c2f012c26a84d7075d370e9a78ca7193232846e18cad0a46161438a87a51016452a6ffc035038537960fb87ee9b8708ec6444d9b81060fea6c4d1c90ca935ce29891f322e503566ff80d51bca134426b8d731b1230226b9c6df0d9a176c6ff80d51bca35cc6c4c40126d2370a6b9c4d70852302a655c695185132062c2848707ad304626a84d3089246e400b85090ed51c6633391d2896708dc38c40d589aa134c06a8e1709ae12cc1f58025089112ce06a8e170a2e46e206ac0d5190239141f78d9b0a5a12cc65580b90076333c8b94a8389a2134c5418c29095230ba53cc4d309ae1cb603f859307d5035606a8cab096730440898e2a81ab391401980b901a635cc6c48d9b262a035439687e907da392c04186df0d9a05f40c284d71c76056c34a84b31bfe176c53c4d89806602e41c49191233135ce26884d3026a04e409b8e3b1ae6362472593658d5a13126c4c1391c7600cc05c8d889c574d947154d8987da36246cd536b807636229b4c4d509ae4cc29b2c45326c94d9e26a84d3089d4d966e1936389aa134c26b83ad075e143c00e83eaa6c300f469c41d585ce0ba415881d50a3d304636f86cd1bfe176c6089360a323464406a536189a2135426b8c0f083e30fa608c42909aa135c20e8c10a6bf11dc23c8c1ca6ab096c0e4534b89aa134c9a5534f8be646e29a5c0c50891113e1c8844ea66301541d75329950629ee2538a7aa6331a240988320a5a716146bac52d1ae946c60da81fea32b0d0c8d851298e0219b2337c6fb0cdd391e02681c89c83092440c4e1ba2ba37860358585269d373e34a8daf89ee20446d4c74d22b91676994859c9a7f094412b833f044134f6035808a9a4b01ac2c283da98db31b40df4cfd849220e265ad19522b9323e36886c90eb3187435847518c7e4b4a107c20f025a0c6a155c0bd05561d440e142078eb213e40de874322621d9c1034759854e1d643b68749037531d60f381be98db44a43a242a5890a0f72103c2a7054a13fc006820698cb1d2c3d08c63807a317629a917289fb14d467e44f586ee330432941c78ff601b40008d3d09fa35046338c8f1ac600e405b8d2918c613d412d81c68ea31d9c3a144f5800207a46aa41c798ba1d0c0e084f909ea0aa43a881c698bb1d3c3b38c5c98c701b46a0800105a63552630ccb51a51316e0c4817b022d13f669e87fb00da00040c4817b007a14d46928c6318b602dc69f8c6118ca0b4c0f481c10e861d3c3b382a909fa179c2f681cb18ea012c0268c6d022e0da41b6845b076646bc2878025044134fe632800106d60db4169825b1695349e90a81c09a4b34fc6b18d2519ce349c000836b06da0d9c1698b4b173e09dc5864ce78a6a00f46734d63849a4cba69fcd691ac614d401e80011b5e34fa6b1c00106d60db412d8b4b05a6358a6b3c0bd1acd365e29a803d038535a61188cdb8a6a00f466d4d678bda10f269ec06d058d34be9978d2899ef0b4c17b4ce78446336e69781c299ab161c2d14cc18f2a20da3b8c2ab0ee21d0265ac25b00011fee03687fb19791c6e298803b0e361e8c8b9471b816e1c6a5cec5070a2e187a52ec36906d60d9c5cb8b9d066a2972398c0b700761cc2642c54f269931760e384fd05511fee66a8cb900020b4c37086cf06d633c42f085d5175901b63fd8d69198631740368cf705860b046428cbd1982359c66d8cb5197a00041b6836704b60dc45b44cdb80760da41b3932f1b9e088c678858306e245cc3d1879d0e6645ac06d85a3065e2f02036c7fb198635a462e806d2632321401d836906d60af40598d88999f1e8c38dc73301b101b667885171b9e32d499f8cdb0bd200042c3806d001a4d5464282bf19821a5c11a8611103a44c412d820480db145c6e78cb50b0e4cfc66d85e900da321415f8cc10d2e08d4308882122d6201a036d33f19b617a469e88250c221a3428b82b70a3606e41b483670d2e1a546608ce702ae0d741118091007e00046e78cb504b600ec1c181af005e012c667806d0e361622407cd3d101e168a6c9c74f0391362606c872f0f3e45126b4c7fb198614b467847fb8ff614d42978d9c8ff735a43fd4d838b0e167a67ec03d19fa07026b4ccfd1ad135d68b9916d0b3d35a601e8da89acf02cc70d4d3d8f42451269ccd2f037d33f60f380008ff71fec67e8d9718ce323c69c82231a7a34a46e78d9d0b0600040f38e011aa717546c14d3d8002079c01c933f1b1234e411181bf0e92204c3a591930e861f2c89880b9035e080412d85891af634f42f491430c2210f425583f11b25))) (q (q (ReplayFast.packedGroup 6 0x874133803f0dc21b7c16782c9018600bc028814690a314dc7cb48178fee205c2ec47578a0e157c9748851048208ac11f8f3100e6087413281ff0eae3d6a428c5d10d9647ac2af8b211eca4c3c7a2885103fe014c28286d30d96187496f8b432586078c19a826518322912428c6cb23d62c849878f450da61b7c55081ef1e46214496fc5070d96187496182ad25bd4c3e2af81f9154207fc30d8b4105de2c440e6930193724bfe1418b029ecb174436591eb1642157c36986d90d62199c5a18b411eca0dc434b8f549ecb3d943248f44a5d31b2c8f5855f0a0e4ba47b1823f1ea6089c0fc83711e7e01cc10e826503fe48c456952e98d9647ac7b18f5306e22c84918c5d71f1147561dd8f709eb309942e44f5780aa0ec23abc5070eae3d5c11f83f307de47523abc5d70a0a2a840f78f250eae48c49138f3104b2161c99a880b226206c47ac83ef1eaf0f147ab423fa5d2090411f8e6ca5d3397c1218f62a463141c28292e8a3ab1b4c36586b31ebe3d8c2e8822b1e6201cc682821d04ca3c940f791d515ea28ec255923115d94bce06d800d01191d5e7b18e5f244e09641328f310b0e38fc3ab9334a5d70a5459052c396862c54961832b23da2c82974c26503be007410e52df8da60c7418f826500f6087296ec979135a0cbc4de52db9f1209047ad52d783de3c9a3acc6d30d961d62961ca4525d62d0a8ead1d523da2b4c4cc8293153138062978e00855717b41554cb5806a32d2947d309251d4ab68d09300a5331b4c961475d846e1d72698c5251a6145ee297917a8c1314ac3045259807645ca929c1f526551aee21086ba8f8310943e05205a5b64b5a860c19725d1214698788509c8b43047224dbf832e36fa664c0351991478e01c81c08cdf0da43374e41835a39028ccc03722e545e62919178a32312a496f514b883e481271fc2371c7d38de0fe8e369bb71c248b141038206376a89ec47d25fd44ee19792f28b13065c9294383870646620d8c1b10b1105861b38160903306b440c47978dee1e5a1bdc6ff06f5431e1df83c51ecd430613f82791135392e725827704fa226a725c8a704ea22ea722c85b04ea217a71fc0690b0e081271ec3e3014a1052349c527007a1a4a71dc63f255938de29b866123a138c62a5854d0dc538ae0d6870f0e8606ea67bc1e919ed0b6e31482da9c4b082498c4e1f80e601bc1374e1789ca4acc20646018db21b4c30091ce9c27144c28585789c1f01741d74c1382fe05dc0ad4445803e04042224a039bd6280c210842d1825280e6f58a03083e288a702c58b07d537ae2158429083a28126f3c5530761377e02c818e9bb7074c1744dd587760f147ba4dc99b920eec1db90f09b93431c1e290c09b8b02dc6554dc38a8e072227ec4fd037a34a41188d9c9b7f12a42714dad8fd21f3a6cdc5bf0a3d34ee25a83df1a6f4904278817502f2128468dc6d32265345e04f84270b561032684c5f50c3d3416039821e99d71b2c36986ae99cb134c94c4cdf8e0a45fa66cc1970281334e0cb81429673065492c47158bd60aa223ac47507822ce438a8474999b114c9904cb7817202dc6a54cad827232ae01c913d0381329e1df8d86984f02e49934b3996724c546138cc70a52329c01c934f1b1a02e49924ca78abe044c0084c57a65229f2613cb39184e07dc98a8cc698931bc496e4c2783ea32fa59cc3bb08e9200e89d934088eb4da46d993690abe03c41e484751af11a460a9929088eb1a4423a4727a636070238cd16b0b351a4e0fb81c08d231b3436d93150e31168e039821c8a830f041dd8d9089671a44547400f801e1504644400f8d26150400780d50dbe1b34268880319d612cc67285db19b2173c26d8c2a8967035453c8cb7100633ac2598c27198d12ce2c3823700d2148c1c18037096633ec9a58cdf23321e643d1879d0f961c9c8b582c3011a168c65d84ab1acd200e1f68cc702260f1c67246098d2a1822259c383096645b48cc469381aa1a4c00747c58bd2183a349ccad26c637241e081131c611a4662484a9189515060078a790106094436f86cd0bba035464c874722d61d2c392823b006a14a42a086931a761a44689469389a2134c2e8914b09ee2cf459c8587094e34da2a0c6df0d9a177406a83ed01e2315a007c0d5001e00444018035047632643a587250a82379c035808b0d2302bc702454181aa14a401a823b19321d1438981f50ba21f142a086931bd615a432386908f8b161403587c4993300d4294823b1b89315e6c385d71821309e98f8dbe982302bc507496597920a1c5ab4803900633d2153c767054d200e121880319a5253e200880b0f4a3492401c0d50a4633648bc880b0f4a3494200936919991f1626884d30e961d1c392916b011a168c3dcc1350d1a1312349d34b1baa1d2c3d080410d26492c6bf469387124662332c529037d10d61698d0481e30eec1e293691b65004621a80d4801f03546cd8011194e326400780f10776324a2a1c543184d003e658800f01a9150e61684a91501003e2928c11194217a42a18c950a8a003a2a1c4d509ae0eb429f800f801e16146564435993a0efc078d369192900466cd80110a8610d46df934b01aa1b3436d866501e24d2c349848707824da46db469389a213542698c4308e630ea078c4c709a6315c71b8e0f090e25943dc80f0886b00446cd85432696) (ReplayFast.packedGroup 6 0x14147ab8203091614e40fe839f006a33243a1874b0e9e1e841d081c90eae171c9e783951f5d0e863ab85c7279e0e54844439f8eae171c9e7872904b217641d0839f278239c22ecc7570b8e4f3c750448b840614840ff85d10eae171c9e7825903ca09947ed872b1d59080e28287570b8e3d5c9e781e50a42169c101855f0a6e15d40fe932b0dde176440a87ad103634043ab85c70e5209640e4848a903740a4864864b0799122e3ab85c7279e3eda101c203072614ec24545019b261d0a245c7570b8e4f3c36585a70db2199c99586ef0ac24b542ec83cf0f16206a101c521040607fa0e4c3a1073e0722101c7570b8e4f3c394825903ca169c02981cd04ca379c9e587d7006a06fc24582030e85122e7f28fd307763f5a101d131006a06fc3a5872506c6133c0d681b100d2080c9998d13040a046c0c9809f0a02122c07780f30e1d1f5e75d93951d3d1cae66491891c7d1ca658c829b136102c697580b084d310ac37893cc800b161c2cf880b102244c43a68005037d02c62858147264202c43948ced047208f411280610fae171c1349399141d1ca60588ced0b8e051c112823d04724c842858291052627c420f80610fae09a601f86e10dbe41d47ee807304ce1f8c89540b18106169c36c8269164226e414181991606171c594809f084202c4394872b0f7a1fdc206839b073a2cd407e846d08e211f49788b3c84d34c840a386d90eae171c0308de7265209a23ebc03f00e2473495d42698eae171c9e78259007e020c0f285210d964f2c13481ff0abe14e42ba932b0dde45f43eb82ef20264dcc01e8c6c8faf18a44d78b19013e4f3458f85a508e211f458e80f50fad4f360cd847909ce449689280b0a6e73e8c8108e478a92391a8bec179033e4dca134d3cb03fa44543ab826904ca01842e393cf04b200fc0f2850b0a421b849c081bd26561d0c2b082ef226242f47ed8b19073a4f3458e92bb033e45f29e9c537059d4f460739290a79f10b420f89b0a79b06c40338075040a161c86853cb96120a6c4d553c98672086a9e3c7630e8a06fa9e2c195066a20ea9e1d39126de2a829e0c1c91a031d3c68053bf883e3aba689c0351a261c8e39181bea76f337c2bf539f807206fa9cac3bb1d454de611c9375847a08ec74c4145895a16248b28144a6434724975c6cb22fd47e62bf853c95274b7c5498aa1137209fc58151c99092472455092eb13713dee1d880a704d5051e365917f028d3cd619c821e828f4c840a393b71cda33b42e3826503fe4ba49ca8f35076e4ea279ac55f1ef647e2799c0cb0595051e0a39321276e00fc28586e10dbe33b42e3939f0a7207f4974923f26ea4de40c782671e663cd41db939ca77b30c45f482ef17594eee148829313e54e8e148829313f94e7e67681ff04ca4e8c02985c70a0e14149cf83b1077e3cd29dcc30d05952afe56982ef157d4ede99086cb276b45fc4244f2d83f207b479653b3972209e451453b1934a0a4c57953af894a0ff29d0c9a31336449e21189a099db33b4148829304f6270a88ad115207e174481e405b80b60782736d3a11cd93dee12191269e673ccc7b84f359e6a08ac7bd414980e205229d6c15707e94eae9d58f70a3ab4e5490283bb23aa4eae1218e60a72b398c1218f7aa5bf4e54149827b051a264a424d2df10920a441498998a7533e241218e649e6708ac7995391a7220a4413d828d15554e8e9d18f96a7234e44569827715654e9e02f81dea74b3e3c1158f389cdb3cfc1148e6ca74708ac79e537781464dda9d0c2430456396a9cfcf89273a090c13285a31cc94e767c4822b1e6d4e6e1bb8cc10ca94e66147842117bd4e5e0ab8098a47f060491f826aa72b4e544d1827513994e5613c828b15654e4e02e8463076533b667689fb04ee27329c8c28904ea2dba96fd2df1092268a9c6c5d121493c7678e938ca71f438c2e890e49e3b175c2ea8f1ca71b3c4c2e88f10a6434c845975385858214f2733c0af1ccd47567cb91d51ef505260a4809895272a4c1408299135145b68b68394952726441438a92a4634e149188f96a7130ee47ba525b833a496a9c3c7910eea4bb2990c6cb22fe1b648e4938126424e1c0fe938926554e2e23e92aaa7132c6c14d82ef209626aa9c3cf530baa3d2a3ebc39d240211643eb87aaa6434e04995856126414e162ea85d11f0d4e0e7a985d11ea14e0636586d90c3615d43335245a48a139a990d3211f2d48fe188807b247d4dfe188821ea6fb1e541bb537b833a36229bcc18701f24dde039826aa6eb05e40a793738bca09aa9b8c39d08b14aa695489baa6df4dbc142829715254dbe54c828115f94db60ce847924b54d8e8bf8b20a69726cc14d8b1aa2ab19fc8aa8796a4b71bdc92d8796a6572c8c987c29b13754b0e81f864921e52c961438b0490a3009404c47578eae0a1c14289ae8eaf2bf414d89a8828f142c283875710a22c94120822b047e3d847988537028d2c963ab8851165e1b2c8f586d30baa4b0c99085370d624c3c59283711e95362623c8d8909cd4c3e29b85d5261d4ca60e6904aa64b18a432a53218baa3e1a987c6971f15465e8cb9144a5d301548d552df851e0a2c56952c38baa3d6a8e4d1c9135e0a5c4c851c985320a6c54c4f65a392139a522c125063d21463ab850b0a0e1b2c7b1885123d63d4c1b88b1b044e08fc79f814780e6)) (q (ReplayFast.packedGroup 6 0x1b2c71893eb0a0e1722689cbe3173e1efc5ed4ced8dc21b4c36f86cb28252f7e01f8064924701c4037818e82cb059497586cb124616f49da4b35808e0262574c9a1083a266a502c0590761248e0b286cb22fe09d2438c627073a2cd422c47df8b1a08722e2caf108e62ba2198c07b031d0596a0492eb17be0a441478a290db21b2c8bf8ced2652278431482ef0de6171c50287df0162248c43891a10b8a1b4c2d393eb06624f8450c83ad08ee0e740b29027078a0dfc8074bdf8d9645fc9758bdf27461b64a048ced0526171c4f887df0b8a02c49f593e1083e1584a0a4bdf8fbe1b64a0492eb0d9645fc676932917fe344c4fd8ced0b8e2f7c04f85c50b4e1b649f08421277e2fc23efc0b125d65024365917f124633b443891a10db24ca42e386d30fbe0a3c1488a2913c228148ea82ef16520cc61988327131a29144f547dfa5d64df43ef541593ea0eb41ce90bca6fb1b2c8bf93ba8fbf1b2c8bf940917d105963df93df02ca4df43ef5413a36e078aa08c5b90b761b649f0540f888211baa06c23d1f99502e03081e303fd502697586cb22fe16f4a048b69051e271a090c19f01ce057403180610242048c01781b9058d5026975827904ee27caa03c55f0bbd46561569195280b05fc173540383020c8a87cc64921f1447688e86a2a5ff4bfc4e7828f16e14bfe13c827713f94b6625692ff218147565fc828f14451f5e8ea823b0fad395e11e823b1cad4b0e1158f309d1b4b6474652b38da61b2c3584a4586821dc615a8a448ce319c43b8492392462214147891e92470a44149886c90e321c4491828f110d21c6148829310e10bae0db81b503720baa146c28d258548e620e839d09ce4acc91c540188564b529a5c0a1083a1efa67fc62919fe4f2a71fc57d0bbd37266e48e3ea5d74bac9a553ff95f20a0c4d553fd83361094273534ba6964fe29fdc28311694fe658d8aff050626ca9fbcde708dd49de15a9276a7eb2c1459153f382ea0df29f8c12506820ab418f53ef836a06e417253eda61619d4197883d0d414fae2a585789b37170c6cd53e9850e2bea936c28713591ae604f839d0d76103422c87bd0d7249b29f3c6cb27cb069c2d2534b8b7a4d2c59753e38c2a4bda8b3c0f922cd4f867ab938aa7bf03d49b853dd898a0fea9edc56127954d2e975934aa7931b2c36c93c8a7b30e441c68466a7af1b2c9eac47d0b490ac615882e6a7970bbc99253c98c2a199a59bc2b124692cce5998b3f08e62cda599c47908ee2cca9e1c421013e1efa9cec10508d94aa69548b40816302c49bc80b125d616f413a4b0593760a0c582536fa6de26da859d0b327394dce9b9827916d94f062409128a77f11dc3df53b1815a063a9d2c197130133fe41a839d01ea33fa96ac41d1361138696a84e0820311b40808466a73301dc10e50b9a1c642841dd90b8a72b128c0bf846e9fc33f849d247bf81ea1efa96bc675060949f693e86a2a167089411e8fdc8f7f0e7431687be9fc3089411e8fe0a04340f481083bb202537266e490b3077e424a7dad2d71f694e462b383ce9f6b3e1c0f38fb4a5af07d496b53798ae6177a88dc21b1cdb446c736537393f2487e13b89ca897b12f490f536f963e0a0c5805363861a086a9a9c6f109cd09d69a9936326de0a2413a89c2a6df26bc13e89a8a6c74d4c4c8899304ee26629a9d35305160a5413f8afca6a74d4c147827915554cce156915aa65743c40fa8f8aa6431b2c36c8666851b4aa414693b0a5ff459427152d5a2ca334a961caf3051628a2905c2bd05953cbe75686491d6139ce7978e5d044a39ca797c23b04523cba8e6c0550829462613d8293139d45f61db8f6e8ec710a43b1512ba2560a4c1438b00a257272c13d89b69fcb12d427547bf8f7e10327ebcdd51f0d3f4e256833522a90406080844c9d7707340ff4ea39faa0eec7e74e3f9b92429a6eacdd51ed5364e250849b025646ba689c9e1051e2e8a64cc6f724161e5a636c6f509cd1d8e2b08762966b05bc2064b2199da1d5c4dc92ff16412c0e9e1939126de2c8413e8b02965311e420e925a8ec711e43b1481b807a45ca40bc315031d20569dc8d048ec71bd440b84e68e57032c0c743a7883e10a459340b18a1a02c21cfc25905421d8c3a281bc839315241d3414784b606c2058c147264202c4283839f0b8e072488d8ced27924de20e4c5c703921b2c4dc8b0305064d8a1cfc147264202c428385050b920e7c11e911b0476099428281ff0a723a7c7578f57076e3a8a394c10705d117663de87aa873f051c99080b103920e7c2ba8b4113722ca421085070a0a172412c81e50a421b640fe8f570bb21ca466487430e8e1d3c3b29373053e0bbc9948b108e530794750848b1ce117667db90bf09173404723439f828e4c84058848b039226e4594842103fe14147ab85070b9209640f2852104ca0734588872919921d0c3a3874522621d3c3b287131c7e0e7c14f8fc30bb23f52394c6cb0db23a847568e8307763a6c29d86671d6219245a0448b839226e4594842103ca122a2ecc2ef0a8a15a2245c5210a0a43bc7578c991eae1d1485f87130a8a0eec2b490a50a764b0a0e4c6cb22fe07221d0c429136d0e7e28385050b923d5c12c90bd1c7e3f6c1328e471f6907260e48ced0b8e0a4414989f1047608f49df4203807a07020e4c7570b8e1ca412c81e50a42) (ReplayFast.packedGroup 6 0xbbc5a280fb031e0454236839d16b916061118a0912fa1604477858891d30a6c1418b8b11d623a452b8b610b66493408d84ad0b1224963c380af0e72334a468c6cb22fe1b842d386d911a2249c378819b124a512c5b985bb17c2379c23c923917e61dfc08a92aa924b1bc4365917f0db20a0c14d8b9314b62d942dd811b16f211e459493fd05de1fc44928781246a0a8c1814a5182ca115c12b833f04a229442c6922b1a0e4de43b583f694b313943f887f30ffa4c2c41187950d42190c3cb4a518d9645fc4e94a2d86ae095a468c8d11459278602681ca924f2ff41418b8e924b2e941418b5491e3341c12848ef924a0a0c47888ef0b662d8a492c925124e16cc5e5497f92fe260419789e69307447492645c98b92278248dc91b1785115e4c184570bbd246e5ab809d277e2efa472c88112320a0c47248e79106239c141891a949b1bcca164a47813e02745bb4a1b97420a0c5a84a09971a28924f2c4a1171125fe195833512fd277e23e811693b749744ed8be893bb512c1418b9293b70a0c5bf49d393a627ca4ecd03d0c8e41024ebd03921ce192487149d3941e0a144e349c990024c2c3398bc49307115c0b286cb22fe260a4c3cbf113fd260e36c944503fe014c67645c98b920a6ca1a472b8e5600ba4beca770506296246ad12509c923465ca828318051f063699413288e473a3b8c28512f51ae6067844c8b9351045d1445782ca1b2c22b84e1869247aa22bc6d908ae07f482544578b4e115c35c94110b76138436581a70b4a11c42e48b9f0ee210845ed47718ee20274689477196ce4f0c5b546b98b92115c2b981650da61ae4a098357049e06dc48a91ce8d73115c27085c9236a1ae45b4809d17ce1b9c041842b27991ae62dd808317fa2dcc5f086f1083a02749e645c989c2115c2b981650da60a0c2e4941306ae093c0db88df239d172622b857309c246d43798199050616ec2db81650abe1b4c36585a70b9250440d385a508e21ae45a5862927964e6c41a8325066a1f741278d190ee226fc522861e8ee329349ef8a508d732d545bc93c3170d17262a584570ae613848da828302ca157c04187710b92505c3e094370d71172614188d30b92239a3e0ca470b92295235cc6f3033216ec36985a7066a4e6c5a888d116924b6462487c102d204645a783d10946234c8e7841d0d7211045a6477196aa2e3c2e4c62905de50f2270c9f308ae15cc0b286d3236a1384a098357049e06dc43c91ce89c316ec2db857302ca152c2af86d30d961384a0881a70b4a11c42e488d512fa1dc44df851b0c3d25f6379898312fa33fc4c348d5832a0cd44ed876385de27622e4c6f313ca282467f8a1a89c316ec2af8083285e1d8c27080971316260c2e4897c89c316ec3698195066a3304177886710d2275c4ef91cf083a12b462484e113ba49dc4e94763944e279450485c9883a18a4177937a88af059436c88d528860594a0d89bf0a9615e4a2385c91722157c36585a708ae27245a9944b289e1b9c0c987631716069c8d98ba316de0d8c314809d1a762fdc2d284cb023a19cc23e8805170a03d40b94d89867e482a3b1c9bf289e2fa43738287168e0d8c314876296a70a6c141819916a62e4ca248a56939311c4a18445788ae27ca4dfc35501ce0b3a3b1c4290992065c2c487630fea1fc4417867190021a3c32744578a9615e45c8855f02ca169c5f889bf0c520bbc6c4845708e24f9a22bc2ef0c520d7ca1d85212796053441a882b08fa1f743b989c9099a03d422b845907464bb494f930b10020e242f680bd035e19c26c4cb912876441c5c5819d1fa6362421480971319513e53a8a4b850e292aa26c6d30db20cfca02c2ad280a0c7aa25cc01050e2dcaa0bc6d3282d512619a939b8c520bbc9cd544786ae1d620e4c04d0391505e1aa94170ee1511646a9443a7de024404a810293c327544dfc9bf13c151061438b46a87f1bac70b543d833650f29bdc6f326f550f6378842b1b1133060ca8fd3273618a44ef49db8de6509c66089daa8771bcc37789faa8732214142886ca86b0a0c5a949bf850a26fa3b8c3550ee2093aa18d3e7220d2fc64e8828514551dc60db8d190ee2147a50ccb85139328644e44b8b971650c25c2cb85050e0a0c5f84b8b97160a6ca1a4b8596d60a6c5c25431a862288a50cc9f5050a2862a1bd1b5285e11e45be828317cd50be23c8a0ca36b46d45084b8d971a0a0c5fd51b597020a0c5f551079722441c8da847917172fe41418b8aa36b0a6c143847916d9441e88384791445441e23c9430972350bc8838bff05062e42883d107236950bea178a28a86b0a1c5b649db8caa4c9431389daa8671074504543193960a144fc542fa20e27f29cac6d30db24e52270c11b09c149de19f9276a85b1b9c5fe542b871e0e2c1fb5023a072405c1db9022a4fb12b493e420f867e0ab4107472b8dc21b7c063872aa83b0d5412b524580f650721e6d245079950a601e80391df9509e3798376a84b29cc5e3832f17f9508e2a983b4a84341d42e89072a83f1bc43798bf8a7371bcc9cd538fa71e175c2ea90fa8207040c891541d8b1a0882a0dc53727d548ae00a922aa833154c1d654178b1a093aa0acc0114ea0cbc5e4541386ae185c8e2539da7b24e72a04c25104ae0d1411053b5836e09429becbe308ee2faa0a2c1970289172637086d30dbe)))) (q (q (q (ReplayFast.packedGroup 6 0x4c146d287c9267239223e4c7c91bd2133c2658cf91c9a16141eb87a510162f829d4c0c5005d4e9e38384ea8f934c146d28e4d099e13241f78c830f924dee2ea9371815e10c23e4c7c90e9a457467c531d8bda10fa982c3c3022638d2154c5ed05514bde24a844d089218dc9554d898b0a0f7263ac53518e90a9e23f8d88840f07a416981bb040e1d0c27f82a69933067464c52ed86d618d437152b98b7a17f2922c05f248949de0d384eca4d715c42b5851ea21344240f152458ab60ec291ec63b08d90c4e18992b8a45716f489a922b04d948b628785070af917ee299931c8bef17ec2fb86e2a42b08ec90a522b8146087a8d5d1ab0a9e281402f9134a42b4f1c14f520b8be217bc37151c583260cdc0448142a3671c0438e4d5f863e03443448683088d259619a89649abb357c6ae818e8c6318c4317851ea3471c148c2511d81f6069c31a91df022e0b0c97b4fa78c6a4ca2795c6f5033610bc2734d898c6611b2559c04723ed274e88b8ab313460a0c56944c193b6274a0d1cd8903461304073815b234603947d3815f06963cac03191c89e573cac88e91c8a283155c37151259c6215e288ec06124ce145428685792361445e88b829b050a264a88bcaab050e2662091d28304e2171ca0c40e58e06120427740df81ca037c1b691e1031e048c9215107a61200bc8f0805304e142f656a89a515e70a6c5794fa983ce07cc7d45027836a09ca810c019004201927e0c5050ed53e9e1aa8f5981ce057a795c38f07160fea5eacbd51e213c0e28d851d260a00ba73dc38f07160fd273ac50500b301642094e5f8be6111a72dc5110af136260d480972346344e6c48d1305360a3c5974d899b1227ca70bca29051e2d026c4ca0f052226ca689cb1b27762fa267fcb2327462ffa676c61f05953366313847726e1334e2888a04999301940278055083108d611a8f6080b30ecc02c9132998301540324c4b86ae1ad2624c56d0ae619e223ac47501a92ff60d3848117f71c0c2d24bf78e02178a06ec535184d035e06e800301ad2fce2a7857a97e3376c0bc913497c3161411e933497bb152c9ab4a35865628d25ecc349231d2f5677d83bb1e052e861c68ba0978f28dc56b832f15852a3e1958a8e91df23bca124bc59882312c2558a8a9787404c1e3903c93bb40844ee901b076e409a2aac58d0aa92afe29a8abe949b1bc45264bbf8dde507a158c6390561111631b8444977714bc6644b378c722cda522c683148912f633e84bc8e5318fc3944ba58ab64e9a244c4cb09112e8e7d881e91ed92e862a9851e972f48f48ae4b9583e207dc7954b5f9f4e41440f58f4e92fb2d3c4be4b5596aa2d7c757822f1f112d3e5a7824b046a091c72d4b4f969e397c1188e74969f09245a74b93972642241e090a297270f1c1dc90bc971f41ec1e29060971b01546f34b8787720f1c1e190bc970b0edc1e2906a96f306f498d86128fd3154c2078f568f3b45cc25787e90f39126603e849902652dde1178fc896cb00ec01e8ec696c70d5c8e24b5f96aa3f7255dc2ef15752d7623b8c1e969b2d3417682f3177515562aa8f5896b316142c38fc096ab2d54118922c96ab399411b8f3696a7091473d4b5195322a8c1778a94969f08dc1258f30969b2fec1788ba095e32b4455e82ef15e12d260db824e968b0bcc1788b0895cf14a48814abf8a5a149c7cb4a918a5214bc29a90b083bf15540ef4a8d846220e2538c5e90c2129b623b893c94d349ac2414a678c3a299a3acc6d30d961ac43ac8a678c2e473a52dcabf15e517162e2847708f22b9a52cc2650fbd1cae0dc872a94ab092490a46b98bfe1ae2529c52f0381294616386ad059529262968f72948f4ea411e8eaf04764ea250dc61d0a79282673692ea93cb41541248f5093bb40841e283bf201d272674b82491ec125f688b8e9892cb04742548cd8924f1864333491b87be10520ead3ef03a923be477832b066a29a2477cbd506522a321a3c209068e093a475c673023a12ac247478b8f161e1a474c209067e093a468c589228249323c2c78506560cd4536478595220ca45ec47619b120b3a3afc1a727ad16064bf89fe88af1b8436f858d0442491403b818e860b277414d944a84c3115c0b286e10dbe1b2c12b8251067e1634110924500ee09840d3818f021a1692130c45702ca09442c68257067e088403b8029003a49146838201064a28b4a0e93b50d9645fc2d386d914a2234447488eb0b9616ec2c086e70ebe0d8433a830514e6291c5b68bdd249a133c3c287830ec2211c1308629038a412c50d43058dce1b2c8bf86d309920c143f888ef094a12b425384a114e123be0cd847909c50c1633a86e70b4e1b643c0930b249a0c1431482a3246a297a3afc6e70b7616e4365917f0b4e1b645df8a67178e2d5c267809f084a064c256836509ca385c3f8839b0ebe09840e2904b03fe2e5c2b986291236147c4e480fd281d23ae5c5944f095a2594926811b0f0e1fe439c8589015e334a474c6cb22fe059411186d30b4e0d7c141819905361bb447485bb0b0223ac52a8b5f16ee493433a84cf0f021e0c3c6883d108e509c32186a1094a12ac4f248eb83321b4c2d388eb124e10ac4774927894a12b4253929714a523be33a84c90dda2962475c5bb0dda066437086df0b4e1b645248b59095a027c21284e5287e1ff41cd87950f2e) (ReplayFast.packedGroup 6 0x325c2648ca508260e344a18c7e994b16ec50a84c9193f30ac2168a0c992f2854648c4cd0992307250ac47d142a12d426584cd1835285623e8a150b3634dc23e84cf099a301263fc4132266116c1d4818118f6128a63ed395082531ee34086850a3d18de299869914e1166e26784cd0c6e166c1ef8c0498e3133c2648c088c6f166c23e84c907be133c604459b8b3618dc50a4c399b820edc6cc4a15899613342648c37142a30e43838c0f834e13c250ac4cb099a28522cdc4cb099a13242cd8c0f186e13a46388c77987228562168a1498e3132c26684cf226e3032607c4cf099a132425a83df181d31be26584c9184531a62dd84cb09922022629c6d9081e11ba404cc410f9310b450e459b8b3618da3e3c4630822063a31bc4cb099211f4611459b899e132425a83df181115a62a686370a3d12be37d85e0872f10c42578c710f9231bc1e2839718d232441e28c530b9e14942638caf0b361e9434b880b1ad645e401f81570446026408a810d12450e5e2188c7718e21f2463783c50b9e149426784c9072e355c32481f90ad21f1c40447e381664c9a3e3c7c726e112be2188c7718e21f2463783c50b9e14946ca84af0d2a362c2cd87e31af931de1e28067077e0dfc6bb4c7187920f142188d8e98df10c41e28d9e909b0efc6bb47e38996133422d933107be306a3dbc7eb096114fe023876a8863019c1bf439780aa14fc21883b280cf1f2428280670a720e5c72183bf0792371c717934d1c3214e472185e90fc61f2c40e8d311ac90e5e29c839719de1edc1f783ed18fe38e43f6d15d0e961fb404547b79bc632bc3dd87b70e9a1fac426808b1c7121361f9915d18fd0e5e1df83c9072e21342578c6f1bba33446ec83f318e233f40898c9698df32bc3db87d10fc521362e785070a421414652884d18fa32bc2cd87a50d2a202c63b917b07e631bc9a68c7a98fb37649a68daa8b371614657912d0b3531de6de8c9f268921362e78dd31b6a16146578f570f4a105c405917b22f2166c63b822304621a541f985a31a691f9e65787e701150e5e1e483bf07de31f42828ca50a420e5c1f6884c994b332c671934d19b921362e78cc51eae0f7c42685eb268a327c6528e0d0d72353a662cc6f1b7a09246e7484d80aa4d1464f8ca518f6092401a915310262132652c6950b9e116c63b82491b5d327e708845b1c4531f61f783bf0a1a142c2908505099613342f48397095e0fb463e8ce91b7a092401a80551eae454c1f187d1005e02cc21f4a0588222812648c3f11af9019e03387c887b3133c26583d88fc7132c26685e9086d019e28280670fc60f141e183b71c5237049a2845b1c2a13342f484cb086e1f543998113195200ec9ad47e380ce14146cc83bf079235dc6c793450863132423f847d1aae192461640678fc6367c66280671aee0ef46c78c910e861d2c3a387a50f8e45ac6578d7d26f631a411e8431085a13dc34a8c9e8863133c26485d5086132466cf8cc5047a20640898c90895f132c26685e9011636b421b408b8996132425740678fc6367c66280671b1617a40458c91260a1f543e787cb0e9a1ed440e8e41195e21346348c9f1af9022e3f180670116362a64fc3f11b29022e2f48d9f198a314c286850b0996131c26692e900aa01040458c69193e00bc05980c1087e1f3c3da8caf1afa10448a34c9fa5d2314c26380a5193d316603a802e811717a426584cd22ba1d0c3e5843680cf1f8c6cf8cc518a614342858521098e4ba402a8c5919220104062802f00ce029464f8c69049200d48ae8de10e961d1c6be872522d601fc0458d2b085a360a64fc071228d31663f18cc51b3e316411e881898b31f8c6cf84cb09921d2c62c87ed095e3652643c073005d31663f18cc50072367c62a8d8f0e861d1c3d2916b195e35f41f88c69049231642fd864b1aad31663f18cc51b3e092429084ff0baa167a62ac5090a0a327a3f1c52107860edc6798c551b72338c974803d190e38348b980550a1a142c3cc87a30f4a1d3465790431bb235c420887e3194a010406283e3005d1f8e62c850d0a16131c720881918f6088c01f80750fc64b8264fc45b0766007c8d74c878996133464f4c5598aa321c6654c9f8bd236941ca4c87807a321c637824919b5321e26584c9072a1e643cf87a50fd632bc6d583f11b7a12be34a84ae98ab1414974934508b6321c66e803d0a0a4d1422d805527260e543cc87a30f4a1d346578dd30822315463b8e410226327a62acc550a1a142c26584c9007e01d4017847d022a33946114c878a42132c26685e9086e1f443cf9173228a00f40898c8699e7148428284cb099a371c6798e2f268a00f422d8e190bd245cc6d2d1db086d33e60378075226532be26784cb0b0a0f5a641c1f723c50f6603583d88f931f246578c831b4a00ec1e283c3076e392471a8dcb0a9e4d1422d8e1d260a1f443cf91730a6a33e2641c7c9195e010c7268c831c6a1dac28285210a72392467c83bf0072372c02a934508b6387498287d1047a454a641d3bb19061f2465780431c9a133c26583bd1b960fbc6f4858507ae1eec3a68cc103ca33e429791e2a7771f2465780431c9a00cc989876b1c9214142908cf9077e0f241248dcb1c6a01549a2845b1c3a454c3e89304a2a71d248a981bea6f7133c264937aa60b132c26680b908711f9e3d287e68f93)) (q (ReplayFast.packedGroup 6 0x10c6256819723590f96162811682cf065c906406782ce285403341018a9e0eb2033c16700ce0f9408084b5087e14ec27684eb02ea1c0c9a184308203019c1f2853b02ce040426784cb099a303422084bf034e16945fd86c91996187a220d27702cd10fe37e84b709d510c624f86c709d504ae097812a87d300fc62c43e58202119c97488e482cf31c4080c167142e04041f483e500ce132419b8c9e881f2a2c216898a866f1c0437d861e82cf059c1f281010d961b1c033865f24820f7c3548413066e315430f43e99a76059e207816682e307f42bf41678992132c08083e902ce1b240b88bb708822fd41798aeb26522e241418a1c82e3132426583e902ce0bbc2208bf482cf103c08084cb099210c40b38c450df61754620416787d2119441b879510561dcc20781010d8e132c0b38171099211045fa843f284d110608084cb09921c24404443187d21194207810100ce180c36084cb02e21af4264844108623102220c6fb0e1231142208bf488cb019c30186c30d7a194c1e4865088831b1c415882d0ee6208c34f843f864a0cd41958a8717a644349f882a305b62eda218c4cb09921f22207c101099613343838c7702021bf41f4864107ca019c30f847d142d0fa61f2810107d2040426584c918861c0440443e987d21b2423e80fd034e045c8df919a87d3132c26684c9186e1c0c61d43e58202019c30185f507ca0fa438186fd0e16103c238847d0d921b0c26581670d7a133461e8bef187610fc27a84cd099611045f7440f82020fa438586fd0e060f9403385f50d92180c36084cb02ce1af4266840f187a2fbc61d9277094a10fc218844185de48d45d9443f89961334192833506562a148868bd088631a849239426881f04041f487070e06019c2f985090a221b2c364846b0af205dc0c384ed22660fb423343e998de0f9603385f302021b2c36383df066f104c679913282db067c3e3410180ce13240808aed02da14242f885f30bde0cdc6628c6f1a3633cc23591330b7630ac5ee843e866f040426584c907be308a0b6caed0202132422083e907ca250c0b68d9b07be31fa0b6c4c90202019c20784410a6e45a461583df00ce14ec25286030d8205b40b384c9097612e41fb8a7d185e020c4228335066e2f9c2708b2c87cb285c576844107d2040426384c912860f921f4c391071e0e3463e43e59b360f942188c7b0a3e0fa4899818d08ca1b8a220c1010f9d103e08087cf15da040403384c907be126c65283910be60ea422d894308824a54342840e8883019c2df8ba10882166a576cc910203040426584cd1a76306a422c8452339246e0988689063d1f3e26584c9143a10b489b8c40820304040bc93d488cb1b442328cf2881f11041fa43ab822632a2080c3ab223e04041d587cf1236116c2dd86d3081e128c0ba85c70992458c5c5484d8a1a147430f47cf9a760eae08083ab226611f463444418a761dac00c851e87570e3c1d5884d0202019c61f8441089a116c01584191b3614dc3e7495f8a6e187a426c5c3075210623e7cc39078a2132220c10108fa132c264844106da00046858c4d04b62e22220c06707561324265895f01fa314c20c83a9020211841c784c70dc6163c28f85370bb620221d5c1010756019c2f985f50996131c264847d01fa314c905836b0002313c5db82d318a10eae0808417226616ec033850917ba132c264843f188211ec033850917ba110403385f30bea179c1d5444180ce14245ee843f0996311c2b3826115d910fe03385f30bea179c2eb83ab899613346f18d511c2a02f421f87cf0f6a32bc721410180ce0eac22086d90202332e2f9919a82031b649ec85bf00ce0404665853b0ed600645d04ccb80ce33442cd8d9a88830eac03384c72266106422083a9187e33442cd838f1995334626584c927ca257a61fc38f0a761dac00c8cca87570eac88f4441a41617cc2f7818908d50eae50b8067088217cc36c93d90b7e170c1d5851e942f019c29d859b8a6e119e2338d8f07923662233c3c5078638a2220c6d91a6e119a1d5c5bb099234ec61f40678b3633740338fe500ce0eac38384cf181610b450043e58a2214541d484308757019c69d8cdc825704ac017439787ca12e41fa40678b36019c1cb837f11c90e5e1d580670a9e0dfc1cb43ab87563d5a218cd9b082610641f48187247a147a1d5cd3519ba10c422083910b36019c1d588e50ed60f7c00c8d9b082523964728d8f076e36e2472c3bd078635da1d5ccdd07be019c1bf8397082e10c41d583a91a6a119466e84430722166c03384c9142e44cc0bc80a51aae376c4728cd1005d355e264857925c62e2a50bc6cb0b7619a49f5443199ba0f7c50b8431072e353e2a79344942f13342648a169a6b13342648d351839346e0bf81871a36128a69accdd0b36119c69a86d91a6f1b4c20792b508d534d666e8d35030e447a69ac59b08ce337423586d11a57447c679c1810822128a233c46908ce061c36c841899d3069c97e4ce38dfa12fc27543978b360e5c71483c31b313376637859b27ca31bc2658707141610b46124cd1807e0fda665c3e10a3d331620984150db2061c2374c3f910210b44b44a17882616ec61f842d142d329620984150da64a2a24dc49b093a1b4c9494c97826248da604c4b90935166e50a84cb0992308c50a84cf09923024033859b142a) (ReplayFast.packedGroup 6 0x4643c58a29177e20dc08c82970532158c4f389f917a22edc0cb87ab13021e04093830b0cee27da4f4c19b13d11e2e151847d08fe11c48bf92fb0dca0c943c549e98856322a3c5c837053228344f48bb70f160c0a41bc8371856283c6188cd18336322a662cc2f25064484083805500ca33140209170998b33146224ccb8c3619aa662c29918c131e663c8cc395264c1c13a4c7980aa019401f8c7900aa019401f804304a232a668383f6994b4dd411f4ca38aae18fc9a24c9f8dea158423c83cc992311f42794c8b88f2159c1e6425386ae094a643c4ad032e46f261bc5570c664d12617cc2f1e5a30da63fc47f268931f62dd8b8c98f30cfc12b4c77908a045a638c28f15a1227e453885b0506227a637c92327610ed6951872928460ed4138855725090a3614692a898d3399c7c14c0194560a546004c678d92458a630c29713e5316e5118bf9852a2fe262cc28b051e2b5240bc35502bd0a264fe89a5051226ea16fc2df102d2f5e24984c493071bac2568982951f186c29e4a6ba82a2a3c535833517ad2a3e1948a8e95b72b6c2128aee94af26341418a5698a717cc2264abf8db21b2c3364a9195222afc7b885231edd0d3e1a791a698a331442eb938c98a3428c2ea90b0989f3e343248f90989b387c95d4a29945242f206fc19f01be045a514ca2905320a5c4fe4a2994520a545ff4c4799fe385c9d1930e988b283c570829517d1310e14c829b159908ae8879420801308ac0044c3f836e01541c6803f190d002612d85871b8600241024b6f96de09fc61ec27d13e52dbe5b48295138d2c1628b8b04939b20fc4e6827f04fa27ea4e6c9cd052a2dba61dc34925f530e668482c685630e340da855b0562448261bcc2f1e4607bc7a84c2f83ea3ea260dcf510c8e3d52606c5bd04c12fd64cc82ef13292af656882ef15792fbe12b8073049d0ac6158851e97a703f4319847f08d52f46214925718d92ede21492cc9767066c9a9405b81f6016a5d0c325047208fa5c4c4930d712c16106885295d715c43184a5d8a2214242bc480783fa479c8ef857c8c6f17cc17ec49308990aae31a904a840f046c1978142831b06344d3829b15ad063614b829913fd0016118852f03ce096c2ea800481b700040c4818d02f6060c1038d4d267e382c1558e2105fa35bc06d8ca3058633846ae8e3303d218dc29988270e9a2e240de40db99c2081c6a6933f1c160aac71082fd1ade04ec05c8001031206340bd81830072036c39787491aba07a45c4930285fb060c1038d4d267e05ec70580010312063416082bf19c238cc6518d5d0a6602e40f4932685572bac03683f318f233841f68e2d1766375a103cce1160a2e84155820715d601b41f98254840f081c17e803518f10bf65828d6f055634cc17e8ba10002062436b818d0d9e05ec0c186b31aba025c52e45ef85460b22103c17b160a35bc1558d3305fa2e841118001031206340c182071ab90aae5d08223160a35bc575806d00020da41b68d071bae0aac01a8c791c5a14bc0f381bd0e8e45ac1f98e210d3644ba155c36d06d2341c6eb8e2d0b0a2e841118b051ade14bc99d81c31c421d2c3a3872522d60aac4038e32855714bc575806d07e631e403585ef0556328a5d0c36906da2e846998d07265e38b46eb8c7917671a7c6f84ba1960a35bc5c4800106d20db417e825b15f52e261238e2c960b2bac0368001031206340bd818319c2316c1628d5d05a638b45c48b05049208c463c8d631a652e26670800102f6060c0c4818d18b635740f482d3058a38cc2998aeb00da088c0de87430e9e1d9c38a800b0396151c9898e26960b1b74367866906d62c4c9898c8a95d72bac7164b0389264c42155c06b049616148ae92170e861d2c3d2872507ba0234242832f26220aac7054aed8d5a0fea52ec2d314b92bae5758d3315da31e41c187a30e9a45746704aeda65e088c66d8ce095d735a46704a8ba4de18aa543c4d524c52a1628885090af90d461a8925e94e3025ca0e4925895a162408d89252275285e19c91ea942b1c1c2f049438bd202e48f4430f861e0af2472c33f1c49211602093a8906f327c2158429141d166630385990d3920b60bf831e90571c148f548098e1247aa3e7c34906f11f2619c83788663086403b83308d3f14bc34f42a9817a0aa23e3c52903791efe2bb85de8ee7418c82f83bf20b51c9e20f85ab0f7d1b0e2b785750a3d1b0642682c88d7b14d4294901a8d3f00d41248e1a8ca7143c28385788ca306dc81345f186da1c1c2de86e28a0315dc89444fd855e0b8a0eed1cf0bb901b62f88d9d198614bc0ee8501049e19440e3806d1a8234a42c38c61044600046aa82d309fa1d0c16291310ece368c102800d0e29194628081dd010609422f8c00103ce330a2f7c033026e02322cdc52f1bf62eea280c00103ba330c0f382231b3a0db41b48d071af616146a98e0083bb36740ee8243045634bc63341dd8a0235540ee86e106da0d9c3ab859b0bfa4c020eec00106d20dac1b6836715fa2c2463082d3043608646a0851703b9166e1b5836d160a0bbc9ff45018dc21b3c1b683670bc22c0a27ac661240d13b626884d7140513ae2f08a02898f131c26884d7140637e2080c4d509ae0402263c6df0d9a178225bc5cb1405126e299872714e1119e05c84658bd210f2220c501037d10fe5d280ab2489))) (q (q (ReplayFast.packedGroup 6 0x1d040de81f71746201c855474187220e2c85485ed0546142c28987430e921d9c40982a91a620b4c85588071f6110f61c58381071a422c1c79097072242a47b68ff1153242bc21e8efd07220e2c85485e90a660afc80b87410c1e209c3a681f303791d061c586410c9242ac4ae8e12887b17a429981ad0072206405c87430e9a1f2c21d843d07460e943a083d587aa1c3a54cc38b1eda0b0ca148efd15320e2c1c890a901724d2254cc38b12e9285e3ff8585215927a6026854903960b4c1618ff093c314d49b049799eee0edc7c149758a5e42b24b8ccdf122922d614d828709c222d24aec38b12ba41824b6c6eb25b125764048371122920b615682e505c61b4441645018c6a140249cc535037d241e2a489e091eb180c5b145e383361bdc21584e70fea20bc3d682830bc61bec93885e10f7e09822f1c5f1071a0e4447a89390b7a17f44ba85e30abe4f2c90089070ea225722f1c5bd0bfa25d41c5838d0bc61b2499489dd05de241a48ec37b1229225e07e89708be30e341c785f0911b020c1fb437992f20c341bc44e1922a25b42704519813239b2270c88d0e1216f4014851909c2285c48e8dda911b21e4964889718760a4c446491d82f224724b6c96d1229260e041820692db30ec4b64979834a03ec63382e692670e341c884c9099a133c499892f08fa228a4b8c38d072211f4234496d826a00a400d80992855255e19c918e91ff23fc3a88956924b24944b686f512e1249637786f112d5248638284e0923b087c13748c18b661622451c0fd08d1217615682c881cb069c07246a3865e1a8a41bc38f072219f4604478b8b8e1e2a35dc39d0c5611cc35d478b871a0e3c055841a8efb1df414a827d10c91df642e8283114517c62dd8412824f049c95243d787ae218c13b886487af0a3c9fd43b591260b7e7ac82df122a21e404b83a9851e230216fd26110f2025c4a6829311810a2e0cf80e702b907ee47e8751127905b628285110ad60772083c0e302b900c602a936918f20db40188c7d056205b416f81070e021b8c1eb883702f201940208c8a820f07ec63c82df020e00c463e891d02da0ac41b6936900aa019401f828b02f206940d3819f022a44d489083d722b61b8c37d83a9076a0d7411f43b5861a08fa1d4c2011546264454c8a9f145e2a9423c842b066a23447ae830d152d0b7e2ab8ca31eae4484951428b806231f463c836d26d205b414592a3056202ac89083a9123a0154032801501fa38fc283821f05be0b9a145d36918f200c463e816d00aa0ec492285050a1e1444915866f00aa01940208c79006231f448e861f04d34ee416741fb820e31e40188c7d02da0ac49b4805503f64a8c41b83b1013606040bc80650a1e155c01f8041245619bc2f88ddb05160ed45a8823b0f162af41348bf485171df454c8aa515462a6c1458a9e8efb08e411d878b0efa31c44d0478b98b226923bec26913362ca44cc45f18e0e4f52145c47916523f4c1928159145d07ee63c912102da491415893332539041e63c82b10efa00c463e9245116607ec1b693692242328c0b683d70dc61c041cd85f10dca1c2421f81070df60a2c94e81f3051219fc74689bd135e26dc4bc875588f23f4a33fc19f258907ee0188c7d18f20db49b4877d2242328c0b683d70dc61c043c591dd006231f43be92450f1631e41b693692242328c0b683d70dc61c0494e86e50be20ac448e8107116607141cd930705164ebc0fd428b85160a5459189e9163d07ee2af8289124226bc4db847905e619fc3aa81fa924308fc18682e687af44846518c7d123a164463e891d07ae0ac248ed14d087e09ba1ebd121020e0f5c10f831705cd22ce01f8cc082db00c463e85e100aa4da463c803118fa1df421f82b12242328c0328043007e041c919924523660db43c58a8504ae05b489943cd83360f320b6c0170df61c1c8fa83fd089a13145df816d08d522be56f847915c51e2e2ef80308efb00c463c92a325d2177a247c47917d510ce92692bf27890ac694192a3266100c615880310a9e4d1463c92e92546479c8fd8bf307ae141c999821e87af005466042b198f200c497491fb2546479c2a793450afe456c1578c3f05464ccc100822304ae50745168325069211fc5e9911d08660ac41eb818d091e265c4bb89a108522342247c29b158628dc568842b11a10f5e45988af13462b145778a3b07ae2bd2158d1fb04020ac46008c5b23f608043be8295131a27ac2568675023649343c387b12426123c50f477d93f624744908bc914ea0f5e2d9892485630a5c14c818d13ce26044fc89830baa2342018cc7900aa331495191fb0ab6448402d8ca3246a019401f80430062472410682b1270a095a018c05518f2331495180ab2506448465191fb00ca010c01f8031002a48d4157933305a20ffc3c5836d06de069461d92fb0efe087c8d4834b0b062a44099848519ba0bd43bb877d0ef61e943d0874907ae07048b98f6899bb3a3454e4cc598f24da402a9331076249146f3850f106e09b40c0817901460ed46628c3b1e6a4bea662d1c904120db48ff80411916005c2888505057a0b1c16583570c3d322e07e8bd188fe045a5dfc017002a052c0994bb785362b4241bd2a31bce09c23c5cc79185e49148fd8201250644840838ca3087e0db49b4839b198a11c423f847d022a48d40c782a305be) (ReplayFast.packedGroup 6 0xa2199c36f0052243c1c888ed0efa0f5c11183a3066621945e9848111c2239c21592f10fe21ef42f888d7013e0e7420685a70bf90cce48783d704460e8c476837506e600a41c8828317a6120443d8b2911050c26487890312d62a2c4ad42dfa4ea18aa114c9710051081638085770ccd07ee37c892682d71de43a241438c6a0ba205ac6eb09c500b619e91ec805300a416f80b48053050c4878029003600b424183a30446026475a402d80520e2c00d838f06b605ac09380b5106e00b2093c02300360192016c38d0722384c07e846f0dba25d43a8802d0052144c09381ff049e502c08a8263041204cc3bf416b871a0e4407e846f02c71b6436485e0824f088c09380b482870d4c05a40bb855a48d205ac0b50bc624b205ac16312a602ec05a85ab0b6a253493988de816b0c241c8838f016a243464b89410ce6132c4a886e703f6243c40287dd0f8621c444b893c8177254c1c780b5121a146c285861f071608144498341045202ec84e905d0d2e426a05dc22902c6243c4a8895307220e3c05a890d192e25044a284a702861fc43de87e1243605ac2048673091a02ec26586e703f60c2440085b10b5e1fd4417885707020ccc30386050e7e1f4c3ec843a866725444a986e703f6243c4f44229928a0814449890f12a2058c4a98391071e02d44868c971282129c0a184cb0dce1fc433981fb061220042da88df09c20d042d585b10b5e1fcc41188570a36142c30f8381071a10142038351066608a44a886e710ae0e0430386050ffe1e648cc93cd10f10d461c5838d2126416c34b9090866719cc373803b06a225e434e833325a50d463038605232d08161c8838f016a243464b8941099625444a986e7121e058c4a284a702861fc433981fb061220043f987370fc2146c285861f026a20a4262820486130d7c1b28740840b0e441c780b5121a325c4a083d3094e215c4a8838107160e342d884050b6a423486288df0c0e181427087ff12ca1e648a2416382c624b42f8894d085a21e20b1c42110f1050e37884de824f02d41a18357117102d605a81a3024e02d605a8892824f25141028127028602d44a8890f076a2504253816311fa0c241a58914840b12944a881430dce19d41b0890f0976058c0fd894511fa1324184820509c224b447c88de86130cac17791548453039c783416392a2050c373867506c2243c1c683910ea225540fd8945128224f408f8205125a058c3c38793100a16d446f84e106561e5c17983091156080494441638ff21f743d884e309be486c0b1840108b10816487878b0be2237c43c894d1e5616b48c6414386a2254a05ac35112a602d42528e7a816b02d40c98878816b178c499892d03f60cbc4a886e70cea046c1b0887f11be13841d285a70b5616bc0a18789016a483c39e4143929a2544373890f0ffa138c9398944816b0cbc08d873b0f12050c497924d00d200cc05a8229040a1d6c06c43a5865e1b9c33a811b06c2212c9f6873b0f2a1e243038143125e4f141d2913a90ff0cbc33a811b06c20e2c1c785b510961cec44681428bc71e2c2f888df10f20a1c4a643a9a2760a8c165435b81320fda1a8c83706a60d420fdc951071a0e440fd435387160e3c25f83f486a3234c1a9835b1186258434683a906a224521d4c90f10fe178c14a88ac86b721fc14784e104f2238a1a9c8d312a20d4c47f867709961bec17d836107160e3c1fa83f7094a130c041835b0de6225439a922510010d6e1c7838b07ea130c1fb8029003624541a8809886a70b7c1a9890f12a2224c5d187f30e6e1fc43c084a9123a0ca48ec914f01a60a8c5284353921e254416f889317461fcc39b84a907160e3c1fd80831672247216fc4c305be21e41a9835b0752245247cc5b510021fc420e84de91a725344a08945124a234c43c41fb8c4e18a40fd48d3823e19dc265836112a2243c79587f111a6189c47c48d391a6254247cc8010b5616b454c892c91a7132c54d890f1e561ff43f8819b071a0e445f988f91002188423780ed0e7a027404f88d291f316ac2d688d391f21e2c4694bf3921e3cac3fa882f27b624725dfc56705e250f21a8c1a506a11f663f887bd0fea1f6466c839d02de10225d1c6f11b7d2ca659485f110e92d8e19f82ad058d2ca62da923891ff0e341c886270c5223fa536c3412541255626684cb12a924be19791d691f30e341c888f90ea224ba469c38d0722234c3a888e0902f025c40b49e98776193a487c9e9127a11cc4a28bfd14da254244ac8951672243a55ec17f022d2a8e1e4908e91e70a6c14384e1122a337c4794a9b85360a1c54d4a6d93d229b254dc4e111c12a663c588de942f1be430c86b093d311c44ba49798ce61bb43504975871a0e44451495d830a1b8a403c1f303da3ca2101c53504051da63b4877905ed0b9631a82e48e83138446f43a580664cda1d1c3a3074a0e348ab45eda1720edc1e290c2887b02e465543a587460e941eac535007a07cc69c43a587460e344bc43a387163db44ba8391071642a421e80bd0bda3db40d6838f212e0e3484583810e8250a40e187430f96359c21d83a3074a0f543ff474187161d048578391215210f42f682a31eda06b41c79097071a422c28583810a26405c4ae8807215615140fb81bd142e1d0a4aecf6d1f622e8c68089e88e830e2c21e82a31eda142c2898533202e)) (q (ReplayFast.packedGroup 6 0x6c6244631803618c2427c01b2475213600d926a8e57006c395484b8036299a3acc01b0eb1075600d81d48f83006c3e04843803649a2081c01b0205048600d8120907f006c6cd46018036180241ec01b251d20de00d92ac9053006c89148058036490a3eec01b22a11f6600d91a08f87006c93f47bf8036213a3cbc01b239d1e2e00d88528f13006c8c34679803619e207cc01b01f1041600d8104805f006c017451f8036147a3bed18927651cee39d8e6e8eb7006c1b68e1f22ce4aea3a0c69509ed1cfe132825114111cf611d823d1d3d1cee11d823d1d7d1b06013834910d91a761a688ce85ff0bfc1fb4183830625721ebc19707ad19de0cb896c880f0cd420346518c522efa1bcc1a506f118be01e8c748c5714dc5ee45fb907e445a199c473066517c601e8938861f032c18744fd8a52320a07fc0ff09f9178e7228020861301cc18445b580ce326a2d8c0671b0916be0338dfc8b5b019c6fb451b80ce343228cc0671a8d14560338cd68a27019c639450b80ce380a278c0671ba112260338dec88b3019c703445580ce36c2211c0671be5103600d825900424782205c19b11a90f5e375927c86fb431c6ea43278c5e4f8a183c57727810bfe1fe84bb07d50bae1a588ba85af008416b8283050e247a16bd4390041009e01381b901ce0b1a142c2830041009e5a48027050a089c11282fe850b217c142802105060dec45d4027850a4944013802116920b5c45d4027844606dc013801901322d3c22c81b716a63cfa13bc02104ee09e443642d78506217a142c2eb05ae46c40108285050606e444282c90aee213217fc021036a06dc798825b1e490b5e17582d700420bfc8d88577123e0a1c43642ff83721b0217dc0671ad90bae16b81b7049e392c01042d982ee0df216bc82b05ad03b607682e285af06e41bd86c0854f03f4153411f8446009c0db80190a31008646d8021023e108c16c84250a16221208fc02111b6047c0dc81b5036e4c248a6826b0db2169c36586d3110a026c0c0817905d60c8c8b186f510da0b5c148885e85af21b40ce886b10ce132417d82d706ae222c16a835510b10b5633a819d06c6132408d8589095a1fc464c87810e3e0b5418342d786c606e40da81b71fda3f2416b8faa85f70c941eb8454823f0bec27888db036a06dc984826b0d9605e408f88a706fa009c0db8019230a0d2404c8e6d1135047e46d82fb26121b6417586cb023e45fc47b411f91b6008417d82ff064e06dc0da826b030e4c2436986df0d96453408f836d0a1a46c497491250d760a9c48b4327a61206dc0da830184d605e496542ffa61206dc0da826b02f21b2c08f916312250bee01084f111b60bfc14d82fb06de06dc16c850b11620c04192824f064d0c0604f819b023e06d40db930904d61b642d386d30302061c175890106020bbc8d8896f25d20a9c35d895886031bdc1af87971932496c3c984a508e21f0c206840b07360f4423684a112b2258c31680f509110bfe46d829b037206d40db9309229a09ac369940312210b6608f81b5036e453449a40218042236c2858969036a06dc984826b11021b2c0bc829b22c6246216bc2ff06020b5c16c91748a1706d40db914c89e3236c0da81b7229a236c08f84f10a16108c44284251269142e286851503ca06d42bd8fb489e300844b482991101108e01088db023e13c4211888089e3008446d811f085e109c498445590da21ac19488588847108c43943279192247c1938910823f02ac2e386508043068c46d93090d9606dc0da826b02f213c446d9309036a4a8c0db826b02f2061c28e802b0042009c00c84a5244212d4226850b125621dc28980991276236c98481b5036e09ac0dc81810da60c8c48584cf11b64c240da81b7229a09ac04d86d905d6169c1b0811f113225cc48289670326046c22a862d01ea19dc2e99174823f0d8426788db26121b6417581b7036a09ac04d85a7229a19d449f8949112223ec08f86e903264a6a22ac29b08aa2f64494445582360d840c984cf0cea1ba43518843107a1f0c0b9880108aa345a289c1b71cda4ed445f450b8db24fda270cb771d29137e112940c891b4b0c7b14459836e25f2204c7bf1819101e2558978880b0d5c5a443d7836e025c12a43d38372039c1a582c6873306e40db834307310ed636886c906724fcc18f43a58de24c921d1c55103fa46ea1c8c45b25050c6e18f831b0b22168a1c7c6590cbe1b8a1c6d2831946412a1c5c04300c90e0600d86830d0e49aa1bac5bb17ed0d6e74a907102723bc21a9c197032a064c4fc4229939a274a093c01b030e02940548c76805331146218c611339006e114801b121e0d6c1d1812700520a6c240888280370d6c00d8127116a218a00dc0290036248448a401b89b20d4c487835b0746006c014838b071a496c19289dd0cc2044c167435b824e09ec149829109c221921a9c127085210b444143518e0247c2199c5b526950c261268312824f2534093801b071a0e2c014857713b90b7e240911c804717a401e85fa803700a44b8801b00460194199802905be4ae4014890f06a6088c24083a285bf0ccc3c5837506e600a4320839106a2280c16f88f3126e2f4c7d3830885bf1e2c5018029121e0e4443a8883110e2f4c7d38c6d10f60b7c434435386a6218c148888686a700a432088f3051e23321a8c3332572) (ReplayFast.packedGroup 6 0x3c49145e3801e17da2bdc00f24151506007910889db003c8ff44eb801e4bb226bc00f228d13560078e3089a7003c33744d1801e17e2263c00f258911d600787dc88a7003c967444f801e1f0a21ac00f230510160078840876b003c8db418f801e1e220c5c00f227104060079148817f003c05f40f1801e1b8a06ac00f031d0046007805d0761003e00780f10022040400784d725d20edc1e181131b75004600780d50202135c00892e9076e325206ac00f0076040426a84d309ae0edc1e283c3266236ec06a83b51b9a451438d87a31a8a1ccc227935b1b6d04060c584350202135c26a9331001e1b3436d801101aa00ec1dd91d30cce4d3c6db80b9199e15020c5c00f086a327408083b51c1214c401d8d5b03161b6c8e98641128637bc9b38d4905ce101439883a305a6343a21ac113020337d400783b9020203541e3800e885f014c0fe9222835f0cd464c400f8dbe1b342f084ed001e10bc6fa400f835e003c36684d109aa1b6c24193130ccd10be0d7842f26260352217d369078236ca1e9c80d22ed0e262178ad8835f361c36f86cd09a2135c275417d8a2214242bd406988e63082007c4d509ae4d3c98a8d8d001e31ac0be8d7f00d24ba46bc81af08a6361c2008c04835f01a498a83b51b2101a698a80d526d2329c6bc400fa69e4c546c684d700d236440d78c93001e4ba46bc82c3086a350c3b787d3199906be98a8da1262a4d3c6c680b9196a331a034d31500d20ed40078033035d01a6035806907a506be9a793151b1a02e49b48d79076a11d40268d5901aa06bc1c4870f0e8613f466340f181e203520bec17d07e2131a080c1011b6515062939258886b35640c586db05ce350c1d18435055111261188cd4884b0b4c15443e58aa215ea1e9cd7f14f234b20c2c98f1312129c4c5417d87ca05f41e984d109aa1864241417d889206140be80d5084a178c2a093691b75150e6328202830b061426884d30a8511ee1798bae82fb0f941e984a50daa062c366817d0d660b141da811688930f9430c83d2884b4c541f2c6cd0daa129435783d3830a2a0c0c284d109a60f4c53d8a7c87a7134426984ad0956308a0c2c3d3030a062c0be83e501ce06141e982c106b204d41da80d5002211d421284490a5207ac655444983161b6c17384d109a632ec65f82d317622ea42538baa87a7039c26884d509a60f4c22480111962120c3208c890596113c65085e908f64c4c649447b8a6247cc40d444988f60f4c07381350d9a134426a86db09a6120c32080d70cce1cbc989879f059611248a2844f0bd2363223dc3d30d9a134426a86db0c121cbc3cf86890906199c989847b19f51a2601c8cfa8c1304d406b45e389a213549af447788ee307223dcc5d1b4d11268c988250c1e18242998cf4884b135426980b3089232da202c5e70bd217ac8dc8d4a87a705f4073818b022d0ed633091d2830b12940c2828a85d7305c2108a2685b3007403242d78db217f216ac6d90d96170c2df828584ee19a213dc7d910e909e61da940505ce1b1c16c42778c36185428f41ab8df61f042f0416185060a54558411f849a053c2f240b5817210ea050c027014202d4445834d06ae058205ac0a1004209e414180b5004e0d241ab8928816b009c34e88ba8143408401080b5050e09e414180a1112a2322050c021016a09e4141811f050e028401381ab06920cfc16b8855111e24242dd8a15123210ac92a411f804e0d541758026816b009c05a83550696058205ac85904ee0284013811f10be1b041a4833f276a065416b886b010616ec2fe8b39142a222439b888108f21fcc05a4277814212b444084ab1a7621f2076c7032266104c0bc85a508f60eca050c0ed014209dc21080ed00420a0c489427781da02840108279004e0d2445e81a9084a23120b0c27710bd03b643980ed110a02842f18409083a2202076c0a1085a107c43940a18142172c076816110be225c16b416184f60082076c021050e028605080ed02c2009c1428349004e0cfc484416181da05840108689050622ea0b0c0ed0142009c3448339116d03b6050802710d603b442f833904ed03b619f80268143216c1e981610042009c050828305aa03b41a4891885ab009c1a4888e81db216c013834900420284141885b044606ac42a8405118224a2050c85b07a60584013802110e6220426780a1112e03b41ab888a81db21b442c811b032e009c192802106ca06e40da858905aa1fc443380ed0e3d225e1b786c090b7216c44b885f260e09da44bc02104f20a0c44ad30711750f4e013802107a609dc44a828306aa22ea44ac277004e0d5442f485b910a009c42d802082c300840138161110a216e16b8279069223220b0c1610812178e42d80210bc609f4360416182c210262048a1482c30584010825904fe227a344c2790041017602e8dde826304c434492f908960c7a449c85702b5224603f85930439221e054802e91070d0c1088c8f0a3d21fe02a838a90f7109c89348798d9a1b2c0e28001031e442c07d80f91c3e078a43bc51f108215e22a9c551036a14dc32e91392416164428f40df8aa6450200dc01b01bd05b600d816c90eb006c953487180362baa434c01b1609211600d88448d87006c36143e980360fa2432c01b18f515a600d856883bb006c0ee412b803604aa431c01b220d215e00d926690a7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11b21bccf6d076e3dda058c3790162088c66143798bbe0de246fc6911161236e76f90372082404c8a291db01690de6058822306f2337c590477da3ca199c31a81e286f302c411188db16421df40d283670162041c1118e8d1cda48140ff864d1d6a04341988379062208f406a48db844602c4590810706964aec11180b116420694083803f029201bc398807503520cf40b2940b03fe156c2c7c41b0b1d0df61be8fd722fa3de219ec5e500e60cf410c45e38bc646ba469c3e322650a3e9b9828f243d1f5e75986491d6d150600783b2847b317c0bc823c84cb364c223423da732143c2a040b18446236c66f8165048602c40188065071600fc11e4243803a099211ec7d7048608f446948db8bbe088c05891c891a7234c73042658026099231dca870c76147a058c5df0161235e7b583c91edd235607c8f0291a7398c1dd8e6a8ec71d8c4f948cf888a120a3b1c76314211a1e343851e919b43cc32490ee8927124c39648c988a646ba45ece870c8e3a2a43ccbd707ed1ade0ab8c4c8c7330b461a84ad15010d3631e86390a3d02c612c8021020e088c05881ff035207440e788bd10f2337c0d484a11cda0964010836d020e088c1a6833923521adc15881a500c61dfc03d802f043e038406585070a2e33b243cc03f029245fc0d288788943280c523429182561282058c2910162481473681ff039e1cfc13188c91d6a19ac1e393150e79232612c802106da041c11180630226043408a80d500f60c4c017838f1e6522fe10f867f8a2e0af2058c29104b200841b68107044600fc0a481ff039e02c40ab814f01ca22f406a867f021a2afa45ec0ab04c6163e50190b28527163c07840b184b2008411180b118990a4612c802106da041c1118c470522481473681ff1d1a073c13186490c9a018c39d8eb5262a043408a80d50622215c1ae91a915d90a46111816504b20084083803f189a387c431814f003e07fc0d1867f052202ac1318deb21650a468ea829105251cf639e93aa914f09dc16547739cae393c1218eca8d37211434d4293852627e2382cf6d078a3e322d1c5c10fb2291410f44df80ee02b2246c89107ed089e113848d210e192c83d448d8c92193483f43c1891a418c1e0905a891b0ee41e3906a86371dcc5c290730776419a15dcea31fb508fe085811101a908ee7978e82844f40348058647200d07ee50b86d103f50896038809882ab009c37d87590bb902c6058816527921f62083c8a7044e01cc11f8223044a00fc11d92a32576068c50185bd226a177c2f091b310c606040bc818725d21b240838155022e29a406782c684cb007c431423b914e00fc1138073047e009c111826304ca0aea112c22525b505760c0817902b908e636886c70ccd089e11282270919089618d823d047208947e6823b1d3208fc11184df0b464c4c83245a3a5464ba483683b720e9137e039802704c6099401f82bb80a60aea18dc23f06364a8c11c823d210a41d42ef83bf0792280c836907d08fa0ac218dc239047a42141128fcd04763a6411f826304ca0c6c8329075077e41b492283ef22650c6e1e2907485774aec0cf867e84830aec28f4107807e05e4083840c844f089c1208f3e857320248f587050af108fe11184df047e01cc10c92bb024a0c6c01f88bd004e018407c819f115908fe11f88bd0446137c45f85a300e6086495d812506360ae40ff823d20ea23248369313076e4192464c2b3187d0ae601f80530571168e45f937488033a4c74884011d290ae62d180730a1e0ae410c44df917e123426f88bf8472089c12088bf1e7d231613b93209187045408680d48573009c01781e302520ae418d48bf84462e840398219048208e467892bb007e049418d819f044608640928027086a0acc01748bd844609d440492de9177215c06a48b9818600ba45bc04f239922d62e890ea916302844558098915b0da415985f7005d22ae07c916e914f2e84652480390064c0a445c9af13560bbc4dd48899116222244fc12b093d226e1368b20913307cc9814897849a0b3a44ac2d1120d1a6e99e82ca8d331a6c34c90f2911f272c13e89f8911750042108b2691134b544db48858a1e34fa440c53323c521f66f08bba8e4708ec391487397761d0640687408e4702bc01a872310e521de082846890e700d469e486d80fa01e426b486b9e9a079c7d248678b6e178242fcf4b03ce3e8a42dc1ed03e63c9a42cc99b073a267a42ac2ab0afa153482548419f123e1434d8f5a85d70bac215943286330c64110481b84fe0a545b543878b0a0e1c29585e91fd645da1c0c369070203c23eec3e709391f4e73881e91d0508de79d8e69046e3e523e1c12d025200ba3c4c6cf0bc11dbe574842108562b623adcb9321711cc61b580fb01a91c0e24087030c6a0aac0fe866c8e3f4c6435c470f8de2334237ec36d033e1dfc03188568dc70384074840c8dbf15a49ce4279855a0ce413c46dba3860fda10ac215025a493c13744ef8dfa12fc27746d5834e03f44ef4273881a09ca05ac5e901691b360198139228518ce319847f0cd11b0603d80d48d3b19d4197843083430684092833d02b1017672d861e801f003c02e4553801e154a06fc00f01bd1a260078876871f003c1c7467f801e1d6a337c00f18dd1826007867e8037003c00d45a1801e1682198c00f066117e600791248bef) (ReplayFast.packedGroup 6 0x242c0dd4913862a4d6415e49118b220e3a0fdc35703f5145e28785070a2d243e13b88e6921b0d2412b490585322412250c0370941242e01a80391ca5242643c83fc8db71b6c128449387ee124c1fe441b88360ff2482c29713f121ee5178a9f154a0f5c54b4389a7422b6c9d0887b0711240e3ec82708acb15942b08ad4920300c41de427591be492413a48ff82ee0562253c4d9094d0e063808380824f05e4093430983fa0c2211ec26304791c3e215870e889314bc2244875a61221d2434c50710d11d5e02d87569093016c99a4837814220da3c5c0a10f150a7602d829c8543016c150429f80b60a7a39dc8490e7523f60cb91608fbb04bc3ee421581460852213c427241118be02d862e876b07141da41298252357a47cc035242923ce2148c9e8b331bbc2cc459b8492166a476c0cd25ed210e0dc884290534fbc4144759804e1d6246fc05b25d5233e58d8a9d052a26ca120c129048111ee23d8b9f05e22faa458cb6f11611b6e18f82568a2f145c36d48b1959a26741418aae85130a241fb430f85960c3c16742d9802a0b620b2c1651f0522ae567839d159521c652686eb180521ae128822104a20c3412b485f83ea40f2427d3ef109d0c865718abb1599084e10982508483009c120832090b7032c06a42858ad61c044388284909307b4000447788ee30b239dc73b0001205653b82f114bd1dce07081168eb71dcc3ad480795862adc1778ac68ee72f1c19a832915911d6e51f8a35146d0c7e19f8ca884830844120831e888b1b842224105820a11aa034c47900d11cf642980f08c7718ec07843d7865e0f5a359c6fb0d651cee0f38cbc8c3f187c08b472d90b6217a395c80710d51a4636986b28c3f198416745a18b423d1479281f11ec116862d081f703d23eb2300c0e901c200ba2f6cb4516460bb4589431390ae0c4a1dac0010769176e5988479165916de2ed91691c0916867ce81eb2015163e095849c8aa74b9451c44ef8af6187a1dec75b077a17b484583bf21550ef65c383bd1545128601d8e4e892f0f0c8ac44458e5600bc2298600846b08d4123823504623f2a1bcca3d14660bbc51b4235846a3cf219ec97d234a08cc1228f3e86271f0c1ae43118a0a144430f428987d6125c1fe4217a17e42941dd90ee831f1b6482540bf81f200bc05f811682db0de41de83c31ecd05969c48f6a829f17ac7c541498e0205b43ed85dd0cce041e2db827681632b0456b82ef15ed016e058814900b64edc424405ba60e052405080b1020e088c13a836d0b7a053c2b587010ae2059473682170cb6168419e818f0626016c131819f0d81085e11181070162052413a814f02ca39b4380856b0b7a0db410b91350aa619a431a91ba842f05e40c380a7022e010403241658b7a0db410b831102ca23cc8fe42178b7a387c222414f8446041c058814904ea053c736828904c6085c1b6922d118601ec9bf42898292088c13a9135020e02c40a786e3020e088c0588149245a48ac736830d150a0b2c1a1895e842f088c08380b1029209d40a78e8d05123ad410b864b0e7614dc8e84309806238ec1d142898446316414442178446041c0a4827506da48fc89a8179030e045c02084ec829f16f470f8691029e05948fe91350aa248b427a881482cb029c5ef414f807e22c20a4c14f02920594184821708fe120425081238156048c96042178162052410b84b383fa4a8a10bc3091cda059466f80b10292053c0508107044612840d384ef03460d7410b83270d850c260b280b102920db40a78107044612cc4768481140642cc18488f30b4248fc13388c28967088c08380b1029207f49bb8445807e237a20dc4b5245d0cf61b6827104da1684051831286230db4259826c82cb053c11181650352344a147c3f707fa12d439641658292053c058816503fa4a8c2504165844605940a4814f0162041c0fe8c4d04da0d043298d048293053c1118b210352088c0a78b2119be02c4111814f16420d9c0838165029239b444881a50ca623e425093990622106c3bf8d4e8293053c111816501622c841b38107007e052419e81a506964aec03a806f0efe353c2c7414f829e49cc0a780b12626088c2bb856d0ae607f4147873d226a05e4083923f254622ac467848300c6044c206877302b602cc22284c30c3e23f2467c14f01624c4c11185770ada15cc0fe8bf1051e1cf49519135229a02840318113081a1dcc05988cf235223fc1fd48cf842e233c28f48ff820e088c1ae86ad11fb4dac39d48ab829e02c40fe86b7a26a19be0c381790dc6045a147c1070446453489a92a3030e059412180b12626028462686b7007e006c20683f5119e470a10cc6f123964bba0a7c14f01624c4c111848d1cd9054e0128218829f02c42bb85730ada4c1c97f828f00c222ac9898223020e043497f828f02a6055c0a7803f0292020c05081c70bee19bc1fa83e11e06147a455c10702a6179601f80a1011e22aa147c223020e00fc0a480b101064aec2f2806f11fa3f8423c8ce9051d23f608988c32626071a47dc07b043d063e2b58381031e0d7247cc0b10446194c88d48f78dde1952343c5310a6a29247cd45f98a6e1a9c2fc432386461a0c34348f3861201cc52c85a091db0db48fd85c709670c242d044a7896612b42538a8891cf1b64365866891c718fc08148e18a9e48f20c4c6dd0312)) (q (ReplayFast.packedGroup 6 0xc47f98ff5076e3ff2535c1fd14cf014c5ef495980a60192088c11112b1258e0898ffe8e8b258c48b44fb9776166c3a284fb26a129961bf850518fd298603e88c294bf1bfc37d91c894b319d41978c86926f14dc330893712bd165633d859494ab098c1274a51849e071c49949378d521a942bd8936949b12848b9475188be0352357c2390d5d155e2ab8750949700d49a38a2e8c1714cc30581c09493010408b49cd939a2d7a326cc1b0c9a192c7cc44ef8a6e03c442984ee948b4a8c8d54a4191be17f45904a3f838a4a8a51ec063081912862b384a092e314cc4b84a398a6614d480f4815902a220251ad01713c23d32519cf4f13c24062456c53700b91a46365869088d744fc23588ad196528be01a81be8c1306dc07c821f043a10343044a1d8986057a4b2c017003e0192056c04f0159118e0c080d080bf017c231896493bf130c35a48ed87e61ad22a3cf8b21e60924758445f88be23220e5c54703951dce07b8772914714bc52a8bba8b2344f447688a2875f14bc4ef4129856604a218cc07b0306164418c43ad875e0eb40098fc0942f112c1654a158d521a940c14a0997da2ec41778c348d0f1a1c7b9405f836a017c0174a018cc215fa4f7c7290556120a191c2c1064527a61778b18917f01ec0638315117d203e295880e8ab33cdc12d8f2685cf0acc16342e385c60b9c2ac92268437086c287939287f703341fd4731a0a23b9c09c8e8a8c270dac39880c70c25279632690f88cff0c3433f936293bf277c7cb852b1f31277e29485250a463e6a309c07b0c25276687790f121b63e1c7888a8d1fb524760e08a531239275e06a80c710d127365ca8f9303d23eea068c18701a2221a4e4c211049d245e02d93f49227073495149039376016c5928b408b47028401785a30131235602d93f891732c1c5208afb07ae2c0242fc91710bd22b636c826e913703440ba81168483009412082208abb1b242ae48838cde47f226fc26309bd215e61c82ce8b47215c06841ef836e168a004c1ef001121a603d89128fbf028448141db80ae076a11ec18104791636050886884cf163413341b9837222e2338c6e70ce1147628e88d48bf31aac2fc45a38b461f7a1ccc1b9115905b61cc888282cb05b40b244e1969a2bc210cc479043104ee02d8b07137a0a1c5a14137827604da119c8df113508b6119822d09c1099e1339398848b0734394422d848a08b473b42339cca3cdc1198f5a93674af40eb86d9109d268e14389e688ef1b2423b499f93ae27644cdc64b0c9a43c24c4c19b274908565308a8105de29ba0eac34d03a9078e15e821503c525064a0903092ff414c824864720a1160617982f113a90ca62c0897f13de0ca44c749878536292a4bec0530715077e20b8ba503bd107e507841f14010d6e1ad8033007239921adcec7006a395209dc13b06b506360c68c0115e9076e13181da92f3121c50f483d839e20f24bac83d03c50f061e09068921745145ea88f3878a242a477c88708311e164778a6b11e61e124b9c20b04d5234e017888711a5259603d896492e3182c0de496f92d232ca4b6c34904510c16182898692d347ec4b492450a0a3dea2b4c569255525ae1948bcc88af341c22b413b827604f472a426b881a09aa273c19709cd162e0e28001036e098c0e7820b0b15077e20a84130152077a4b4d1fb248a1e2c669826a925b06040bc8158924710ac21489a2910f02944434815a63618322aec6cb0ab91b764f98a13066a26122a9ca7f085a261224cc55315bd033606684988da3248c46b463b806e399223bc6d10db21b7431d406980d211da38fc71f26790c7615680bb0da20c72251c86509450de640a8378864311ec1904815902a0bcc1768a648d171a2c00e801f1259259e325864d1d79216e4ff84ad13011bc65f38bab05de30b2327c6f11eca1bc432746b190b613d233ccb1f167e0bbc58740118cf21ac2007c00f01aa0044052802e92cb003c06a8077005d1d6637d87590bc1258e57e82ef15f125861a6904a92bb2c3459882ef163513de8b684f68d8301dc36047198e321d1a428c01710a123fe1fe88ff07ed256e049808f01f1256608585f7252125560cc939a929b161c4a649538b0e35d24a8c28305de2a9a4a6c52f1bf6070a4a4c57b12bd22be23d88ae928b16f443a47418a5e1d040df48ff87be13123c2c78511fd25068198647206917b62f68b50927f237c2f0416b85f205ac0e041078ad6041c473493d93ca3a2a49dc70723e1155e9228556926b06dc49a447395be11cc56e493997ea26922d9c5b311f924de26a851e8aaf1ca41d68e0f0aae0ba249ac277126716342c8818a9263031c15e492d8266003a309c3150265183630984f90c1922f645e8e8e92573f0c81f82311e9524a62558a1c91ff23fc5e5832f1805249e4e490848d171a2c1d94925971e0f0c8894923878e3e1a17fc2ff1211247e7c38ead049243ba0a7c14f1e8124762999102867b2d3c19e48ff8f0a29da345c68b01bd16de2db83f682ff05fc47f415182a2052c06a49158256128a42dc6a709a9162e01780c7818e216a2b2c56512290a4e2c5829292333d2c66d9012922f07e40f98f8692170edc782485f90be3d2a22bc41508264b040bc818708ad23c619f88f08acf00f448545658ace15945ff49158aca2b4a09bd0711d5604dc78741bb9b2e) (ReplayFast.packedGroup 6 0x862317c6250eb9006e07d801a835f12b40d746118fb6107a2eec0630622502c3ed923502060b045f7441f80021bec39e85dc880f48a4926440387da49da1ccc315086a0e621aec6970c210c8e191835c857305f43ef8228811f4b04448808e84830b3c12093151dd5090615c824100a6009c0fe82d900623bb41dc8ef31c6e1502120c24105733bd41e28ef0801344c43a780088483090477683b71de109067678ed703da3b0c31787430e9e100c77b8d4f0a9e1ca4203825b1da64f4c15c82410eae22441cf8eee880f4f4c2a78ed7057200c402d824114821d12120cec31dee093c12b8bef187e09042c98eef073e17547784241804e147c11086830481100e76782592546391c9748eec874308c46c14387874226e21b5c0010cb5019e033927300ce1024458930700cf1b3c12c841f00ce3244216842106d5019e0d18553083e4bd4033842d1865019e20f81930d9e2ff4033840318622fa4373833506ee00a49de8913070d100e216841e80cf107c3678067085a107c6128d3b070f108460540678f1e208c3c987b10e721e345fe8067023a19cc255921b11d647141e88417140e1b9c216894717d2302c1af8335080e100c95b88010c4a0e1a20fc0010dc2282c97a8a130346261436781a7083e4b0420b83d1243a1f943ca86d70e16324434546d79426261436e86d68dc334ec20f46d793e606545fe883b00521d8c489841e8d9f06a4260468b92ae1a2a1b6d27309be2dd21b5cb7f0246302a1b4c20912d10d9e3268c4f1e99071e03080630f85055e324838081b71d2440987c480030db41b3800102ae08a2000c0010dae1b3c1b5836d26260dd2000c0010dc2095c04180da8003000437081c701060da41b682511a0e22340e346e18dc21b3c1b683670bc22c82036c06100c600ba000c2bf00021b84367836b06da0d9c0368cb9197a0b4c2f085c880db01b402d873b13c1036e06d81c68cdb13543364415910e1052467c477020902d622880b4918b09fc5b88b470ca22db2407cb7315ae09fc4ff46118c2213fc40743c199820f02308c52b0c2247bc1c148938cde09c2434c511166e07823fdcc5506fd044606d81108f9f14b48bb459188fa164223ac0db08e9040606d810089bf1c1c89b44a18726128202bc05709bd106e0658868833b06744c442ff88360bfa0f1c01d03c51ee61c9890a8d631aac358478985e625423bec4ad0b1223443f982010e6e260c12841d383a61802362c08308150c1e16b83068cc70d8c37386290d89196e360821c888b02b422245c588c20ac22e1cccb0ed516fe0cf88928b4b016c46745278b4a3e1c2938f6a8b4b14a429a90a28b2b08c47e345418c020b3a13ac5c30826153c2ad84170a8207fc13a45418b8644cc0bc8413082e15042a785df0f9e08a22a0c5c30826156c2a781fe84eb09d4549450d8f723d42263d33108fa280a253c2cb04d24cf21c0c3811e29103612489e087030e042068f0087030e0478f8f15094e0f2478c44a79e3e131c72c8f211e2a173c2a085a507e63c6c7858043094e0dfc282850d077e3c1c9a693451e2e163c2438a1f0daa16522d2cf1500aa0efc7834595885631022a0c4c707de3962263cf150a823c2c78f8ecd0a52131c39145419e423c7c76681f51e3e3c542e78ecd00862eec1df859b0e863c1c27f85870f96015476a83c9036e01fc78c802f01660dfc2829345269a114421d8f16898f3b3478f81e503d625f476844a78702177a206c3c507023c7a1dac24300c90e06766838126263c0478a8031076e3c1a1c0cf2103fa4c4c7808ed10c5e1d2c3d0803d07290dd60ff83b528150d162538bc4851712b449442678e021df20c4c5c10b2905ee380866882b329d44c3898082af1b843c440db82b2044c02281571982062406d873b17fa11ca0acc11301b6055c367817b008a33040c4873b0b4a17120abc15703ca020c989806d0a861fea0abc001038a07fa092cd11044100b60cf802d01ce045c96380a112b5023e2098267082900b60cf80a101ce131c016808f014a02ac073834508fe04941b4819f014205641ba86c70516104c2a08a650a1e0fdc1fa821d02ae3062145c0e705150dd6073808f014200b40ac83750cce30dc145841286eb039c04780a1005a056423f83690cb215ec98a904f088e0dd4145c125033e0d0414583f1258d0dd609283f70126221c15980d082b316fc2e188c482534eb41fb402d8252023c05580e7068a198c0168b208253023c05085bb07020dd2047c34101ce061c23f8125033e0564049808f02521032047c19f01ce04940ac808f01590d161a292b0898f131c4ad92c68703196c1c047b9877e3d221a6cc8f06990f764828a22811b45743a587250e861e9401a858500d60f7490c808d090a1ee2524c179030e292253cc179030e045a537cce900d1258e2a783d38a6e4d5a057c0af07a640047fe83c5077e3fcc7fa81ff10fd0f4e1e993131fe50f4e1658ffd0786258a1cfc52f00b60f4c31740afa00629bc80080af1fea0efc7fe40af94f63ff40578ff71e8629bc80081f500b645e44058a79102102be1cf8ffd015e0fbc73f4a7b9fe629bc80083c51ff90e7e53790011ffa0e7c1df8ff4873f29bc80090030ba2014c7a181f50a52016c2ad83b322b60e7c6594a798f4a1d34922866507fe001a53bc74722d62f82537c1fd2626))) (q (q (ReplayFast.packedGroup 6 0x132401d852d0f39022e04585010a2611641f985b088b3022c22c850b0a5614042898515007a45cc3cc87a5195e15ee1f884f08117116428585ad0af616c404585a78fd61e7c63185148af7140428985ad0a1611641f787e709e1140622c850b0a0216b43f685148a03116428585150a0216c401b852b172e45ca280c3ed083f13c426785151a4a36a43dd41c9899e13340e4418f892a063a1ecc79f02721eda1b6c3d90f664662199c53303e628ba0b0c16115a209fc5b6407980f215ea195c3b308220cca183c6491a3e3792107c0a100c6018436740e381c6337c10788b085af1b0c8cf420f841e2d2c07189c706562dfc3808577060e0b5c8948b7d08fe2dec35d916916e90cae0718cdf24ba271a107c0e3138e337c5b4820f05362dfa107c0e30e062df466f8b690dee271c215850108e211fc9778b7b0fe217f43de85a70b762dd404f920283a730342f0416d86ae2cdc18e816d017503ae256840681c7271c0718b7508422e04010832b16fa03ac2e5930716d20a54557805b11aa30341b68b8303a6293c4df80e706aa17742b9885683a7236446e89c7004206bc92a82ef16b62d2c19f882d041e074c5b1436d96fa271c0108611083e157c429862111ea086219bc3570eb10cae0d488b108121302071c0e301d703ac26041ab86920b3a075d2fb00b60d2457f40e38b760db45be88310b76172c4e38b810856236446e802116d20a5455780e326da0bbc02d88d516962cdc2f081ab26f20cdc3648b83137e02ec527925516b5038e5b485bb095e0c944e38295155e16ec0108b8300b60cd41958aff149e2d6c9bc85e110ae444407180eb100a0154477436d8cda2dfc1ff836c8cdb19b40d48b688cdb0a6c4e346698c3a185c41b46678a5e349a318c8df04de2c82304d16b22f117e63f7891c8bef290c0ca8193135d000600089308bc70004436457b800229822b8c0010d811576000893689df0004277405f8002017a2a5c001117d117e000845e89db00044eb44eb80021ac226bc0011291003e000800e89ab00042f144d1800224d225ac0011265031e00080c682a300040a8447580022322149c001052502fe00080be88a700042fc423f800208fa21ac0011185037e00080de880b0004344438f80020e3a198c00106610f0600085f6873300042bd4389800213b21a0c00119c90cce000877e8633000426b431780021352173c00109a10b7e00084528557000421a418b8002062a078c00101e1035600080d4836f1c1c25a8c0e831f00043a841498e0244dc2ef91b30aee2ff40a492e9085e0a9c155818f157209fc5a3418f831e2dac5b686bb16cd063e0c7827f15961aec568418f90362b3a0a4c5df236602842b887010bc21e5c5fe89f9226e27c44e18615166e18cc4ea833313e905164cc84211595024e049824d05be063c02281b700e60514300814905ce082497d811300a64c7c1158c2f0eb60f02173c149028a024c12692fb04560a162ef822884572a144af41498292063a0edc0610c0105160c78145029301840ed41458002063c03981b7028a1984499865d0a6e195c070828504ee0f942a588930632113a0a2c093028a093497d81b70291076e03981b70c01051616f818f01260934111820906a20b0c8ef8145185e076c029810f08e9051606992fb01061d6c17383f1082e2ff4115838914762bbc0a28af485cf1904072849921023d7c8418529265905260a48228831f024c126818f058d087e26283f11229063e00081b700e600fc07c818f012609341a081170cbe1964330831705ce0604027821f09da00bc05586e103fd0c5e0008209062a0c5c21a84ed10860dd21a0c18f012605e408a82e704220c5c1598001007e01cc0db802f187e014c30d82770c6219b432e855c85cf17d401f818f00e606dc173802f057a014c15542e7a62a063c0498965003e17d412680730106186c15788371a32049452881fe831f0b7c049824d25f6088c03981b7173a215c163853b0a6e063c0c881a7012a045417381e500c200bc05982b3055e033c68c8341233621dc3ed839b0f0a09044018f451ec63d842e893bc86830ac41de42e7831e024c12688570a7614dc08a8900831f024c12688570a6e2e7404a80010a120b1c03981b701f20b9c102818f005e031c055821e831f007c1218053031e0af2173c00107310b7e04b8092843f00040c0805703fe13b2049c07327a201cc04992ba83df315c8c88c29095a308a049c1ef173a341403980930c120d0417341ef800201cc0db861b04ce067c4ad802d01ce07bc08b8911043d099e03992ba840b0004360822083bb248c4d0842d15dd060e66f8001030618d4373870104ce2cdc16f80fb0556028416786190c361e5c27581dd22521404142916f00a625f45ef82930d0a4f720eec2670dce060c16786610e02028459b861b03b9060e00086350dce1c048ef82af166e0b7c15580a1058603a407386670cd208148f287bf0ae2213499c8111047e1e5c2028293030621949ee46e7a3923e9c5904267a3be0b04155863504ce4ca42d2426780a610bc1338b208dc30b1c08182b30249113e000810f089d1a0e00a80250d051a2e00a868a8dbb180c16644078fe61cdc3f88781080e081a36bc6170c3a147a367c001033e22ea345c02512e51a0e41e887481ff4ca40e686d904e203fc51e465b8ac2) (ReplayFast.packedGroup 6 0xec419c85a500b60f9c8c78b3d19be2d042028b110ca226e2202c5a504f20ec602d83b114864b242d243e7a60e16921d8c5a5260e169466f805b051a2c541e68b3d08f20ec21e6c1a90b490ec62d281a500b6232c4638b3d22c6297c2d98b42874311fc158436d885231b21b5d0eb0d2e43b2195c6a50d5203c2191c06f0bbd03b689980a901d90c660ba8abc82c3058444789a08627253c8bc42ff834a49e2166c0a101fa466c08b805505b2211215ac5c717190a2e39f826083b70cfc15a82cc82ff42844f08f8282cf14bc44086950e3101be2b9837f0516059c05085cb03ca01bc02d81db215a3bf47b6852f00724e7c3a58747232645ac1d091771fa205fc84b41db80b601bc14581670142172c0f289e11f1e3b24296803b22e64b4c4a987a31efe3ce4399817f80fe0364059806c80df1164037816702fe028467483fd07ee178437d84c507ce076a037c17f014201bc112c09101c20114030802e80df0114948822500de0c620bfc0e705fe067c145930702ce15dc05081e5022e03ec4ad817f1d6a28d41aa895c85ff15cc1bf428b82ce33a403081fd05164c1c2b9856d02ce15dc05082ff07620c4c2b442138122084a189c05b0bb61634a1b42ff8aee303403180610ae6059c050913711a61b2437d802523364d0c4228150851715dc034426780821b7c4678055108908163a484ff22bd072601c81c8830b06141458a210952289a0e4c8810e96464c3a187cb0936119c255914282cf4c4c2b980d100c6018408a810d02ce07241288571040a178438384af03fa099c951825107fa0fdc28b83df28121312133c57301a2018c0308115021a059c0e482510ae208142f08707095e058c2bb92e90a2e087e17f8a6883930454030806301a215cc0389313040a178438381c8840b02842dd85bd088907260b380d10aee15b4257806300c20284038802f02c64a6404b81c909061314221821e8393018c030802f07ea043408a811300c2120c0a8846f1eae3ccc195416782c607f482580d108e215dc2af93070226059c167832500b6074c0e48707137626bc44589ab136e4e6c26e915481af035c09a8266839307241028955084210ac58c84df163d0816210842b1656137c59f41c9884210ac58584df161d059e08980d1059e15dc989814b0aee120c228810d02264c1c0b180d103fa11c42af816708de236c1cd8c7d148a1784372805b26de0f34445416782260344031816703920fdc5c482ca839301c49cb41678226018405083fd07ea0fa40a8c0cf0595052e38381d2815b02b421a40d19c6e198429b80d1022613d45428965045616e42a6885509d6134c15e82c681a3198406887070296116426b414b82c615b405086610a6e185c20240d18ada028433085370906059c07e806302260724684845909ae4d0c36486c714d2215c7ab8205029603440a842059a5613120b3c16703930db425841679c6e19840899307022a0184031848301fa1ca42b681e5262a028423885371a12116426b934312be2e741b686e50d8e29a40e48857148a0c941898223067e0d5410281ef04a228cc04180711e06046410a81670de10c4e08a80a109120c4c1b585bf064512c62b680a10cc214dc37d840509de17cc63e8a6886db198436486d906da135a244c0710b4511de049896e88b315dc606436d8142212c25743598cc218ac3298a5d0ab90bee4c3877085d30df46558bd48043096401087d882bb0db417d861706b2039c16384c301ce067c1ac92652382057453683c1000200fc414805305d10db61ac836c805700ac3314455805619c221cc02b27d910de015930a884700ac9464173805605ca20fc02b108d0f66015880087571aac35380f08733185c30e883e870f067c0ad8c130302083a1c1c387085610b459e436d81ce287217dc35913bd092e5508c3b14b507260308063113d04f675685d11d5d032629b83990a3d00de0f28542805700ac01f803719820794336805b13c2145205ec05b19b500de01b8454811702843004037806e17742d883b9084501c60378071086900de2ee808b0b6200dc29b83bb0b5d00de05e87a90f6a022c01b84890bba16c401583bb0b5e198408993430b6a1a342858459195e15ec2d640bd8bba16c404581c90776032201bc02b006e011c925808a806f16c41dc80bd0f321c443e581c907764c1401b40bd8996133405e8439086e000c27c9172817b1f343d381c9017a0eec01bc0370776072404583ab1c6e044c64640c98a3638dc2d740bd80760eec3e687a703921f543a6802b017a34740298cef17be14d40f291e2817b07240158a6b072a348201bc02b1a2a29ac714402b811600ac2da80370586146201bc5130a1600dc04580c9016602f42448637083d0326289850b006e022c01585b5058a0bec125866d0a5a14546ff8743083e1f2c0648b030911032626584cd263900de01585b5011614042d6866d0a26132c264813d0b4e12c2015c5130cda00dc26584c90a1600ac2d683d9072900ae336802b0b5e03241e38422819300ac2d780c908aa022c1c184890cda17cc1c9845b1ac20fda064c3bb0cd900ae045853707061224289866d0a1614b42f984cf09960db427886371ac200ac0648c0707c220fc23b851f0aba153c23643838a2619b498287d10f3e0e0c285466d8b62177698a808a8a030b1417d44598996)) (q (ReplayFast.packedGroup 6 0x3ef402a90c9009e004c2768ebf086a018408a905903d20c3c2859313027213d421e90f521e60dfc27c85090b2211d2187d05903d20e0434390b523c603743a190f50e9e241c16882d3015e17fc187450b802644048fb83ed21e613d4280c72321ad13ee08984ec89f30774233876e89db43cc27690fd07864c4c85a44ed89f243f20f3c03903ce152402d8441273e096412d87431fce1d3c44a84ec89f3440c1e490f289eb14bc57344f18df218643194089895a16cc044820689df1a9426240098b0e2124004880a89d70c943ad82cf058e185c15e44e381ce1792181c09b0d8a24b211bc30320ed08be11b822f0462092473c44dd8dee21c226bc02f039e21d2269c6491f15134600989b289431c2449f433380b60cca019c4a1006511ae02d889882eb06040ba4177830e05da234c3931499117e235846880bf06d402f41e3804a078a1a6c0270699105637c86ae85c703ec171427b814209ea0bac1750a9505de0bb845e88233b1c0fb8f10868b30ec13c4185830a10b41a2416da32a18f40b6440784a209e2116cbc111ca2f920afc6150c3620da09bc13702be08b452141df83be30ba200c33b25f5051e7db8fdd028e434219ec6090e8d0bf67d7890721110aae17e83f6845f3ae41178fe28033265c561829b1589005600c80150026180212ac05b1205041e050896505b2113a056c10700de0b649898701226e1c0443391b3051202b2113ccfd206d041e38080a1020e1782108c211007a00d474d42118c763daa0f8c0a10829072e5208278825f4b041288d3f0422101203ec887005e01f489940a98152104413a83b281ab21ac1c140338ace39840198ec480fb01f406a412d803610ba08cc05b13562c2414d8b108103101c47e400f801e4c54167400f80861dac2908505262a4c4c07381cb0226089c33580e105920a8c97d8043001e25f42d08ad5134a177c579400fa5f6042408780d3004e079403086010bc615c41fc8255067a12942fb8a4313762c8c0078119025a04bc0a08b1716764abc39a400f8ae2095419e8027001e02045958421053610048398f5b09f641d20e5c0e700864c5498983ef07e623b40138113021e04240e582270cd649dc1e081810c7202fc840900920e23d7c03088b703ee1dba0e5c027021e04241e082ab0c01036e06d888081a30344500400b8ece1d3c16981f10e2a002c0e544458a6e111224bd119124d0a36330828d0a9e153418892f514d10f960ce835314e50f8e0028bc3092e0f2480d414d92ca09aa002c14d000a405a1cfc07f1a7d099e02983e50036488a002d039000a125a0a6c043029a1daa002c0052626405a002c0052099076e5fe8a02800b0534002842f03fa006c1f24005a07217541c980a1029a3e947a69023000a0e7c2a78d4f25d23f14818844507c210441f192a31a0e49ec8e184d104ce076a267c52f203913362a8844489974ef45f48c3105e62b8407f84c993b6283a258c50f0a0e1112257c44b0e524cf2255c36f05f10c5e18b84448953095c13c449b9a0622020e4ce891d0a3a3c0e48e5c8913093413c44678b76332222cc039048e4cea22bc23112990bb649c858105d911162be806f0af1108e299852b1f291016960845686a314ac306860f0d2a17a486c43098a66309a181d0750d2a41c2121c9210afd06460f2827882ff4cac2a3817f13c2429a0bfd32b1d6200d42a390f10cca43cc3a3916b17c2434c1f68eb121da151c01a90f1265619943a591930e4a05fc1c0813925e505fe2a390f31d624cac01a90f10cca494c089899e82f700fc12b401b880a006c38e86c902f6412c1848a6e803701bc00d93130062408a00dc71d0e1201bc35b85a50cde16f4121871d0d9201bc37d87090e0e1b940bd91fd2466080410583a3246a0a8c050801b04464c4c4148601007e49e40c8830300620d44960876f02fd0d460f98c688607095c1928351084611149d784e30fe21e0496b83030236263a222c9f905e62892211c9e705e627b21a8c9a112ee269c4cb80eb11f905ee1a8856b084618d40bd84d11105108e1a8840580de16f41d183b5149209c21f3c47f235d0bb64d289fd05da278a1ebc52f0492292a1e6c97d185d0e9676f83cd1db20e941e693131db10f4e0378278879b016c1c983cd076e07940188eda879b3b644f08ec0874b010c1d281e50763256461743a59dce3b7c2eb85df074a0fbc6088e50874b3ba476f85d700b63b748bc83bf10163b6c3d283b11ca20fcc77283a5079210847718c810ff63b821d8cedd1dd2148c76f87231d810e9676e8ee50142010c1e483bf1dc63b6c3fd80551dc2163c4bc428d87a601bc27a42798b4a337c02d83a513220f3454f819b0762172c14686ef1526169446f83d71e561fc43c083e706f609e49648aa5152e21ec52183610cea0cbc90785cd0236108c31083d887cf0ec402d83a50b960a3454a86290762016c1d28991079a2a7c1eb8f2b0fe2172c14686ef0b4a0dec97d92c9154a0ce454b887b0b9a10da1ebc3cd00b60e9454f83b10b9611e414643a58762172c5498259051a0f342d2805b053226dc23c85630532016c1eb89ab05e20e941bd8835259226f43fc88fd14850f5e02d88610dde0dec13c92c9137a26b496e8a43023623f434e83d70cee1fc430286070b9a175421b862f11a10ec62d2805b07624c1c55043b18b4a) (ReplayFast.packedGroup 6 0x794111817301e603bc07a8c1f010a04fc86080d30daa30aa042c9471296021c04287171c561cbc7a280d9074a050416284ad06ce11f461540f381e6085610a8bac842f0dbc26542159d760dbc2604021a70200820ebccdf005105361a4824d1162028401f814d0122075a0a6c03f0299075e02986010746014c41482e10595074e7c390f10612436a0d9c1ad03663d02064c0c90cba11120ddc7b51b11066e2ca905882b304542b8806c82970fbc209412f832623f48b2808882330cfc104831c81d728444f982f31339020e2e5802b010603ac50882f3133a03fc26040eb80560a6c041c1a713e6020c04e809f01c62f6c960838d194611f412282cc810727cc033808317b6497448985c7258233241c680410da9020e5f5856105322b3492e824517c64df48a585d9240100ae041802b0de1020e09783210ec60284030808306ae03ac9de811902961a0c2a0860305362fac5cf86290cb5052e19080a1010603ac0dd41198642020c36586d3288e0c5c1bf86d30d960dd415a803281d701bc3e0861081071d8c190842b00c6018426c80a109ba046404185bd0d0603e404580eb06aa083c09084a5060503ae0418a090ec610ac10a85890ec6066c47480eb1782052c5e740838642046403784d909ba28243b1842b0336038ca05809d062226fc10a8589095a102c041828304ae03ac19f8bc082331d8c4ed93bd0ec60a6c26c84dd14121d8c2158beb173e123c0ac86290ac20d8c5d982190fe2180c1ec89bf0b5608545ed84ad250204620ddc9db0ec5052e1778b98825f016c4ae402b834604bc07192f514120c840a593bd00ce08543b1847b1a260a6c5f58b9f005622b40dd85ab17b60e8c95141bb82b20d8c31486e90142107c3c188e91782493489d82010546094411282ca82b319cc33a822c805715847c3854321464c54466899b21e217341e7868f0f5e00aa0a5c06f127504be190812f02964ef2097c2870ec504660c9918b05362fb40758bc08027004c00e81d7109d015e23e938b0d924f92019c0330132015c71e812e80af00cc96085df00ad00ce2ef8032813701ec21a40338066026a078c2fb02b1026e02b8099042e0ef414481fe80af074c5904033813200cc10b809b0a2e155402b80a1077a043408a806301e210d42b892e709ad026e0ff82168067016c1de811313ba0df404c80330496096410b81e503a611c4597831b03760aec29387430e9244c43bd81b102321904153816b05ee18c414d809b13621c9c4da4119965e11c4944888b054216ac21387bd0fe23cac33c847d02320a6c9e18b1c85432c2c4f48b2a849703c410bc5df0052074e0e989dd05d2085c1b7809906fa08441508a530e921dec17a82d10bbe337c523833718a2092a19bc2a10a860df2150c37d13ba0ba404c81f72146247c66d41d399be074c0f289dd05d20dbc04c83bd0352016c8bf86ff2592044c1508c3b165e290c1be8527042205ac2b090a31d5a037409c90db10f243a20e9c70903a50ba62ef82e886374f3c59742e98352016c61d838281330c6c04c8a670bbe30bc1744099866e026218dcc3b01310ba61748099077a01c401f8097066e25945338065045209ac10484d1049a13ac18d433781e20cda174c11307790a861508bd481330ba42ef83bd00e200fc04c805b03460e0a174c27903ca0ef40898071007e026409a80a100c200bc05982e8854323cc1c7429d94ce3ed20afc05b165e2c841bd92c9067206a409d8a43117244ac52c926c81e30ef40ff8113022a018c07882c70b16093a078c3bd044607941be811302be1d1c3b287490ef6277412c80f1053e0a7417c8561085a336c85140f19d76079419180f1077a044c111837d04b24b0466d89dd04460df40af87490ef60bdc1ab8355067e0c943a38765077a0a841db90a2854311c43248b9b0ac22ef45d382a114c619d4210843121122ee41ce847d17690e3e5ea8ef9077e3bfa0afc7c71b2e4c0c77f40f1867e018c1de81ff00a6044c0e8832313ba3aec960837d03ca088c05082ef01e2180c29982cb037a4cf43a587a10f72057c1c78091005e14f462882b70a3e160c7008217076f019c501438f8a663a7406d8e5281e3277417780f082bf020c14440f1877a07fc1448dc906ae0d5403183bd03fe07440298323258207940508091005e0edc13b86590cbe186c240815f0b820a4c078838f03020fd425184ee876f0df454883bd0226281c3f18bd4871f4d0c153838f10ca397a19bcc3b0646130217dc2fb14ad0c3e4e08b61050627aa144c3f704a201e428b812f0512015c21a42e98a4e0ba216bc33707a507a6340868505ad079e1a485da82ff05fc7c54009a1e23ee40048fde823f1744057c05b165d012e0258f9a80a3280c879404b80a2010c8fb84ed00a202bc27a804b008601940f280a1022601c41c087e3005d02be88190f3015e0efc86440af89da044c02884f521e63afc025804300ca0794057910107da1402057c4ed00a21fec87a838101723afc025804300ca07946564051a16a02bc0289102815f13b40898381216a02bc06e90f5190a43241db90f2815f07cc82c4051878a43ca025c01300960154028804f00a643247de854909f60e04187843d20b207a4989868723c61d0c3a7890705a602bc9aa81e71fce047c167443d80aa432488183bf21e50c3e27d838100a6)))) (q (q (q (ReplayFast.packedGroup 6 0x29c06888f107ed034685280a7049a3f3c2c38f6b18a202bc0f2805b1c0102be0268ba5185e0362026c04d015e428c2ef8c5101872b840fa8f6a815f02bc02680c30452090c05340c382c6157c852804d015e029c6c09013085e4c1c8258faf018611c40688113022a043485382d7079e1eac3d78833023e02b40a6861e823f07b457182ed0162190c3c4845504be2aaa061d013015e10bc7d781ed02c6013485092ab19d211ca026c033014e3dac80981e5015e422402d842f023e3ebc0de8549009a1d0c3a782fd26aa0b4c7e78fef0186048c19f824d1951048e0538f6b1df600e40f2805b023e06f43a5919301422fbc9ad909f019e01b2061c0af085e3ebc80981e51ed6016c08f81bd0e861d3c17e82d31fde0b44844804d0a924d547e7841b057e030c09141318c9605aa091c0a701422fbc227411d9876029a043c087073d03666288ae0815f00cc0578061023a0364844407584b2029c02d820b00ea048a06ccf6b023e079412c80a1014e016c01f81fd1f5e1a2c2a4804d01f2110406c8039021e3bea091cfcf03624252057c11d007e02bc2de83b4815f3dac08e803f202607cc12c908915c23144091811312ca0ed453380af0afe09ac04988e68247404c0f98efb08d61d0c3a78e4714ce3eba08ece9b1ed60964053901303e604740918ae3006615fc2af85cb003611c400b90a7066614cc3a188f90e9e0dc41b9939b05120bf2091cf6b20260844844803303e6096402d8122823b3dac80981f304220964844805b00660474091c11f037e1d0c3a78e4703fa3eba08ed2c1014e24847b5901303e600cc84480ad054e2b84455829b10b1029e053811c8243158413c81e50956311a08fc52f2149029e05381fd04f1029e13c88df023a047c136827102f2061c053807701b34a8c12c80a11ed63ebc0f2901325d2422472387530e9e1db43a1846b1df6005406c88451fde109484f411f84f2047402d806f165e2c840d4912b023e005c8508cdf08f2095208fc05b04f204740378b2f164206a4895901306de3dac0f290a70a6606f43a492c906f61dec521813b0b121fd43d6811f0c960be208fc55f079d047685290a30bbe047a08bd2c91485044610d83308103065c04040ff861e2d5c4d1830f179103d6073838681df074c78840e38cd6267c5c840d9818606e42b8826a815f01041bd80af05b2259413c835704524acc43140af86f60104032805312ca185c30e86190afe30bc13d89d2813f0c041364073a07e3d2c495824900e63a0a047c4b10cf6062a00bc28d022614dc3309343002e17cc1ab80d102ee028412782c7019e056200bc5f302ee198429b934301a201bc050808f002e2acc04f8c5309720e5c0ea84530e3e048408882c6813f05744284017811e14dc330934301a201bc050809f18a6005c9ae835907f9027e068806f0cc212e41fc83fd07be4c7c97a8453140604da047c6610a6e4d0c068806f12c60284047809f0b2601fc1f591a909720d0c098844300d9027e29b86612686027c62984b9097a19f494b83f5166a0fe204fc0d100de258c04785370cc24d0c00b935d09260fd42618850813b00d443e40898a6a133a043c51704a1021640681c28023004402d8c3b165d004601480af00222fa4042837b186502160088be901b203bc53f8947129606a497d8c2b0676034c5e6401181de29fc5078011042e021460f82a709e230cc04387870506038c4b48201041249345e6408789e230cc3fc8bfd01de29fc615809f0b1102161b78a0f13b6021461584510022085c5078fa7175a0ac435d92c11815021600882170902021407d8575199502161b784c880230044618808716ba004461886f3013a1e444178087183e4b4430186270caa157c3ba80ef14fe021410a8c33253e0d5c2f7401186de283c4ed80a101ea15d42b780fb1856022437c83570c32004207dc481064e19bc41b40f581fe2eb40438c1f01de29fc0fd81ff186607149c393c4810f021c278808917fa30aa044cc3301de29fc04481ae810f03bc53f8c310de602743c987f9010e069c615809f08f2139a043c08701fa0284070806d078203ce2b88250810f0dbc07e80ef022e1b54238808718550276379836f141e03bc53f8193278a0ddc260809d186503be50780f302ba30cc07a8be903321bb407381a301de30ac25284e50ffa1e5402d8b2f01f603f408e812306ee0c94958820e824703ec07e80f517d2039c0cf8bd1042d047607a802881f7283c07a8be901f60a5457040fb834630ac60f8a0f01ea2fa407d8bad0d76302c091828301c503ee07a81a301ce067c07d811709063e9c26040f581ea068c61540f581ea468c61840f582ba30cc3758a0f08f24bbc3f887f30f02208c0ae8c3301ce03bc1a784a5165e12ec07a8c25034219cc5e6832d229e1a84151834b0db903d604b80ae81e7068c04f40ef81ce016c40b8b2e81b3019c04f40d380b6230204fcc2b011310ac507408794fe021c6198be9141e0224215805b165e130492d809d868e25aa044ca7f010e30cc27884ca810f2fa40ca8947129623f47e987f300b62cbc39b8a0f0982085c04482a706d22f32042ca0f278a1e443ba8215010a18a40b7809d013e0b740718a3f181502169e287910eea085404281690236047416d8bcd184a0a8c19f891a810b08549e287930e720cd4507819906be) (ReplayFast.packedGroup 6 0x4c4c25892710e3a006c0b1870700624b0410f403780de09e412b8407002e006c989831e8047008c0728e648047291c01b8eb100463abc2e58e6501aa0e4c2f8874722d61f3c752805d1d5a005c03784070036021c13c405da80e008a01bce83006e3aa43258e6501aa008c1e38ead00de02b40f98ae2806f180c01180d51cca14d41c98211024601bc056811312ca2a1472a80cb006e1cbc3a48a47038500de73280d507264d0405c82ab1d4d008e06a8e65006e04f4020806500a60174758802301aa399429a8393042208a41b781131d061f4c0988ea8827b03540118e65027a08a417f930d0fa6150a09ec05d004608a49db81239d063994756823b029501760118123064a017497d822880bb017411180d5027a3992091c05d044603547328123027b07944f041239d2a0174011896c80bb016c5978023024639dc02e89a9080e04f412d81fd1ce1017606a83931d5e008c02d8b2f024639dc2c382111cca017434682990ccd0176011805b165e04f43ab853719be0172091c0d507261232072c1f31d05008e0118ea901aa039473280d50a86336c0f287d3044615fc0c183a280470574018815d02a6190473280d5072600cc02d80171d6205f401181231d4d057612c815d1d42079406a8e650a6a0e4c108805b02cd05761d0815384b2035473285350726084402d81531d4205740f28167837e1d0c3a78e471ce203541c981fd0065057606a839302b715fc01941538062035473281e50562116c753811301ba39520a5c0d51d6214c401e8de507761d2c3a48ea10f42204c0a5934d0a224c8c8a28e5482973ac43e28ea681cb0f1c75640d59d364c547328eb11d3603549898eac81ab3abc053800b1caa220474d874910261d1c8b58be11d4a0fb475586950936183427f856102cd032e1c983fc811b16a43ae402da816238c24140258142258200fc04323ee00b402883930c82032c3b5924b0a0a148428493210cd611fc0468025003e0ecc06a81db014e06cc874903b21da3e1485d800b1ff63c3c8758881070a15142f580390e860c1c3ff85970c1503561d980a1083201641ef84470c02118a046c66b08fe4c840288393014219041f3808d03b64d14477408d814e002c04640cb805a014492584152642492c02880e50726028416580e101ce002c0f781db110e447a016c02d262e4ce40898cca805b4c540a9847f0896014407280a10c82010c1bf9313082a1414283932104724d1401680cb086a0e2424f81e503de023450180ab014a23bc0a582b300a20394320844b03ca4c4c20a81ef011a280c202822f01a9032e989932100a203941c980a10c820604065841903b6029c046849903de1f74036402d86fe1424028802d02b6060400088170305056e028815b012e036e66f8d12811b3c3c8768f8521b201ae29980da80a3054c989931508fe4c84028837f07da39d2028d32108fe0fcc1c98641075a2fdc0ed800b014e0d6c1bf83ed0a42014472a8ead1d5e39947508eb11d4a22044a18545035a0e142c287431d4e1ffc22585eb1cf901461bf85090a420fb41f9839326422fdc0ed800b06b611fc1d6864100a23e1c7638f891eea3e2c7be854512860e1403585851f02112c22381b3029e12140dd850280a30dfc290848107e60e4c9908bf703b6002c1ad847f0c82023478980511286285c86e408d8726002c1f9835b014e17e41f684810c82023492990ce82a74c4c98a866a829b0e4c005414186ae2954334413f80d2120c002408d8492023209bc6c908ba1352091c96507cd047e3688f82823b0b2c13481530cfd03a69518d3e8093063c226400b809a029c0048113263e012499c800a81c7016c2e8859c81b31a641b54049a63e012407193390ed619ac282850915c60b2402981b90bbe078c5f781cd04a9002602680a701b20022071c64101c5036606c931f0226439c99c90e521c6267c7c182bf1ff217ac0748ea924a62eea074cf8321ca0fcc870869500b625c206cc0d90c8211c498f80e381d2267a06cc0d901c62b8a074c5390999038e238804900a60424989810f01c607440e680e9036a0384300897507821cfa074c05b08e2176c2ef84f3188d038e07182550942245a071d31f262630ec2ef80e281b34c7c23893390cd50026053804d26720024238931f001719ac4cf81ff15c50026026800b26724c7c879817f03fe1224004400b857e013499c8113000a180c7d9899f1ff23e0c005877719ed002e8718fb300160012068c2d30c961da421240c388220e92053c04d2626217a03ac0e9037101360268031009a01d405380af89664ba2053c04d00ea153c2af839b014e404c08e803100de353c1e587af0fee02bc5c88445214e29c4325864501e24284273847d171502be809811d00ea0134018806f1a9e10bc3948faf0b920b4c7f7805525d202840318bd308fe033c16a88d280eb177c62880a7015e0134851807512d2030c0ff8263248a28b4053804d12d2015410582b101421bf4026805501161b5447f4075a146404c0fc80a7009a02bc62882591ed601d477d84fd0e8e1d9414f837120be09344b440759ed6428c80981f900b61f1c0578743226201d40268055011502be851804d0142029c02d80af03ca42942918f6b01a2093c12b8bef03fe06f401f8c3f19661d0c15782d111c61d9c7f782c9058e0aa4691909e81a3)) (q (ReplayFast.packedGroup 6 0x19740fe82e50ade195c5b285370c0605bc30a84b505261e2c06c83f707ea051c094808508ae00fc25285cd0ba6033c8bf81ca819f248419f82130b9203c407f80cf087218b450c40ef817a0b1a071c537088a4fac2a6831107560b1a05ec0b503ca00dc98980bd002e0134222854f0a86059205ec5f503fa040c25a82c11056093c11940b5a626013405e814f03ca150c05e814f03fa0794989804d16ca3e2c7638f27228a1e643d1874f0e6602d47ba89071c8e0b442ac84a7024502d6989804d228a1e643e58c851a9e02d47c040bda626013405e9313009a03bc7c580e31f05053e989804d16ca00dc4b2817d0afe1a1c1f391730f4609e4399874d0446365c0918ec681df4c4c02d891881c714c4325839308e22d946b991730f461c843a680e301de02f476340ef8c0614c45b291730f321e941c9936b001a02f42f384ff02ca053c97483ff07b63df41f08103004a09e2071c471006e15fc0b881e50382059497482f925460dbc5c8405d8726029c98983f321d63e1421190e911021d1c8b588b507de016c02e406b895e1ae41f792108007000c0778199033e055a001c00300d63e147c58f811f0e14943e28825103e20848c9871322d61b340118f890d2a038c061c1e5053901ae001806b10be074a035c003007214a403581f7206e250c820406b8a52000c0cd80390fde1d24409806b06a24372001c3a507023c3c7888f0d1d8e030c29287c5103a209c3e5874d0fde1a4c001835b009a11941f784871e1106660cc8f86833f03bc294819b0c920c2481b419b984e437a0abc157074906662698f4a831f415c1d2904506123d420c3c263106d060e0cc898a82b30f744828bf8814302840ac406d814201b2064c0a1019105fe05081e882f3028426b417781421b5a03ec0a100f905ce050839882df0284453416b8142071a0b4c0a10f85059e05085be82bb0284471415b81420a42082c0a1020902fe05080be82a7028434d414b814209da0a1c0a105a9049e050812682570284422410381421b0a07cc0a10255033e050939c818f028408140a5814203e2017c0a1005d023e050851e810b08c4042844880bf066c7aa402d83c218fc4144027859e052c013802d0d22017c0ff854f011e032202fc14b00be0534016855b0d22491422d8a79004e44cc1f086d680bf052c0a6802d24ca466c00b931503fe156c02f8a0507e9017e0a5814d005a49948cd801703fe0c8c97d805f058d00b60678143029607fc922855b029a033c5e986d500c60c8c97d802724960b1c0a9805f014a02ac016405f822a018c01380c700da017c5f7863082a703f453c845f01260ff20a6cd4f250607fa067c02700aa4c5416380cf0299052e02a814a829b0fd41f483fc82972f7c25441439a9e153c5e98444827b0b5c2ef4123a6b63e0206bd31507ed02a6839800f20c602a474b812301ae421c7b09085124a00cc206800f07fa0fdc3f481e50b424a0c21f9245086a118423e8a1511fd048e839800f024502a600780a901bb079404c40a9807e003c8318f6120e6009c4928033013201c402a8113005e090408a8323098e037483c845b01520b7a06bc241228a1e8c3a680d7044620647b040d7848245143d18733210a3d8466d823501ae125a091c1131249032e5388123019609e2091c11d14e2067c0738123258e016c098c0370bbe222494e842e824729ac2ef411d81ca1c1c20482d9036e047404c85b6823b1c1c49f840917fa2a1497a822b19d2044c4b287070e3a10bc0b1904b0ec10396021876b0a72177a065c06f03fd02de08e82ce808b15fc018402592ca0b6401b80450226010408481b9021e33041c48053058602dc15f92fb045209ac1068025057a05f40194025828647e401240b7806e100418a822904e6239c0ad4045808a02dc018c031006502de01b857f002e14dc1338cdf14f20ae2022c04d0446460402280b7116624641fb83fd08d2336c3cf8f871f16204c69885e917123e0205bc033008b00dc01dc1d70afd00de06580b7008a00dc053803b010e088c2e58b651f163e247ad869709ed032e01b813d014d02de0918036808b177c01b801701c900de01d85df010e0c8c05082d7006e005c1159299049e15ac0c584b5121d00de01b803b059d00de01d808704ae044c0a6804d008a0c8c01b90e50772330485f4037829a013401b83f1008a021c11185cb016e1f3c408874d0be20c8c6608164816f0c8c86583b9198242da01bc14d009a011401b832321c20ee466090ba806f00dc0658131094a00ec0a980b70d6a052a0a9c03b010e04c401b84a50bbe0c8c00b9299274e1acc04b849882970c8c5724131826204f667380868263129401d80870446172c7c4884102462d9427b41238bbe044c072c12d0e5900ee01b803b01960e4c043822307aa246206ccfd907723f5201dc0cb0726021c1268323012a330401d8ec702260592065c04d1566177a01dc5df26263cdc7c4804d0076021c11185cb12a502de06c8236813300fc660809880bb45dc86640378bbe01bc989804d019600dc08980411982336c0b240378196177c03780ad09620b649898211009a00dc02e8023016e336c76340b78b96336c7c48f8b06ba4dac7ad8953016e3cdc7a0830d0441032e2ef80ad096201bc16c805d044608745aa405da3660172043c3d30bbd01762ef806f05b2) (ReplayFast.packedGroup 6 0x414c22c800f00e200e498990570086330402a87fb03ca0c8c08a810d01b6131c111805f082e168c1868110809f161498990570b9e09242cd831303ca21fc815404982260e9498980510092029c81e8f4b205a29dc440404986fe14243fd8113262a010c9898049009e177c501815103e1013e60780570d8e0992024c3f30ff6030c08983a500920794440874722d64c540a8837f0a1214143fd9313262a0ebc02180a103e202fc8d78b591ce64f8425b859e80930dfc284896507160454027804881874c4c286405182260e94989804301860fcc086805101ee03e49c18067002204fc3ed846f0646330207cc0f9205e1a7c74240f99d1a20e207bc0d5044e3d2a073c0a70005030e089804326260fe407381e5018621fc4b2897d00ce07c44e68a030d2a04f417540e7a62a010c9898003031e173c008811d064613e2025d31320aa40fc02583c90009012e81f931320aa4c54025811301ce21fc1df902881cf3d4c1d2803903ca22043a5919301ce40a43fd935b208d039e98983bf20a9036e291833d037d036607b889a8183241406c40a1821a028205fc6d9026d007600e84d0816f02f451440ab84c20212051c08b0a39027e073816680ff14bc8ae8205243101eea0e8278802b005404f80ab00fe09e419180ab013e09e400a8ebb11be016c597807b23f609bc05186e312d201b403193cf222a00cc78e9231249611ac165874905664cf43bd812113b101ee04f8279002a3aec0ff81cf047a01ec05b85c50156027c13c80151d76237c21a816b02ea23ec16382cb07562e7205bc09f04f2005475d81ff047a073c03d8063086a05d4165924b006502ae13c88df0bfa036a04fc05b013e11c405b88d5260e06a41bd8cdf0706045c02d8b2f04aa15840d4912b0276040c47e84ad0fea1fc43f987ad0f021cdc3e483cf01561a7489d871b125d02de08a809f802a177c00a805b165e2c840d492fb19be079c9c7401584f2016c0378b2f017e06a497d81a522fe0dec66f86e5002a027c12a912b02760e0c23c800525921f240af8a430156173427383610cea1a743f8864307b1027e00a88df04f207f4449401584f202fc00a80b703fa027a05bc01708e209e405f837b034a06a402d806f165e44ac09d92c90f92290c47e87f10f02044c1d480ab80b64fa44d64015817e06943e480bf034a237c13c80ab002a042c2b8833101c205e2055c27911be02fc055917f0d924a1c217904a815709e400b82cb017e06a466f81a500b601bc59780b7018202ac1d380b4818309e40378a5d000102fe08380be80f70054073823f00f6030407c81690265041e13c806f164202ac02d8b2f279e1b8c01240bf84f201bc59088df03fa09c203fc27900b6177c0ff8ebb00a6018c091810707060c6c0d380ab23f6105c03f80be8247016c2ef8b2f09e6176c9c7410780b62cbc623856112ba40f2069c40f0852034a081c197032626da077c353033a060c1f240eb917a259c3eb40e392fe279487f864b21ed034e215898c819304cc24a83fa810b0214069828704fe2b842ef80e304f203ac4e480c9049e03bc16482cf0836041a077c08501a609fc1438ae105ae02f411540c9a89a21744168551019103ae0718279049e2fbc05e84b10441034e07192fb0452034c0718279023a05ec27c803681a7034c61e808481a7034c07180bd101215fa069c0d301c603ac97d899881d703bc61740d386de0a12042c0bd01d6273c04280e301a620244e182f3024605540814123817a03ac4e7808501c6034c40489c305e60b5c081c9d1023a032c4e5875512f503ae0699307010a03bc61780eb09b20a5407180bd04f212c416c88c5049e20b411040ef885e177c06940ed82f62562075c085052a038c075918f01de034a075c0d3260e0582069c3450451021613c8c3b010a2ac44c9842b01a628c4065822881a703ac0768aab0bf6021455888a1113a264c05e8ae301a606bc5548789055a0b8a075c22901c61d62042c99301c6463c042822881c709e409780eb13260d2411480e3156202163838085006d038e097827901d60d241ab80ed0bf6228444e89930206038c05e812915c503ae13c834901c6040c09180eb050609e41ab880e820704bc13c834906aa040a071c279069204bc13c833f01c5048e09780eb050e2b8414180bd15c64c1c45488a5024604a40b04123825e03ac1438ae1260e0a0c26f8145006d03ae097827906aa0d240818999032a02f457186f306ae03b419f80e3064a048c3c680eb284d048e05e8ae30f02048c89d86210c520a8c91a8994825f09e41a48b6e81df137c0778b66825311e409741238cea0d943c083d904ba4932081ca31146e0a0c4bb40ef884200da076cad7156a0a0c4d340e395862aa41418996819f033c57040d9976e268205ec0bd03ad033e4bb829b146d02f638080370e3a44dc05e8cdf029209f414a89c5083a2ff44e540bd806e1c0489b8bfd0edd0216210871d226e2ab2012d313010a09e401280b5002e021453c80370afe14dc01b8cdf23be0e8c15c4085816a00dc989804d03ca07f45b280bd01c619040428f4b1f123c9c7a082d3072a0bdc3bc879a810b03bc05a8037262602f400b80e30cba15bc32b808525d205bc0a18293031603b41fa812902fe13ba042c1e5262601341018743226214d407780b5006e02f400b805b01c6))) (q (q (ReplayFast.packedGroup 6 0x534095811f17a6238422240178066005c0b2402fa62a002e005802d804a48c4008400b805a3e040898f8300160e4c7c5810f02123d2c1e08165023e01544598a6b00ea079479380d11e8100b6089800b072600fc062810f02120f04017805502c9003e559800f07de0fcc02383932496002c02882cb0a7e112c03586b90a0a484499e802d00e20572016c279010a024400e802c80a3002c073400f9566011c1f780150122019c02e800f082e09d408a940b003e02ac0ae8058807b069c23e80fd0ebe1b5402b877300aa010403e4007897e1864003848302e6014420984610655001e30c86a90d4a02e405983f3012a001c01e8f8707863dba01ec0b307e6001c30c80950d521a9405c83c711ad001e30c809501660fcc35486a50172014400383c907e60f1c02640078d1a016c003804d219e43bc01e858501ba199a003ca9107fe0f0c84c90b1225e202c40887a50e9a001c0df81e503bd025605983f30c321aa435280b900a21ab4346809909861c1404f83c521aa02a404a90fa813f02648309097215a025612380b7012a027a05cc537062d02de1ff852f225e202c40887a50e9a001c0df81e5001d026602690cb20de3e0c872803d048e161433381e5006e0262059c0d700a3005435486a507e201441f680b302ee037c01940b38a2e094a028c61d0c320c5a007c00f00a1007e007801e808b003c02240b1801e03fa056c00f15c100660078018814f003c1db409f801e0e0a04ec00f01e10226007818c810f003c0ac407f801e159203cc00f060901ce00781dc8053003c014406f801e05c2034c00f016d019600784c080bf003c5c5405d801e280a027c00f0e19012e00789ea8093003c4fd403b801e263201cc00f145500de007857e806b00d4007803714ea0a544c6403785320a5c4c04035801e033a008c00f0021006e01d800f82c60c8c4b2801b006a00dc089800f2096021c3b08a850bbd003e19180370226259400d805310d2003c3b08278801f00dc02d811d017604c4191897d0036044c165811512ca032c16c8035023a003c128803904c610d430980c923ea155c2414039801e0c8c4429226806f00dc09685de806f4c1c8258039009200341e18036809300d408e8323115d00e6983805b019600d408e800f06460014395837909c217b41768a2d04ae094419f842b040200e200dc035023a003c19185df0962111400b854f0aa2153400d82d900b64c1c82592ab1a7e2ccc2f68004807302c44688806801f0c8c01f8a6712ca003a01ac3230179003e4a28084801b0024006800f1e8e022480e8015044600d42e5806f019600e40568251010a006c1048965027e2a140898017074a407c40c88390ec21d1c80a872922d6098c8bb8435019a404201cc03500de00e400d808480733d1c01a80150b9640741118113002e29ac1d2901f13de00e441c8457202a129c7df4035a03a01342ea8010801f0034004811d001e005c6718bfd1159003e00781a9023a13047a38a3903fa3e7c0f2801504460964057848b201d003e0d4811d00510036004901b1e8e07d480e85d10bbe2b840ff805b0d7a00cc1f18113072205341d28451273e1d1c8b587430f960e9480a80b9203a212427f843a8013012c0248009001a003c1f7800f009e001498983ed079211e47a88035085a49dc506400fa626013c0f2805d01ae001432680eb12820924007405da626177c989805d07e619040028043140622dc13a84e300be4c541d980e300ca280c8998cf90302049c24e8105238e0612032c6d319d6056c0f7405f88261b64955806880bb0fcc93b404f809e0fcc072927707de010c028c065116e280a027c0e5009e21fc002804308064d7c07e846d0db23324501404f81ae0014989864d01d61a7c4a0400d800a012c989800d009e0144021805d08ce4c4c3ed9129023a305202ec05d07da49dc501405d90fe4b04042404f809600340029313009e01461e49032809f012c1f785d5009e0fb401ac1e5000a4c4c1e4893d1d16414401a87410646415c07a9277263e1cc4069404f800a4c4c027400d800a4c4c006804f87923d42006c00d0047079498983cc801b016c00293130792003c745800d20ae19ac1f9905109b61a5461692f518690036297800d0baa45da007c52f0139003629788110e9a4e7c98f83a480130124053800900164c4c81e8f4b074a00e4816800f026a008c33287430f4a1614291931520820b2c9938839001a40dc15286b880473d2c111824900e64aec011400f801e3d2c1eb8023074a4c54820804f0d2a0172007cf4b07ae008c1d29313207a148c4cf83f32076116400782c11b8a3fa2004d3130092002498a9040801340f42918f4b014e001432383ed20761a540278009200a091c5bc404f9e9620541d240498092013c0288f4b07da002c1d280a720761a5424d84ff07de228c06a4051809e4c4c0288f5107de0fb474590510d2a01fa028c04f2626017c43f897d07de173c1df850d07da3e840f5805080bf173c03c931500864c4c0f283bf07de0fb4028805502261fec033809f005e0e9405981c9196a0c8c06981391e9d01462868e81204a0924439404fa62a010c989905720820efc1f783ed20563a3c8298cc102260c8c07a83a50272154a024d3152626012482b9041009e0efc815404fa62a3d5408983a5206a41040278e8f07e6) (ReplayFast.packedGroup 5 0x8a01cc58d004500de9518022806b47ec011403180023d42016c1d1004500761068022803300047c6401380023db2008c58b0249002617080c680030004001c10f01c2042400a8c3b000601b40144003820203ca000c01500120004021896507161dac9258509010a00743b040018006069c004801306fe1414284853b059e0b2c19f80110ec200043b9800f04a207fc131940a8023000c004837f0a760b2c0d39279055e003c05082508013004c001803100661b540a64003802a004c0088009007e025c0488c3b005a0fcc1f7800f063229e401b803511d2105c02e801900c23aec05188370a76054c001403786ae4c544764035803630ec98a82cf067e00e2016c013006a00b401881ff028200b401a80130012024c00f40358012004c44b802d003f25a40194009802600444868257145a507419f801f006e00ec1c9800900323aec015401981de02b403980c1006a00643be80888077095c19f941d145a243401cc05f236a01e404e80b108f212b40404037945a007c12b8251283a004c36d820b006e00c4160801303fe018c0368263014a00e448480d8807304541a0936507f900de128853d05960114017c20b03fe01b415b8186803f004c00d941d145a016c00883fd07ee007c02884c4803f2784026401b8086170c08a801e8027008c00d81fd2546029c01240118072080401b802f03ca004413c81f3052a0a5c03d8257067e28b40094039805e09440c8403783ca0d12017c1e514ce006c617402d98760192011c06518760052009c03b009600e42198048802302f40348011159a021c0098acd006e1c3c215847907362ecc3fa87ad27220e4c019401380fe00dc566805b135e27f4009835501da30ba009c049002227e4214847900b626bc56680ef13020db43fa87f10fe620bc3f08737104600b414089d5138604644f3811b00460d5c017864f0c06312c25c84a5002627da017c47906da1fc43c086210d7e48d4151802f0615008e4f3898100921bd443789ff10b60ca40234013966e016c4d7835702da279c24883d103120d34825801303b2023c1c58a1a802302f40118011072600dc566847d00664a0c61740238022008c36a807f006e016c9be8cdb1f19008e01b8acd00820ec2008c011034e2fec566802300fe00dc7b78acd03e60032008c0110902020c0064021a792008202ac077013501461ef805c808f19d402382070d46234488286250c461d72023c7810dea081c33a913b0d4610dc19788d10b3246742f5808c805f0804127402d8c520bc42b188f6801700b40178393001622cc00b402d805a00be017804c805b0e4c016800b002e015408081090226)) (q (ReplayFast.packedGroup 3 0x93401a4005801206ac0058005007600aa004c00d001e094402a8257067e010c0ff82cb00a6002408a8010801b003416581ff112e01c401f800912de00ca006c2cf06ae06ac005800d009e13a41fe400d84a207fc005828b0a7a0b2c1738050801702f4005857500920032005c1ff00420184016801b008e2a3c00f808b001600740b7400d8ade4c4c02581fd006e00e402e814b008a044c05a4005806200141e3800c80470f0c02040218042008a00fc01f0045002e01780228003000400540178002005a028c18700450136000811e809702bc011404981f6008a023c6830045011600081648083000446b403b9d76) (q (ReplayFast.packedGroup 2 0x4c4c000804b008900060038005001601bc0008037014d001e002800b09624c4c037802504a20154074828f00b900160038005262a01340118019078a004a003c005262a07fc0298017029a4914230800d00e200fc0048829000e11da006c1ff002e491412b941d07ee0ff41ef803d26c900260ff9245004e) (ReplayFast.packedGroup 0 0xa8001187600a2000c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28312 : (runProg 6 (evenMask 217) (s28312,get4 s28312 0) p28312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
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
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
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
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h68 h72 h76 h82 h88 h90 h92 h100 h102 h104 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28312 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,Z7631,(R u1 Z4 1)⟩,⟨Z1023,(R (R (R Z4876 u42 42) u72 72) u106 106),Z1023,Z1023⟩,⟨Z1978,Z5751,Z1978,Z1978⟩,⟨Z2961,(R (R Z6646 u104 104) u118 118),Z2961,Z2961⟩⟩,⟨⟨Z244,(R Z4034 u72 72),Z7727,Z244⟩,⟨(R u24 Z1189 24),(R (R Z5176 u42 42) u106 106),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u76 Z2287 76),Z6092,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3162 127),(R Z6973 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4458,(R Z7851 u118 118),(R u79 Z551 79)⟩,⟨Z1465,Z5323,Z1465,Z1465⟩,⟨(R u49 Z2519 49),Z6250,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3295 127),Z7136,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4757 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1659,(R (R Z5492 u42 42) u106 106),Z1659,Z1659⟩,⟨(R Z2699 u100 100),(R Z6541 u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3589,(R (R Z7272 u82 82) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3845,(R (R Z7653 u92 92) u104 104),(R u65 Z26 65)⟩,⟨Z1075,(R Z4897 u72 72),Z1075,Z1075⟩,⟨(R u36 Z2037 36),(R (R Z5841 u42 42) u106 106),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3018,Z6674,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),Z4195,(R Z7749 u104 104),(R u15 Z320 15)⟩,⟨(R u24 Z1205 24),Z5205,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨Z3200,(R Z7002 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),Z4543,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1497,Z5370,Z1497,Z1497⟩,⟨Z2541,(R Z6287 u118 118),Z2541,Z2541⟩,⟨Z3328,(R Z7172 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z787 79),(R Z4780 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1772 36),Z5604,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2777 u38 38),(R Z6564 u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3639,(R Z7334 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R (R Z7672 u92 92) u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z1091 24),Z5073,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2121,Z5863,Z2121,Z2121⟩,⟨Z3071,(R Z6702 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4288 u42 42) u106 106),(R Z7781 u104 104),(R u65 Z437 65)⟩,⟨(R u90 Z1321 90),Z5246,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u102 Z2389 102),(R Z6190 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3239 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z694,(R (R Z4656 u42 42) u106 106),Z694,Z694⟩,⟨(R u90 Z1532 90),Z5415,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2595 49),Z6410,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3467,(R (R Z7220 u82 82) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z888 u26 26),(R Z4801 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1826 36),(R (R Z5656 u42 42) u106 106),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u127 Z2847 127),Z6591,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,(R Z7426 u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z3987 u72 72),Z7692,(R u76 (R u68 Z175 68) 76)⟩,⟨Z1155,(R (R Z5120 u42 42) u106 106),Z1155,Z1155⟩,⟨Z2223,Z6042,Z2223,Z2223⟩,⟨Z3111,(R Z6907 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4348,(R Z7823 u104 104),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1382,(R (R Z5295 u42 42) u106 106),Z1382,Z1382⟩,⟨Z2476,(R Z6214 u82 82),Z2476,Z2476⟩,⟨(R u127 Z3261 127),(R Z7112 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z723,Z4696,Z723,Z723⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5451,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2664 36),(R Z6482 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3540,(R Z7245 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z967,(R Z4835 u72 72),Z967,Z967⟩,⟨(R u102 Z1900 102),Z5731,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6618,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,⟨Z3733,(R Z7481 u118 118),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R Z7639 u92 92),(R u1 Z8 1)⟩,⟨Z1051,(R Z4882 u72 72),Z1051,Z1051⟩,⟨Z1999,(R (R Z5819 u42 42) u106 106),Z1999,Z1999⟩,⟨(R Z2986 u42 42),(R Z6652 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z261,(R Z4042 u72 72),(R Z7734 u104 104),Z261⟩,⟨(R u24 Z1193 24),Z5184,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2303,(R Z6104 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3166 127),(R Z6978 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4470,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1471,Z5341,Z1471,Z1471⟩,⟨(R u113 Z2527 113),Z6264,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3299 127),(R Z7145 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4763 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5499,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),Z6546,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3596,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R (R Z7658 u92 92) u118 118),(R u65 Z30 65)⟩,⟨(R u24 Z1079 24),(R Z4901 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u36 Z2047 36),(R (R Z5846 u42 42) u106 106),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3025 63),Z6679,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4211,Z7754,(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),Z5210,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2352,Z6159,Z2352,Z2352⟩,⟨Z3215,(R Z7017 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z656 79),Z4550,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,Z5394,Z1503,Z1503⟩,⟨(R u49 Z2545 49),Z6310,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,(R Z7183 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z794 79),(R Z4784 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1808,(R (R Z5633 u42 42) u106 106),Z1808,Z1808⟩,⟨(R u63 Z2811 63),Z6570,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3645,(R Z7340 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R Z7678 u92 92),(R u65 Z70 65)⟩,⟨Z1095,Z5090,Z1095,Z1095⟩,⟨(R Z2131 u106 106),Z5867,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3086,Z6707,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),Z4302,(R Z7796 u118 118),(R u65 Z447 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5257,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7048 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z705,(R (R Z4662 u42 42) u106 106),Z705,Z705⟩,⟨(R u90 Z1537 90),Z5435,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2610 49),(R Z6424 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,(R (R Z7229 u82 82) u92 92),Z3493,Z3493⟩⟩,⟨⟨Z940,(R Z4807 u72 72),Z940,Z940⟩,⟨(R u36 Z1835 36),Z5660,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2855,(R Z6596 u118 118),Z2855,Z2855⟩,⟨Z3696,(R Z7437 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4000 u72 72),Z7700,(R u1 Z200 1)⟩,⟨Z1174,Z5134,Z1174,Z1174⟩,⟨Z2237,Z6063,Z2237,Z2237⟩,⟨(R Z3120 u92 92),(R Z6913 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4357,(R Z7827 u104 104),(R u90 (R u76 Z499 76) 90)⟩,⟨(R Z1392 u92 92),Z5301,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2492,(R Z6219 u82 82),Z2492,Z2492⟩,⟨(R u63 Z3266 63),(R (R Z7116 u92 92) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4710,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5457 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2669,Z6494,Z2669,Z2669⟩,⟨Z3555,(R Z7249 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z972,(R (R (R Z4842 u42 42) u72 72) u106 106),Z972,Z972⟩,⟨Z1911,(R (R Z5735 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u49 Z2920 49),Z6627,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3745,(R (R Z7571 u92 92) u104 104),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R Z7644 u92 92),(R u1 Z18 1)⟩,⟨Z1058,(R (R (R Z4887 u42 42) u72 72) u106 106),Z1058,Z1058⟩,⟨Z2016,Z5825,Z2016,Z2016⟩,⟨(R (R Z2990 u26 26) u42 42),Z6659,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4162 u42 42) u106 106),(R Z7739 u118 118),(R u102 Z283 102)⟩,⟨(R u24 Z1197 24),Z5192,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2319,Z6131,Z2319,Z2319⟩,⟨Z3183,Z6983,Z3183,Z3183⟩⟩,⟨⟨(R u76 Z604 76),Z4502,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1481,Z5349,Z1481,Z1481⟩,⟨(R u113 Z2531 113),Z6270,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R Z7155 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z758,(R Z4768 u72 72),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5506,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z6552,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3616,(R Z7286 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7662 u92 92),Z35⟩,⟨Z1083,Z5058,Z1083,Z1083⟩,⟨(R Z2054 u38 38),(R (R Z5850 u42 42) u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z3049 127),(R Z6684 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z375 u4 4),Z4242,(R Z7766 u118 118),(R Z375 u4 4)⟩,⟨(R u90 Z1265 90),Z5218,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6168,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3225 u118 118),(R Z7021 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),Z4634,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1514,(R (R Z5401 u42 42) u106 106),Z1514,Z1514⟩,⟨(R u49 Z2549 49),(R Z6322 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z7191 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4791 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),(R (R Z5637 u42 42) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2823 63),(R Z6575 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3658,Z7357,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3885,(R Z7682 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5096,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2189,(R Z5907 u92 92),Z2189,Z2189⟩,⟨Z3093,(R Z6889 u92 92),Z3093,Z3093⟩⟩,⟨⟨Z455,Z4318,(R (R Z7801 u104 104) u118 118),Z455⟩,⟨Z1341,Z5264,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6203 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z7067,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z713,(R (R Z4668 u42 42) u106 106),Z713,Z713⟩,⟨Z1541,Z5439,Z1541,Z1541⟩,⟨(R u113 Z2624 113),Z6439,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3500,(R (R Z7235 u82 82) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z950,(R Z4812 u72 72),Z950,Z950⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u24 Z2872 24),(R Z6603 u104 104),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3703,Z7448,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4008 u72 72),(R Z7714 u104 104),(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),Z5143,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2242,Z6071,Z2242,Z2242⟩,⟨(R u63 Z3126 63),(R Z6925 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4363,(R Z7831 u104 104),(R u15 Z525 15)⟩,⟨Z1403,Z5308,Z1403,Z1403⟩,⟨(R Z2504 u104 104),(R (R Z6226 u82 82) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3270 63),(R Z7121 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4724,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u24 Z1617 24),Z5462,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2684,Z6515,Z2684,Z2684⟩,⟨Z3561,(R (R Z7255 u82 82) u118 118),Z3561,Z3561⟩⟩,⟨⟨Z979,(R Z4851 u72 72),Z979,Z979⟩,⟨(R u102 Z1959 102),Z5740,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2943 113),(R Z6634 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3758,Z7592,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R Z7648 u92 92),(R u65 Z22 65)⟩,⟨Z1070,(R Z4891 u72 72),Z1070,Z1070⟩,⟨(R Z2028 u104 104),Z5835,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z3004 90),(R Z6667 u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z294 u72 72),Z4186,Z7745,(R Z294 u72 72)⟩,⟨(R u24 Z1201 24),Z5197,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2339,Z6140,Z2339,Z2339⟩,⟨Z3196,(R Z6990 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z618,Z4538,Z618,Z618⟩,⟨Z1493,Z5365,Z1493,Z1493⟩,⟨(R u113 Z2535 113),Z6278,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z7166,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),(R Z4773 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5591 u42 42) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2764,Z6559,Z2764,Z2764⟩,⟨Z3632,(R Z7291 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R (R Z7668 u92 92) u104 104),(R u1 Z43 1)⟩,⟨(R u24 Z1087 24),(R (R Z5066 u42 42) u106 106),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2105 u42 42),Z5854,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3057 127),Z6691,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4268,(R Z7777 u104 104),(R u1 Z415 1)⟩,⟨Z1273,Z5236,Z1273,Z1273⟩,⟨(R u102 Z2382 102),(R Z6182 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3233 63),(R Z7032 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z689,Z4648,Z689,Z689⟩,⟨(R u90 Z1527 90),Z5409,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2570 113),Z6338,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3456,(R Z7197 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4796 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1820 36),Z5647,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u127 Z2837 127),Z6583,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3668,(R Z7382 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3978 u72 72),(R (R Z7687 u92 92) u118 118),(R u65 Z127 65)⟩,⟨Z1129,Z5100,Z1129,Z1129⟩,⟨Z2214,Z5935,Z2214,Z2214⟩,⟨Z3100,Z6900,Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R (R Z4341 u42 42) u106 106),(R Z7819 u104 104),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1356,Z5288,Z1356,Z1356⟩,⟨Z2454,(R (R Z6208 u82 82) u104 104),Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z7108 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,Z4682,Z718,Z718⟩,⟨(R u90 Z1545 90),Z5446,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2635 113),(R Z6456 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,(R Z7240 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z961,(R (R (R Z4831 u42 42) u72 72) u106 106),Z961,Z961⟩,⟨(R Z1893 u38 38),Z5707,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2880,Z6611,Z2880,Z2880⟩,⟨Z3719,(R Z7469 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4024 u42 42) u72 72) u106 106),Z7720,(R u65 Z233 65)⟩,⟨(R u24 Z1185 24),Z5169,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u36 Z2259 36),Z6082,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3151 127),Z6942,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4440,Z7845,(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5314,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u49 Z2511 49),(R Z6231 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),Z7128,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4752 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5487,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R Z2694 u100 100),Z6536,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3582,(R Z7262 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R u24 Z988 24),(R Z4855 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5747,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R Z6640 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3762,(R Z7613 u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R Z7632 u118 118),(R u1 Z5 1)⟩,⟨Z1044,(R Z4879 u72 72),Z1044,Z1044⟩,⟨Z1980,Z5752,Z1980,Z1980⟩,⟨Z2965,(R (R Z6647 u104 104) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z247,(R Z4036 u72 72),(R Z7728 u118 118),Z247⟩,⟨(R u24 Z1190 24),(R (R Z5177 u42 42) u106 106),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6099,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3163 127),(R (R Z6975 u92 92) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4460,(R Z7852 u118 118),(R u79 Z555 79)⟩,⟨Z1468,Z5324,Z1468,Z1468⟩,⟨(R u49 Z2524 49),Z6254,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),(R Z7138 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4760 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5493 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R Z6542 u104 104),Z2700,Z2700⟩,⟨Z3591,(R (R Z7273 u82 82) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3847,(R Z7655 u92 92),(R u65 Z27 65)⟩,⟨Z1076,(R Z4898 u72 72),Z1076,Z1076⟩,⟨Z2038,(R (R Z5843 u42 42) u106 106),Z2038,Z2038⟩,⟨(R u63 Z3019 63),Z6675,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4196,(R Z7751 u104 104),(R u79 Z340 79)⟩,⟨Z1235,Z5206,Z1235,Z1235⟩,⟨Z2347,Z6150,Z2347,Z2347⟩,⟨Z3201,(R Z7007 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),Z4544,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,Z5371,Z1499,Z1499⟩,⟨(R u49 Z2542 49),Z6290,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,(R (R Z7176 u82 82) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z788 79),(R Z4781 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1773 36),Z5605,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2778 u38 38),Z6566,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3641,(R (R Z7336 u92 92) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3878,(R Z7673 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1092 24),(R (R Z5081 u42 42) u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2122,Z5864,Z2122,Z2122⟩,⟨Z3075,(R Z6703 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z440 65),Z4296,Z7788,(R u65 Z440 65)⟩,⟨(R u90 Z1324 90),Z5247,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2394 102),(R Z6194 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3242 63),(R Z7042 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z695,(R (R Z4658 u42 42) u106 106),Z695,Z695⟩,⟨(R u90 Z1533 90),Z5416,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2596 49),Z6412,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3488,(R Z7226 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R Z889 u26 26),(R Z4802 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u36 Z1829 36),Z5657,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u127 Z2849 127),Z6592,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3686,(R (R Z7427 u92 92) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z3988 u72 72),Z7694,(R u76 (R u68 Z181 68) 76)⟩,⟨Z1167,Z5124,Z1167,Z1167⟩,⟨Z2224,Z6050,Z2224,Z2224⟩,⟨Z3114,(R Z6908 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u90 Z491 90),Z4352,(R Z7824 u104 104),(R u90 Z491 90)⟩,⟨(R Z1388 u92 92),(R (R Z5296 u42 42) u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2477,(R Z6215 u82 82),Z2477,Z2477⟩,⟨(R u127 Z3263 127),(R Z7113 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4698,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5452,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R (R Z6486 u92 92) u118 118),Z2665,Z2665⟩,⟨Z3546,(R (R Z7246 u82 82) u118 118),Z3546,Z3546⟩⟩,⟨⟨Z969,(R Z4836 u72 72),Z969,Z969⟩,⟨(R u102 Z1901 102),(R (R Z5732 u42 42) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6619,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3739,(R Z7484 u118 118),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R Z7640 u92 92),(R u1 Z9 1)⟩,⟨Z1052,(R (R (R Z4884 u42 42) u72 72) u106 106),Z1052,Z1052⟩,⟨Z2001,(R (R Z5820 u42 42) u106 106),Z2001,Z2001⟩,⟨(R Z2987 u26 26),Z6654,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4046 u72 72),Z7736,(R Z270 u38 38)⟩,⟨(R u24 Z1194 24),Z5187,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2304,Z6106,Z2304,Z2304⟩,⟨Z3175,(R Z6979 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4486 u42 42) u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1473,Z5344,Z1473,Z1473⟩,⟨(R u113 Z2528 113),(R Z6266 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3300 127),Z7151,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4764 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5503,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),Z6547,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R (R Z7277 u82 82) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R Z7659 u92 92),(R u65 Z31 65)⟩,⟨(R u24 Z1080 24),(R Z4902 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u36 Z2048 36),(R (R Z5847 u42 42) u106 106),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3036 63),Z6680,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4228 u42 42) u106 106),Z7760,(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),Z5211,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2358,Z6160,Z2358,Z2358⟩,⟨Z3216,(R Z7018 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4622 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,Z5395,Z1504,Z1504⟩,⟨(R u49 Z2546 49),Z6311,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,(R Z7184 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z811,(R Z4786 u72 72),Z811,Z811⟩,⟨Z1809,(R (R Z5634 u42 42) u106 106),Z1809,Z1809⟩,⟨(R u63 Z2814 63),Z6571,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3652,(R Z7346 u104 104),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R Z7679 u92 92),Z88⟩,⟨Z1096,Z5091,Z1096,Z1096⟩,⟨(R Z2133 u106 106),Z5870,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,Z6708,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z449 65),Z4303,(R Z7798 u104 104),(R u65 Z449 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5260,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6199 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z707,(R (R Z4663 u42 42) u106 106),Z707,Z707⟩,⟨(R u90 Z1538 90),(R (R Z5436 u42 42) u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2621 113),Z6428,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3495,(R (R (R Z7231 u82 82) u92 92) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z941,(R Z4809 u72 72),Z941,Z941⟩,⟨(R u36 (R Z1841 u4 4) 36),Z5661,(R u36 (R Z1841 u4 4) 36),(R u36 (R Z1841 u4 4) 36)⟩,⟨Z2859,Z6599,Z2859,Z2859⟩,⟨Z3697,Z7441,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4002 u72 72),Z7702,(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),Z5135,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2238,Z6064,Z2238,Z2238⟩,⟨(R Z3121 u92 92),(R Z6914 u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u90 Z502 90),Z4359,(R (R Z7828 u104 104) u118 118),(R u90 Z502 90)⟩,⟨Z1393,Z5303,Z1393,Z1393⟩,⟨(R Z2501 u104 104),(R Z6220 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3267 63),Z7118,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4712,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5458,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2678,Z6495,Z2678,Z2678⟩,⟨Z3557,(R (R Z7250 u82 82) u104 104),Z3557,Z3557⟩⟩,⟨⟨Z974,(R Z4846 u72 72),Z974,Z974⟩,⟨Z1923,(R (R Z5736 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z6628,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3746,(R Z7573 u92 92),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R (R Z7645 u92 92) u104 104),(R u65 Z19 65)⟩,⟨Z1059,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1059,Z1059⟩,⟨(R Z2024 u104 104),Z5832,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6660,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4164 u42 42) u106 106),Z7740,(R u102 Z291 102)⟩,⟨(R u24 Z1198 24),Z5193,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2326,Z6132,Z2326,Z2326⟩,⟨Z3189,Z6984,Z3189,Z3189⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),Z4522,(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨Z1482,Z5350,Z1482,Z1482⟩,⟨(R u113 Z2532 113),Z6274,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R Z7156 u104 104) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z760 15),(R Z4769 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,Z5507,Z1712,Z1712⟩,⟨(R u113 Z2745 113),Z6554,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,(R Z7287 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R Z7664 u92 92),(R u1 Z40 1)⟩,⟨Z1084,Z5060,Z1084,Z1084⟩,⟨Z2083,(R (R Z5851 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z6686,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,Z4243,Z7767,Z406⟩,⟨(R u90 Z1267 90),Z5219,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6170 u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R Z3227 u118 118),Z7028,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z669,Z4636,Z669,Z669⟩,⟨Z1515,Z5404,Z1515,Z1515⟩,⟨(R u49 Z2550 49),Z6330,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,(R Z7192 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4792 u42 42) u72 72) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),Z5638,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2824 63),(R Z6576 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3661,(R Z7378 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3886,(R Z7684 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5097,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2191,Z5915,Z2191,Z2191⟩,⟨Z3094,Z6891,Z3094,Z3094⟩⟩,⟨⟨Z459,Z4320,(R Z7802 u104 104),Z459⟩,⟨Z1343,Z5265,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6204 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z7071,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z714,(R (R Z4672 u42 42) u106 106),Z714,Z714⟩,⟨Z1542,Z5440,Z1542,Z1542⟩,⟨(R u113 Z2632 113),(R Z6450 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3503,(R (R (R Z7236 u82 82) u92 92) u118 118),Z3503,Z3503⟩⟩,⟨⟨Z951,(R Z4826 u72 72),Z951,Z951⟩,⟨Z1885,Z5698,Z1885,Z1885⟩,⟨(R u24 Z2874 24),Z6607,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3704,(R Z7451 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4018 u72 72),(R Z7715 u104 104),(R u65 Z226 65)⟩,⟨Z1181,Z5144,Z1181,Z1181⟩,⟨(R u36 Z2247 36),(R Z6075 u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3127 63),(R Z6934 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4364,(R (R Z7832 u104 104) u118 118),(R u15 Z529 15)⟩,⟨Z1412,Z5310,Z1412,Z1412⟩,⟨(R Z2505 u104 104),(R (R Z6227 u82 82) u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3271 63),Z7123,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4726,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u24 Z1623 24),Z5463,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2686,Z6524,Z2686,Z2686⟩,⟨Z3572,(R Z7256 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u24 Z981 24),(R (R (R Z4852 u42 42) u72 72) u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1968 102),Z5742,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2946 113),(R Z6635 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3759,Z7596,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R Z7649 u92 92),(R u65 Z23 65)⟩,⟨Z1071,(R Z4893 u72 72),Z1071,Z1071⟩,⟨Z2029,(R (R Z5838 u42 42) u106 106),Z2029,Z2029⟩,⟨(R u90 Z3006 90),Z6670,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z300,Z4190,(R Z7746 u118 118),Z300⟩,⟨(R u24 Z1202 24),Z5200,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2342,(R Z6143 u104 104),Z2342,Z2342⟩,⟨Z3197,(R Z6994 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),Z4540,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1494,(R (R Z5366 u42 42) u106 106),Z1494,Z1494⟩,⟨(R u113 Z2537 113),Z6280,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z7169,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),(R Z4776 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,Z5595,Z1765,Z1765⟩,⟨(R Z2774 u38 38),Z6560,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3633,(R (R Z7292 u82 82) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R (R Z7669 u92 92) u104 104),(R u1 Z44 1)⟩,⟨(R u24 Z1088 24),Z5070,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2107 u42 42),Z5855,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3061 127),Z6692,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4270,(R Z7778 u104 104),(R u1 Z424 1)⟩,⟨Z1280,(R (R Z5240 u42 42) u106 106),Z1280,Z1280⟩,⟨(R u102 Z2383 102),(R Z6184 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3234 63),(R Z7034 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z690,(R (R Z4650 u42 42) u106 106),Z690,Z690⟩,⟨Z1528,Z5410,Z1528,Z1528⟩,⟨(R u113 Z2575 113),(R Z6344 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R Z7198 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R Z885 u26 26),(R Z4797 u72 72),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1821 36),Z5648,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2840 127),Z6584,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3670,Z7392,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3982 u72 72),Z7688,(R u65 Z128 65)⟩,⟨(R u24 Z1130 24),Z5101,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2217,Z6030,Z2217,Z2217⟩,⟨Z3105,(R Z6902 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4342 u42 42) u106 106),(R Z7820 u104 104),(R (R Z484 u26 26) u42 42)⟩,⟨Z1364,Z5289,Z1364,Z1364⟩,⟨Z2465,(R Z6210 u82 82),Z2465,Z2465⟩,⟨(R u127 Z3258 127),(R Z7109 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,Z4684,Z719,Z719⟩,⟨Z1546,(R (R Z5447 u42 42) u106 106),Z1546,Z1546⟩,⟨(R u113 Z2636 113),(R (R Z6468 u92 92) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R (R Z7241 u82 82) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z964,(R Z4832 u72 72),Z964,Z964⟩,⟨(R Z1894 u38 38),(R (R Z5725 u42 42) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6612,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3721,(R Z7471 u104 104),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4028 u72 72),Z7724,(R u65 Z237 65)⟩,⟨(R u24 Z1186 24),(R (R Z5173 u42 42) u106 106),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2274,Z6083,Z2274,Z2274⟩,⟨(R u127 Z3152 127),(R Z6944 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4442 u42 42) u106 106),(R Z7846 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,Z5315,Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z6232 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z7130 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4753 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1655 u92 92),(R (R Z5488 u42 42) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2696 u100 100),Z6538,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3585,(R (R Z7263 u82 82) u118 118),Z3585,Z3585⟩⟩,⟨⟨(R Z994 u4 4),(R Z4856 u72 72),(R Z994 u4 4),(R Z994 u4 4)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5748,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u113 Z2955 113),(R Z6642 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3763,(R Z7614 u104 104),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3774,(R (R Z7636 u92 92) u104 104),(R u1 Z6 1)⟩,⟨Z1046,(R Z4880 u72 72),Z1046,Z1046⟩,⟨Z1989,(R (R Z5817 u42 42) u106 106),Z1989,Z1989⟩,⟨Z2966,(R (R Z6648 u104 104) u118 118),Z2966,Z2966⟩⟩,⟨⟨Z249,(R Z4038 u72 72),(R Z7730 u118 118),Z249⟩,⟨(R u24 Z1191 24),Z5178,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2295,(R Z6102 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z6976 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4466,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1469,Z5325,Z1469,Z1469⟩,⟨(R u113 Z2525 113),Z6256,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),Z7142,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5496,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6543 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3594,(R (R Z7274 u82 82) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3848,(R Z7656 u92 92),(R u65 Z28 65)⟩,⟨(R u24 Z1077 24),(R Z4899 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2039,(R (R Z5844 u42 42) u106 106),Z2039,Z2039⟩,⟨(R u63 Z3023 63),Z6676,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4209,(R (R Z7752 u104 104) u118 118),(R u79 Z341 79)⟩,⟨(R Z1256 u26 26),Z5207,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2348,Z6151,Z2348,Z2348⟩,⟨Z3209,(R Z7009 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z647 79),Z4545,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1500,Z5372,Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z6298,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R Z7177 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4782 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1774 36),Z5607,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2779 u38 38),Z6567,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3642,(R Z7338 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R Z7675 u92 92),(R u65 Z66 65)⟩,⟨Z1093,Z5085,Z1093,Z1093⟩,⟨Z2125,Z5865,Z2125,Z2125⟩,⟨Z3084,(R Z6704 u118 118),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z441 65),Z4298,Z7793,(R u65 Z441 65)⟩,⟨(R u90 Z1333 90),Z5255,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2397 u106 106),(R Z6195 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3247 63),(R Z7043 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z697,(R (R Z4660 u42 42) u106 106),Z697,Z697⟩,⟨Z1534,Z5431,Z1534,Z1534⟩,⟨(R u49 Z2597 49),Z6416,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R (R Z7227 u82 82) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z917,(R Z4805 u72 72),Z917,Z917⟩,⟨(R u36 Z1830 36),Z5658,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2850 127),(R Z6594 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3688,(R Z7429 u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),(R Z3992 u72 72),(R Z7695 u118 118),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨Z1168,Z5125,Z1168,Z1168⟩,⟨Z2229,(R Z6054 u92 92),Z2229,Z2229⟩,⟨Z3118,(R (R Z6910 u82 82) u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z496 76),Z4354,(R (R Z7825 u104 104) u118 118),(R u76 Z496 76)⟩,⟨(R Z1389 u92 92),(R (R Z5297 u42 42) u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2478,(R Z6216 u82 82),Z2478,Z2478⟩,⟨Z3264,(R Z7114 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z728 15),Z4701,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5453,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2666 36),(R (R Z6487 u92 92) u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3547,(R Z7247 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z970,(R Z4837 u72 72),Z970,Z970⟩,⟨(R u102 Z1905 102),(R (R Z5733 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6620,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,⟨Z3741,(R Z7486 u118 118),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R Z7642 u92 92),(R u1 Z12 1)⟩,⟨Z1053,(R (R (R Z4885 u42 42) u72 72) u106 106),Z1053,Z1053⟩,⟨Z2002,Z5823,Z2002,Z2002⟩,⟨(R (R Z2988 u26 26) u42 42),Z6655,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R Z272 u38 38),Z4128,Z7737,(R Z272 u38 38)⟩,⟨(R u24 Z1195 24),Z5189,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2316,Z6107,Z2316,Z2316⟩,⟨Z3177,(R (R Z6980 u92 92) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R (R Z4488 u42 42) u106 106),(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1478,(R (R Z5345 u42 42) u106 106),Z1478,Z1478⟩,⟨(R u113 Z2529 113),(R Z6267 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3316,(R Z7152 u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z754 79),(R Z4765 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5504,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),Z6548,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,(R Z7284 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R (R Z7660 u92 92) u104 104),(R u65 Z32 65)⟩,⟨Z1081,(R Z4903 u72 72),Z1081,Z1081⟩,⟨(R u36 Z2049 36),(R (R Z5848 u42 42) u106 106),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3037 63),(R Z6682 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z349 u72 72),Z4236,(R Z7761 u118 118),(R Z349 u72 72)⟩,⟨(R u90 Z1262 90),Z5214,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2364,(R Z6164 u118 118),Z2364,Z2364⟩,⟨Z3222,(R Z7019 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4624 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1509,(R (R Z5399 u42 42) u106 106),Z1509,Z1509⟩,⟨(R u49 Z2547 49),Z6312,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3415,(R Z7185 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4787 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),(R (R Z5635 u42 42) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2815 63),Z6572,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3654,Z7350,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R (R Z7680 u92 92) u118 118),(R u1 Z104 1)⟩,⟨Z1110,Z5094,Z1110,Z1110⟩,⟨(R Z2134 u106 106),Z5895,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3091,(R Z6711 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z450 65),Z4304,(R Z7799 u104 104),(R u65 Z450 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5261 u42 42) u106 106),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7052 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z708,(R (R Z4664 u42 42) u106 106),Z708,Z708⟩,⟨(R u90 Z1539 90),Z5437,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2622 113),Z6430,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3496,(R (R Z7233 u82 82) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z948,(R Z4810 u72 72),Z948,Z948⟩,⟨(R u36 (R Z1843 u4 4) 36),(R (R Z5690 u42 42) u106 106),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u24 Z2863 24),Z6600,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3699,(R Z7442 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4006 u72 72),(R Z7703 u118 118),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),Z5136,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2240,Z6066,Z2240,Z2240⟩,⟨(R Z3122 u92 92),(R (R Z6915 u82 82) u118 118),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z512,Z4360,(R Z7829 u104 104),Z512⟩,⟨Z1399,Z5304,Z1399,Z1399⟩,⟨(R Z2502 u104 104),(R Z6222 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3268 63),Z7119,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4716,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5460,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2680,(R Z6507 u104 104),Z2680,Z2680⟩,⟨Z3559,(R Z7252 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u24 Z975 24),(R Z4847 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1955 102),(R (R Z5737 u42 42) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2932 49),(R Z6631 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3747,(R Z7581 u104 104),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R Z7646 u92 92),(R u65 Z20 65)⟩,⟨Z1063,(R Z4889 u72 72),Z1063,Z1063⟩,⟨(R Z2025 u104 104),Z5833,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u90 Z2995 90),Z6663,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u102 Z292 102),Z4176,(R Z7741 u104 104),(R u102 Z292 102)⟩,⟨(R u24 Z1199 24),Z5195,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2328,Z6136,Z2328,Z2328⟩,⟨Z3194,(R Z6985 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u76 (R u68 Z609 68) 76),(R (R Z4528 u42 42) u106 106),(R u76 (R u68 Z609 68) 76),(R u76 (R u68 Z609 68) 76)⟩,⟨Z1490,Z5360,Z1490,Z1490⟩,⟨(R u113 Z2533 113),Z6275,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3322,(R Z7157 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z761 15),(R Z4771 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5508,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2750 u118 118),Z6555,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3619,(R (R Z7288 u82 82) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7666 u92 92),(R u1 Z41 1)⟩,⟨Z1085,Z5061,Z1085,Z1085⟩,⟨Z2096,(R (R Z5852 u42 42) u106 106),Z2096,Z2096⟩,⟨(R u127 Z3051 127),Z6687,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4256,(R Z7768 u118 118),(R u1 Z408 1)⟩,⟨(R u90 Z1268 90),Z5221,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2376 102),(R Z6174 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3228 u118 118),(R Z7029 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z671,Z4638,Z671,Z671⟩,⟨Z1516,Z5405,Z1516,Z1516⟩,⟨(R u49 Z2551 49),Z6335,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,(R Z7193 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4793 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z5640,Z1817,Z1817⟩,⟨(R u63 Z2826 63),Z6579,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,(R Z7380 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3931,(R (R Z7685 u92 92) u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5098,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2209,Z5931,Z2209,Z2209⟩,⟨Z3096,(R Z6894 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4328,Z7809,(R (R Z481 u12 12) u42 42)⟩,⟨Z1344,Z5266,Z1344,Z1344⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6206 u82 82) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z7081,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z715,Z4676,Z715,Z715⟩,⟨(R u90 Z1543 90),Z5442,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2633 113),(R Z6454 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3514,(R (R Z7237 u82 82) u92 92),Z3514,Z3514⟩⟩,⟨⟨Z952,(R Z4827 u72 72),Z952,Z952⟩,⟨Z1891,Z5704,Z1891,Z1891⟩,⟨(R u24 Z2875 24),Z6608,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3706,(R Z7454 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4020 u72 72),(R (R Z7716 u104 104) u118 118),(R u65 Z227 65)⟩,⟨(R u24 Z1183 24),Z5145,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2248,Z6078,Z2248,Z2248⟩,⟨(R u63 Z3128 63),Z6935,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4368,(R Z7842 u118 118),(R u15 Z531 15)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5311,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u49 Z2509 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),Z7125,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4732,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u24 Z1624 24),(R (R Z5481 u42 42) u106 106),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2688,Z6530,Z2688,Z2688⟩,⟨Z3575,(R (R Z7258 u82 82) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u24 Z983 24),(R Z4853 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5743,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u113 Z2947 113),(R Z6636 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3760,Z7604,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R (R Z7650 u92 92) u118 118),(R u65 Z24 65)⟩,⟨Z1072,(R Z4894 u72 72),Z1072,Z1072⟩,⟨(R u36 Z2035 36),(R (R Z5839 u42 42) u106 106),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u90 Z3009 90),Z6671,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z308 15),Z4193,Z7747,(R u15 Z308 15)⟩,⟨(R u24 Z1203 24),(R (R Z5201 u42 42) u106 106),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2343,(R Z6144 u104 104),Z2343,Z2343⟩,⟨Z3198,Z6995,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z622 15),Z4541,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,Z5367,Z1495,Z1495⟩,⟨(R u113 Z2538 113),Z6283,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R Z7170 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4777 u42 42) u72 72) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1770 36),Z5597,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2775,(R Z6562 u118 118),Z2775,Z2775⟩,⟨Z3635,(R Z7332 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R (R Z7670 u92 92) u104 104),(R u1 Z45 1)⟩,⟨(R u24 Z1089 24),Z5071,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2108 u42 42),Z5856,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3062 127),(R Z6696 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4282,(R Z7779 u104 104),(R u1 Z426 1)⟩,⟨Z1287,Z5243,Z1287,Z1287⟩,⟨Z2384,(R (R Z6186 u82 82) u92 92),Z2384,Z2384⟩,⟨(R u63 Z3235 63),Z7035,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z691,(R (R Z4652 u42 42) u106 106),Z691,Z691⟩,⟨Z1529,Z5412,Z1529,Z1529⟩,⟨(R (R Z2593 u82 82) u118 118),Z6346,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3460,(R Z7199 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R Z886 u26 26),(R Z4798 u72 72),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u36 Z1823 36),Z5651,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u127 Z2841 127),Z6587,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3680,(R Z7397 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3984 u72 72),Z7689,(R u65 Z129 65)⟩,⟨(R u24 Z1133 24),Z5115,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2218,(R Z6034 u82 82),Z2218,Z2218⟩,⟨Z3108,(R (R Z6905 u82 82) u92 92),Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),(R (R Z4343 u42 42) u106 106),(R (R Z7821 u104 104) u118 118),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1366,(R (R Z5292 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2469,(R Z6211 u82 82),Z2469,Z2469⟩,⟨(R u127 Z3259 127),(R Z7110 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z720,Z4692,Z720,Z720⟩,⟨Z1550,Z5448,Z1550,Z1550⟩,⟨Z2645,(R Z6474 u92 92),Z2645,Z2645⟩,⟨Z3525,(R Z7243 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z965,(R Z4833 u72 72),Z965,Z965⟩,⟨(R Z1896 u38 38),Z5728,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6615,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3722,(R (R Z7472 u104 104) u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4030 u72 72),(R Z7725 u118 118),(R u65 Z238 65)⟩,⟨(R u24 Z1187 24),(R (R Z5174 u42 42) u106 106),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u76 Z2275 76),Z6087,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3153 127),(R Z6964 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4444 u42 42) u106 106),(R Z7848 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,Z5316,Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6234,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),Z7132,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4755 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1656 u88 88),(R (R Z5490 u42 42) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2697 u100 100),Z6539,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3586,(R (R Z7265 u82 82) u104 104),Z3586,Z3586⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4857 u72 72),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5749,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u113 Z2956 113),(R Z6643 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3764,(R Z7617 u104 104),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R Z7638 u92 92),(R u1 Z7 1)⟩,⟨Z1048,(R Z4881 u72 72),Z1048,Z1048⟩,⟨Z1993,(R (R Z5818 u42 42) u106 106),Z1993,Z1993⟩,⟨Z2976,(R Z6651 u104 104),Z2976,Z2976⟩⟩,⟨⟨Z258,(R Z4040 u72 72),Z7731,Z258⟩,⟨(R u24 Z1192 24),Z5183,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2300,(R Z6103 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R Z6977 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4468,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z5326,Z1470,Z1470⟩,⟨(R u113 Z2526 113),Z6262,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),Z7144,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4762 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5498,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6544 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,(R (R Z7275 u82 82) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3849,(R Z7657 u92 92),(R u65 Z29 65)⟩,⟨(R u24 Z1078 24),(R Z4900 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2040,(R (R Z5845 u42 42) u106 106),Z2040,Z2040⟩,⟨(R u63 Z3024 63),Z6678,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4210,(R Z7753 u104 104),(R u79 Z343 79)⟩,⟨(R Z1257 u26 26),Z5209,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2351,Z6156,Z2351,Z2351⟩,⟨Z3210,(R Z7016 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z648 79),Z4547,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1502,Z5393,Z1502,Z1502⟩,⟨(R u49 Z2544 49),(R Z6302 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R (R Z7181 u82 82) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4783 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1791,Z5629,Z1791,Z1791⟩,⟨Z2806,Z6568,Z2806,Z2806⟩,⟨Z3644,(R Z7339 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R (R Z7676 u92 92) u118 118),(R u65 Z68 65)⟩,⟨Z1094,Z5089,Z1094,Z1094⟩,⟨(R Z2130 u106 106),Z5866,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3085,Z6706,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z446 65),Z4301,Z7795,(R u65 Z446 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5256,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2401,(R Z6196 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z702,(R (R Z4661 u42 42) u106 106),Z702,Z702⟩,⟨Z1535,Z5432,Z1535,Z1535⟩,⟨(R u49 Z2598 49),(R Z6423 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,(R (R Z7228 u82 82) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z939,(R (R (R Z4806 u42 42) u72 72) u106 106),Z939,Z939⟩,⟨(R u36 Z1832 36),Z5659,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u127 Z2852 127),(R Z6595 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3694,(R Z7433 u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z194,(R Z3998 u72 72),(R Z7698 u104 104),Z194⟩,⟨Z1171,Z5127,Z1171,Z1171⟩,⟨Z2236,Z6062,Z2236,Z2236⟩,⟨(R Z3119 u92 92),(R Z6912 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4356,(R Z7826 u104 104),(R u90 (R u76 Z497 76) 90)⟩,⟨(R Z1390 u92 92),Z5299,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2479,(R Z6218 u82 82),Z2479,Z2479⟩,⟨(R u63 Z3265 63),(R Z7115 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4706,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5456,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2667 36),(R Z6490 u92 92),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3553,(R Z7248 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u24 Z971 24),(R Z4838 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1906 102),(R (R Z5734 u42 42) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2912,(R Z6624 u118 118),Z2912,Z2912⟩,⟨Z3742,(R Z7488 u118 118),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R Z7643 u92 92),(R u1 Z15 1)⟩,⟨Z1057,(R (R (R Z4886 u42 42) u72 72) u106 106),Z1057,Z1057⟩,⟨Z2015,Z5824,Z2015,Z2015⟩,⟨(R (R Z2989 u26 26) u42 42),Z6656,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z282 102),Z4146,Z7738,(R u102 Z282 102)⟩,⟨(R u24 Z1196 24),Z5191,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2318,Z6130,Z2318,Z2318⟩,⟨Z3182,(R Z6981 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4500,(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1479,Z5348,Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R Z6268 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R Z7154 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z757 79),(R Z4767 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5505,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),Z6551,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,(R (R Z7285 u82 82) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7661 u92 92),(R u65 Z34 65)⟩,⟨Z1082,Z5057,Z1082,Z1082⟩,⟨Z2050,(R (R Z5849 u42 42) u106 106),Z2050,Z2050⟩,⟨(R u127 Z3045 127),(R Z6683 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4241,Z7762,(R u24 Z369 24)⟩,⟨(R u90 Z1264 90),(R (R Z5215 u42 42) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6167,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3224 u118 118),(R (R Z7020 u104 104) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4628,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,(R (R Z5400 u42 42) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2548 49),Z6314,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,(R (R Z7190 u82 82) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4788 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),(R (R Z5636 u42 42) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2820 63),(R Z6574 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3656,(R Z7355 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3884,(R Z7681 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z5095 u42 42) u106 106),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2135,Z5903,Z2135,Z2135⟩,⟨Z3092,(R Z6884 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z452 65),Z4310,(R Z7800 u104 104),(R u65 Z452 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5262,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z7057,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z711,(R (R Z4665 u42 42) u106 106),Z711,Z711⟩,⟨Z1540,Z5438,Z1540,Z1540⟩,⟨(R u113 Z2623 113),Z6431,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3498,(R (R Z7234 u82 82) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z949,(R Z4811 u72 72),Z949,Z949⟩,⟨(R u36 (R Z1844 u4 4) 36),(R (R Z5691 u42 42) u106 106),(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨Z2871,(R Z6602 u104 104),Z2871,Z2871⟩,⟨Z3701,(R Z7446 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4007 u72 72),(R Z7713 u104 104),(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),(R (R Z5141 u42 42) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2241,Z6067,Z2241,Z2241⟩,⟨(R Z3123 u92 92),(R Z6916 u82 82),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u15 Z524 15),Z4361,(R (R Z7830 u104 104) u118 118),(R u15 Z524 15)⟩,⟨Z1401,Z5307,Z1401,Z1401⟩,⟨Z2503,(R Z6223 u82 82),Z2503,Z2503⟩,⟨(R u63 Z3269 63),Z7120,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4722,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1606,Z5461,Z1606,Z1606⟩,⟨Z2682,Z6514,Z2682,Z2682⟩,⟨Z3560,(R Z7254 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u24 Z977 24),(R Z4848 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1957 102),Z5738,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2940 113),(R Z6632 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3756,(R Z7590 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R Z7647 u92 92),(R u65 Z21 65)⟩,⟨Z1064,(R Z4890 u72 72),Z1064,Z1064⟩,⟨(R Z2027 u104 104),Z5834,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u90 Z2998 90),Z6664,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u102 Z293 102),Z4180,Z7743,(R u102 Z293 102)⟩,⟨(R u24 Z1200 24),Z5196,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2330,Z6139,Z2330,Z2330⟩,⟨Z3195,Z6989,Z3195,Z3195⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4530,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1491,Z5361,Z1491,Z1491⟩,⟨(R u113 Z2534 113),Z6276,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,Z7162,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z762 15),(R Z4772 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1757 102),Z5587,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2755,Z6558,Z2755,Z2755⟩,⟨Z3620,(R (R Z7290 u82 82) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R (R Z7667 u92 92) u104 104),(R u1 Z42 1)⟩,⟨Z1086,Z5062,Z1086,Z1086⟩,⟨(R Z2104 u42 42),Z5853,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3056 127),Z6688,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4266,(R Z7769 u104 104),(R u1 Z414 1)⟩,⟨(R u90 Z1271 90),Z5235,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2377,(R Z6176 u82 82),Z2377,Z2377⟩,⟨(R Z3229 u118 118),Z7030,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z688,Z4640,Z688,Z688⟩,⟨Z1520,Z5406,Z1520,Z1520⟩,⟨(R u113 Z2569 113),Z6336,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,(R (R Z7195 u82 82) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4795 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1819 36),Z5643,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2834 127),Z6580,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3666,(R (R Z7381 u104 104) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3946 u42 42) u106 106),(R Z7686 u92 92),(R u65 Z126 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z5099,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2212,Z5934,Z2212,Z2212⟩,⟨Z3099,(R Z6899 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z4340,(R Z7817 u118 118),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1355,Z5267,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6207 u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7107 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z717,Z4680,Z717,Z717⟩,⟨(R u90 Z1544 90),Z5443,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2634 113),(R Z6455 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R Z7238 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z960,(R Z4830 u72 72),Z960,Z960⟩,⟨(R Z1892 u38 38),Z5706,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u24 Z2878 24),Z6610,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3716,(R Z7459 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4022 u42 42) u72 72) u106 106),(R Z7717 u104 104),(R u65 Z232 65)⟩,⟨(R u24 Z1184 24),Z5146,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u36 Z2250 36),Z6079,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3140 63),(R Z6939 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4426,Z7843,(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5312,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u49 Z2510 49),(R Z6230 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),(R Z7126 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4751 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,Z5484,Z1629,Z1629⟩,⟨Z2691,Z6535,Z2691,Z2691⟩,⟨Z3581,(R Z7260 u82 82),Z3581,Z3581⟩⟩,⟨⟨Z985,(R Z4854 u72 72),Z985,Z985⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5744,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u113 Z2952 113),(R Z6639 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3761,Z7611,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R Z7651 u92 92),(R u65 Z25 65)⟩,⟨Z1074,(R Z4895 u72 72),Z1074,Z1074⟩,⟨(R u36 Z2036 36),(R (R Z5840 u42 42) u106 106),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z3012 u106 106),Z6672,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4194,(R Z7748 u104 104),(R u15 Z309 15)⟩,⟨(R u24 Z1204 24),Z5204,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2344,Z6147,Z2344,Z2344⟩,⟨Z3199,(R Z6999 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z634 15),Z4542,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,Z5369,Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R Z6286 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,Z7171,Z3327,Z3327⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4778 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1771 36),(R (R Z5601 u42 42) u106 106),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2776 u38 38),(R Z6563 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3637,(R Z7333 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R (R (R Z7671 u92 92) u104 104) u118 118),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u24 Z1090 24),Z5072,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2109,Z5857,Z2109,Z2109⟩,⟨(R u127 Z3063 127),Z6700,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4286 u42 42) u106 106),(R (R Z7780 u104 104) u118 118),(R u65 Z434 65)⟩,⟨(R u90 Z1320 90),Z5244,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u102 Z2388 102),(R (R Z6188 u82 82) u92 92),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3237 63),(R Z7036 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,(R (R Z4654 u42 42) u106 106),Z692,Z692⟩,⟨(R u90 Z1531 90),Z5413,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2594,(R Z6402 u92 92),Z2594,Z2594⟩,⟨Z3465,(R (R Z7200 u82 82) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z887,(R Z4800 u72 72),Z887,Z887⟩,⟨(R u36 Z1824 36),Z5655,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2846 127),Z6588,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3683,(R Z7424 u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3986 u72 72),(R Z7690 u104 104),(R u65 Z130 65)⟩,⟨(R u24 Z1136 24),Z5116,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2219,Z6038,Z2219,Z2219⟩,⟨Z3109,(R Z6906 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4344 u42 42) u106 106),(R Z7822 u104 104),(R u76 Z486 76)⟩,⟨Z1381,(R (R Z5294 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2475,(R Z6212 u82 82),Z2475,Z2475⟩,⟨(R u127 Z3260 127),(R (R Z7111 u92 92) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z722,Z4694,Z722,Z722⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5450,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,(R Z6476 u92 92),Z2647,Z2647⟩,⟨Z3536,(R Z7244 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z966,(R Z4834 u72 72),Z966,Z966⟩,⟨(R u102 Z1899 102),Z5729,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6616,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,⟨Z3724,(R Z7473 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4032 u72 72),Z7726,(R u65 Z239 65)⟩,⟨(R u24 Z1188 24),(R (R Z5175 u42 42) u106 106),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u76 Z2278 76),Z6091,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3154 127),Z6970,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4456,Z7850,(R u79 Z550 79)⟩,⟨Z1464,(R (R Z5320 u42 42) u106 106),Z1464,Z1464⟩,⟨(R u49 Z2518 49),Z6242,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),Z7134,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4756 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5491 u42 42) u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2698 u100 100),Z6540,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3587,(R Z7267 u82 82),Z3587,Z3587⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4858 u72 72),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z1977,Z5750,Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z6644 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3765,Z7626,Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28312 ok28312)
