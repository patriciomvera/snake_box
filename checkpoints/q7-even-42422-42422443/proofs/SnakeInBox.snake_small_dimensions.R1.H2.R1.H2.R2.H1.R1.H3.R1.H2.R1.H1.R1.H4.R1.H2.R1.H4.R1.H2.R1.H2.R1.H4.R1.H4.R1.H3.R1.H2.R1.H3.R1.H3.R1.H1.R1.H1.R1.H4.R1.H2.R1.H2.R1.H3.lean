import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s25525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301994975412276) (lf 57349) (lf 57349)) (node (lf 10773132750418740527108) (lf 1008901980485435436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933972369429) (lf 1117010363385823316) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293449) (lf 972858891157831700) (lf 3293449) (lf 3293449))) (node (node (lf 2885787659) (lf 1117002671837872200) (lf 2885787659) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 9150395804158429397038) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101288605) (lf 11409285162) (lf 15101288605) (lf 15101288605)) (node (lf 3473729) (lf 11409457194) (lf 3473729) (lf 3473729))) (node (node (lf 720655664502898824) (lf 6715425569931664982032) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953493661) (lf 927840484922605620) (lf 12953493661) (lf 12953493661)) (node (lf 16040911047) (lf 666607518889443336) (lf 16040911047) (lf 16040911047)) (node (lf 3375473) (lf 118754504409176) (lf 3375473) (lf 3375473))) (node (node (lf 1286173) (lf 8855220867485170778140) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 8043681241621995257920) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528305913909) (lf 765688909446594572) (lf 66528305913909) (lf 66528305913909)) (lf 864780749122306076))) (node (node (node (lf 1204363) (lf 878304194132918326) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 100061195714604) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 891817738707189768) (lf 119311441748119) (lf 119311441748119)) (node (lf 3473689) (lf 972885277557686308) (lf 3473689) (lf 3473689))) (node (node (lf 24740957921293) (lf 1117005970372755534) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852171315) (lf 8855301942174068244526) (lf 7852171315) (lf 7852171315)) (node (lf 1827023) (lf 107764958167108) (lf 1827023) (lf 1827023)) (node (lf 3162443) (lf 11946328114) (lf 3162443) (lf 3162443))) (node (node (lf 3557007381) (lf 7527109330774125920272) (lf 3557007381) (lf 3557007381)) (node (lf 1581217) (lf 7379562420672666271798) (lf 1581217) (lf 1581217)) (node (lf 7315742795) (lf 765686710691774472) (lf 7315742795) (lf 7315742795)) (lf 3359103)) (node (node (lf 10805813397) (lf 8855256896282189807644) (lf 10805813397) (lf 10805813397)) (node (lf 99740291233317385855918146) (lf 1008911876090396736) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2039929) (lf 9396125708) (lf 2039929) (lf 2039929)) (lf 107214061027372))) (node (node (node (lf 4630814725) (lf 927848738104918074) (lf 4630814725) (lf 4630814725)) (node (lf 1351139264859291684) (lf 1116998268757737516) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 6510288983) (lf 12818939916) (lf 6510288983) (lf 6510288983)) (node (lf 3309861) (lf 7231889380094826070054) (lf 3309861) (lf 3309861))) (node (node (lf 918813498284261508) (lf 1080987068958376032) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135801968418983) (lf 7084369478396991160372) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 14496292952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408215) (lf 972885278900027460) (lf 3408215) (lf 3408215))) (node (node (lf 188423) (lf 8265060158517142978576) (lf 188423) (lf 188423)) (node (lf 125907840344261) (lf 8265069186607118663734) (lf 125907840344261) (lf 125907840344261)) (node (lf 1957999) (lf 115457848393736) (lf 1957999) (lf 1957999)) (lf 878301992559493136)) (node (node (lf 1319063) (lf 9150449837458353291292) (lf 1319063) (lf 1319063)) (node (lf 13758980293) (lf 8265060189303468556360) (lf 13758980293) (lf 13758980293)) (node (lf 8255135803) (lf 91269397528596) (lf 8255135803) (lf 8255135803)) (lf 113262784528428))) (node (node (node (lf 13355835527) (lf 963877535526600768) (lf 13355835527) (lf 13355835527)) (node (lf 1581231) (lf 123151745450028) (lf 1581231) (lf 1581231)) (node (lf 136903762043081) (lf 108864469516324) (lf 136903762043081) (lf 136903762043081)) (node (lf 3506479) (lf 972868786762481702) (lf 3506479) (lf 3506479))) (node (node (lf 13892706439) (lf 810727101253910544) (lf 13892706439) (lf 13892706439)) (node (lf 1405189058732671028) (lf 864790090139303988) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 1876069) (lf 6124949611188743929864) (lf 1876069) (lf 1876069)) (node (lf 3539297) (lf 118760812511306) (lf 3539297) (lf 3539297))) (node (node (lf 729097) (lf 900805692213264412) (lf 729097) (lf 729097)) (node (lf 113812943986823) (lf 8043681238323460374586) (lf 113812943986823) (lf 113812943986823)) (node (lf 70926084186217) (lf 7969660049559096819724) (lf 70926084186217) (lf 70926084186217)) (lf 1008913528579162128)) (node (node (lf 794657) (lf 8265105201110486532124) (lf 794657) (lf 794657)) (node (lf 50033618231379) (lf 981896874993287244) (lf 50033618231379) (lf 50033618231379)) (node (lf 8658034753) (lf 108861583835156) (lf 8658034753) (lf 8658034753)) (lf 878304193596047406)))) (node (node (node (node (lf 90119) (lf 900827139937992756) (lf 90119) (lf 90119)) (node (lf 88255274414894044026257412) (lf 864790088797028396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 64327403610181) (lf 1117024657037197396) (lf 64327403610181) (lf 64327403610181)) (node (lf 3244301) (lf 972868784883023908) (lf 3244301) (lf 3244301))) (node (node (lf 9597722763) (lf 981896882039767116) (lf 9597722763) (lf 9597722763)) (node (lf 133602945179827) (lf 8264961095818015064110) (lf 133602945179827) (lf 133602945179827)) (node (lf 1843405) (lf 882810542271004722) (lf 1843405) (lf 1843405)) (node (lf 3178821) (lf 7969876243231931924530) (lf 3178821) (lf 3178821))) (node (node (lf 5570453523) (lf 7527082309176361648144) (lf 5570453523) (lf 5570453523)) (node (lf 105565599989916) (lf 1080962874132299828) (lf 105565599989916) (lf 105565599989916)) (node (lf 15503777959) (lf 9127100424) (lf 15503777959) (lf 15503777959)) (lf 3539313)) (node (node (lf 1279039888305635348) (lf 7379508363183486566428) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 110514274869385) (lf 7600977398250670227520) (lf 110514274869385) (lf 110514274869385)) (node (lf 112434528969722038816768052) (lf 801717707270930444) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 927831143905607708))) (node (node (node (lf 1597587) (lf 918841538581725238) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 864793387331960876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118211661586583) (lf 945860934235734024) (lf 118211661586583) (lf 118211661586583)) (node (lf 3473693) (lf 14093533220) (lf 3473693) (lf 3473693))) (node (node (lf 42334217805837) (lf 131954482479188) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557072917) (lf 8855337970971087274030) (lf 3557072917) (lf 3557072917)) (node (lf 12987084341976450662432) (lf 13288333382) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3440975) (lf 7969885260326791331908) (lf 3440975) (lf 3440975))) (node (node (lf 46732801187861) (lf 7527136352371890192400) (lf 46732801187861) (lf 46732801187861)) (node (lf 614467) (lf 8043645207327418089526) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 7748515291257270468616) (lf 16040943787) (lf 16040943787)) (lf 3506559)) (node (node (lf 10537312397) (lf 837755298235498524) (lf 10537312397) (lf 10537312397)) (node (lf 120410416455883) (lf 8855401031261475225664) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121131097) (lf 945832895347048460) (lf 8121131097) (lf 8121131097)) (lf 107214463729708))) (node (node (node (lf 10000375941) (lf 1008908582051905594) (lf 10000375941) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 1080973869248479276) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53332287332425) (lf 105013292859412) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227943) (lf 107763280150566) (lf 3227943) (lf 3227943))) (node (node (lf 1171471) (lf 702640709660016656) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161174) (lf 8264961099116549947444) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876163) (lf 1564780) (lf 1876163) (lf 1876163)) (node (lf 3359067) (lf 107759925035076) (lf 3359067) (lf 3359067))) (node (node (lf 5838921751) (lf 1080943082922999824) (lf 5838921751) (lf 5838921751)) (node (lf 1026932878649893058) (lf 1116992771199762486) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16175194347) (lf 9127755784) (lf 16175194347) (lf 16175194347)) (lf 878307490117713936)) (node (node (lf 1269903) (lf 8855337961075482624028) (lf 1269903) (lf 1269903)) (node (lf 112713499443340) (lf 963880277192114248) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007735) (lf 7231889370199221420052) (lf 1007735) (lf 1007735)) (lf 119857706909740))) (node (node (node (lf 1122313) (lf 1008913531800387648) (lf 1122313) (lf 1122313)) (node (lf 16174669969) (lf 1080981565829988396) (lf 16174669969) (lf 16174669969)) (node (lf 136354006221000) (lf 115461539381284) (lf 136354006221000) (lf 136354006221000)) (node (lf 3309875) (lf 801734199408476202) (lf 3309875) (lf 3309875))) (node (node (lf 10035172900632860393480) (lf 918813493921415184) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11584834533905444192282) (lf 8855301945472603127860) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7047258149) (lf 7305541231908302716936) (lf 7047258149) (lf 7047258149)) (node (lf 3309923) (lf 111057923014730) (lf 3309923) (lf 3309923))) (node (node (lf 1946378251) (lf 963856087935975452) (lf 1946378251) (lf 1946378251)) (node (lf 8486430125394151096454) (lf 8855355991966666555450) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974510) (lf 801717702841630732) (lf 1974510) (lf 1974510)) (lf 1116999919636250640)) (node (node (lf 10805813393) (lf 8855419025868775440412) (lf 10805813393) (lf 10805813393)) (node (lf 63228026183699) (lf 8855401037858544992332) (lf 63228026183699) (lf 63228026183699)) (node (lf 3162371) (lf 7748542319452104507412) (lf 3162371) (lf 3162371)) (lf 918841538044854318)))) (node (node (node (node (lf 1138821) (lf 107214463991860) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 981883680853491756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12544182333624451366932) (lf 860264503768612872) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3408145) (lf 93465468026916) (lf 3408145) (lf 3408145))) (node (node (lf 11476787339) (lf 1117004870861127756) (lf 11476787339) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 837765193840148526) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123159933714588) (lf 11946156082) (lf 123159933714588) (lf 123159933714588)) (node (lf 3293509) (lf 7969885250431186681906) (lf 3293509) (lf 3293509))) (node (node (lf 14161191059) (lf 8264952072126085890064) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 8855446060660679245876) (lf 516151) (lf 516151)) (node (lf 62129454227529) (lf 6272640657369000624136) (lf 62129454227529) (lf 62129454227529)) (lf 3309941)) (node (node (lf 86322065875085) (lf 8043591149838238384156) (lf 86322065875085) (lf 86322065875085)) (node (lf 972888033719779464) (lf 8265060184905422045248) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121147479) (lf 882782500563746828) (lf 8121147479) (lf 8121147479)) (lf 981874339434151964))) (node (node (node (lf 1409359877) (lf 981891933365026870) (lf 1409359877) (lf 1409359877)) (node (lf 1053944579064422562) (lf 900825483422728236) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076798002144061472918) (lf 105012488208392) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3408159) (lf 950308) (lf 3408159) (lf 3408159))) (node (node (lf 81000834017453136196747268) (lf 1080981571400237142) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12148170901) (lf 8855355985369596788782) (lf 12148170901) (lf 12148170901)) (node (lf 123709958062240) (lf 108864469893190) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162451) (lf 115461874925636) (lf 3162451) (lf 3162451))) (node (node (lf 810733704834072708) (lf 8265006115321614434320) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1663171) (lf 900819986669961270) (lf 1663171) (lf 1663171)) (node (lf 62129722712109) (lf 108860778528776) (lf 62129722712109) (lf 62129722712109)) (lf 734172510832263184)) (node (node (lf 270363) (lf 7379562406379015110684) (lf 270363) (lf 270363)) (node (lf 8634004080183119200394) (lf 9150566950839874437184) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712122584) (lf 76973062553612) (lf 16712122584) (lf 16712122584)) (lf 107214866432044))) (node (node (node (lf 2617319431) (lf 1116994973108994106) (lf 2617319431) (lf 2617319431)) (node (lf 11745452199) (lf 981896874993221676) (lf 11745452199) (lf 11745452199)) (node (lf 5973385289) (lf 12819005460) (lf 5973385289) (lf 5973385289)) (node (lf 3309867) (lf 7969885243834116915238) (lf 3309867) (lf 3309867))) (node (node (lf 3154239495) (lf 7084252365015470014480) (lf 3154239495) (lf 3154239495)) (node (lf 450613) (lf 7527109350565335220276) (lf 450613) (lf 450613)) (node (lf 1892547) (lf 115461539594322) (lf 1892547) (lf 1892547)) (node (lf 3539291) (lf 13288407110) (lf 3539291) (lf 3539291))) (node (node (lf 14429642887) (lf 8265123208911926280208) (lf 14429642887) (lf 14429642887)) (node (lf 1026932878448541828) (lf 7379562422871689527354) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943823) (lf 972852294088065032) (lf 16040943823) (lf 16040943823)) (lf 927848735286345744)) (node (node (lf 8191210140627507527822) (lf 7896125283639350624284) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717255) (lf 1117002666804412488) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023663) (lf 97866467393556) (lf 2023663) (lf 2023663)) (lf 131952334995500))) (node (node (node (lf 9740205138888510980100) (lf 1116999922857476160) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174817425) (lf 1117015860944044076) (lf 16174817425) (lf 16174817425)) (node (lf 12765696389844703002650) (lf 12818743332) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3391803) (lf 7969876238833885413418) (lf 3391803) (lf 3391803))) (node (node (lf 1224996691971784712) (lf 1008885487811002384) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12550824091) (lf 8265042163909842763828) (lf 12550824091) (lf 12550824091)) (node (lf 7852564549) (lf 630578721870413832) (lf 7852564549) (lf 7852564549)) (node (lf 3228009) (lf 14093811794) (lf 3228009) (lf 3228009))) (node (node (lf 6107389979) (lf 1116978477548273692) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964805) (lf 1116994970223018042) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986896947) (lf 76972793561100) (lf 7986896947) (lf 7986896947)) (lf 107212853051420)) (node (node (lf 1335331) (lf 810743593928343596) (lf 1335331) (lf 1335331)) (node (lf 102158438020456222074355730) (lf 9150593979034708475980) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 3285391) (lf 9932963860) (lf 3285391) (lf 3285391)) (lf 981880387217866798)))) (node (node (node (node (lf 1138823) (lf 1008913530995081268) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 864791188308672556) (lf 127005875364007) (lf 127005875364007)) (node (lf 103367511432038939215151126) (lf 860280996443275272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522833) (lf 11945787428) (lf 3522833) (lf 3522833))) (node (node (lf 13624500363) (lf 1008919577168183374) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 7379562416274619760686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778319) (lf 105015306780722) (lf 778319) (lf 778319)) (node (lf 3260743) (lf 115460666966066) (lf 3260743) (lf 3260743))) (node (node (lf 14161240211) (lf 819734302656217104) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 7527109351664846848054) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004680) (lf 7231889363602151653384) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473785)) (node (node (lf 10537361549) (lf 7084369465202851627036) (lf 10537361549) (lf 10537361549)) (node (lf 1663051) (lf 8265069192104676802624) (lf 1663051) (lf 1663051)) (node (lf 16712130743) (lf 909804097791148044) (lf 16712130743) (lf 16712130743)) (lf 1080953531236483100))) (node (node (node (lf 2483134469) (lf 878307492936286266) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 963875879145439276) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882133) (lf 765688908842614796) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178789) (lf 7248609316) (lf 3178789) (lf 3178789))) (node (node (lf 112709673787525) (lf 1080983770423492698) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691405335) (lf 1080959575597416494) (lf 3691405335) (lf 3691405335)) (node (lf 876647) (lf 111063493083210) (lf 876647) (lf 876647)) (node (lf 3342675) (lf 13154287684) (lf 3342675) (lf 3342675))) (node (node (lf 810733704834072708) (lf 9150485859658302554128) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 97926681115943860034904130) (lf 918834385179476022) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 110016382146554406048989228) (lf 111059801817096) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 878297594512916496)) (node (node (lf 221199) (lf 7896071240443822080028) (lf 221199) (lf 221199)) (node (lf 59928551710789) (lf 7600977402648716738632) (lf 59928551710789) (lf 59928551710789)) (node (lf 2040024) (lf 972858889278357524) (lf 2040024) (lf 2040024)) (lf 109964249595948))) (node (node (node (lf 10134560903) (lf 918841539252813888) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 113255335444524) (lf 16040452263) (lf 16040452263)) (node (lf 8120967257) (lf 105013293449236) (lf 8120967257) (lf 8120967257)) (node (lf 3359023) (lf 11140956198) (lf 3359023) (lf 3359023))) (node (node (lf 13892722831) (lf 702640712344371216) (lf 13892722831) (lf 13892722831)) (node (lf 532533) (lf 9150422829054728552500) (lf 532533) (lf 532533)) (node (lf 1925283) (lf 12818743400) (lf 1925283) (lf 1925283)) (node (lf 3440993) (lf 972886378143219782) (lf 3440993) (lf 3440993))) (node (node (lf 172041) (lf 810733698323677212) (lf 172041) (lf 172041)) (node (lf 98530627489893313900199942) (lf 8855301948771138011194) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040714415) (lf 6272559594774731063308) (lf 16040714415) (lf 16040714415)) (lf 963877532305375248)) (node (node (lf 4362346525) (lf 9150503880653881835548) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998050958) (lf 9150593976835685220424) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1958079) (lf 7969876226739257507860) (lf 1958079) (lf 1958079)) (lf 878300895061114926))) (node (node (node (lf 13490004101) (lf 963880284506996808) (lf 13490004101) (lf 13490004101)) (node (lf 63225878454323) (lf 7527082325669036064814) (lf 63225878454323) (lf 63225878454323)) (node (lf 120410684874907) (lf 801734198536060970) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 7969903260431649685546) (lf 3350935) (lf 3350935))) (node (node (lf 88520417976457) (lf 6862972500923845558288) (lf 88520417976457) (lf 88520417976457)) (node (lf 1581243) (lf 8043699249423435006004) (lf 1581243) (lf 1581243)) (node (lf 1892455) (lf 81372987424776) (lf 1892455) (lf 1892455)) (node (lf 3195245) (lf 884840) (lf 3195245) (lf 3195245))) (node (node (lf 14698111123) (lf 7379481341585722294300) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964745) (lf 7527172407557188288576) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577880243) (lf 91268860657676) (lf 16577880243) (lf 16577880243)) (lf 878300893853155356)) (node (node (lf 417827) (lf 900815587817930796) (lf 417827) (lf 417827)) (node (lf 1089988771729391762) (lf 1117005965339295822) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3482023) (lf 945837292588253204) (lf 3482023) (lf 3482023)) (lf 1080971124630487086))))) (node (node (node (node (node (lf 155653) (lf 837768497676632116) (lf 155653) (lf 155653)) (node (lf 10773348927599370608674) (lf 1080959575597105196) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 64327135158341) (lf 1008926169741606996) (lf 64327135158341) (lf 64327135158341)) (node (lf 3326217) (lf 81371645968404) (lf 3326217) (lf 3326217))) (node (node (lf 5033271307) (lf 927853686511222860) (lf 5033271307) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 7084369475098456277038) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794253) (lf 105014769811498) (lf 1794253) (lf 1794253)) (node (lf 3506497) (lf 972870985248866346) (lf 3506497) (lf 3506497))) (node (node (lf 1204243) (lf 6862999522521609830416) (lf 1204243) (lf 1204243)) (node (lf 1581237) (lf 8265069185507607035956) (lf 1581237) (lf 1581237)) (node (lf 16040911015) (lf 666607519426314248) (lf 16040911015) (lf 16040911015)) (node (lf 3457393) (lf 118755041280088) (lf 3457393) (lf 3457393))) (node (node (lf 15944730714125) (lf 9150368772665060474908) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745161) (lf 8265042170506912530496) (lf 57730333745161) (lf 57730333745161)) (node (lf 13724918087124272316500) (lf 765688909715030028) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 878307490923020316))) (node (node (node (lf 1335435) (lf 864791194952532022) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 1008906378532012076) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804250415303) (lf 909832137216704520) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375389) (lf 13288128548) (lf 3375389) (lf 3375389))) (node (node (lf 42333143965709) (lf 117660831105108) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140480991253) (lf 9150449847353957941294) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843297) (lf 107764958265412) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 972875383026942002) (lf 3342667) (lf 3342667))) (node (node (lf 5704491029) (lf 8264979093723850162192) (lf 5704491029) (lf 5704491029)) (node (lf 1597507) (lf 7527136373262611120182) (lf 1597507) (lf 1597507)) (node (lf 7315742763) (lf 97865662087176) (lf 7315742763) (lf 7315742763)) (lf 3383707)) (node (node (lf 10805813389) (lf 9150404801462079504412) (lf 10805813389) (lf 10805813389)) (node (lf 99739700883462732043010058) (lf 1080969471202066496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147497) (lf 9396191244) (lf 8121147497) (lf 8121147497)) (lf 98959536521251))) (node (node (node (lf 9463472261) (lf 107214866645050) (lf 9463472261) (lf 9463472261)) (node (lf 1351139264859291660) (lf 918844280247222316) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 66526426882121) (lf 9396019212) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326245) (lf 7305676356389798494246) (lf 3326245) (lf 3326245))) (node (node (lf 918820095555379338) (lf 1117015865977405536) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135801968320663) (lf 7379517383576880857140) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892581) (lf 14967046232) (lf 1892581) (lf 1892581)) (node (lf 3424599) (lf 972885279436898372) (lf 3424599) (lf 3424599))) (node (node (lf 450583) (lf 8855355968876922372112) (lf 450583) (lf 450583)) (node (lf 112713432342661) (lf 963870381587464246) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584211023) (lf 118756383326216) (lf 7584211023) (lf 7584211023)) (lf 837759150552727568)) (node (node (lf 1319055) (lf 7527172387765978988572) (lf 1319055) (lf 1319055)) (node (lf 112713566560397) (lf 8855355999663247949896) (lf 112713566560397) (lf 112713566560397)) (node (lf 1056891) (lf 7969741118750436147220) (lf 1056891) (lf 1056891)) (lf 13086916652))) (node (node (node (lf 11208417415) (lf 981890282822516800) (lf 11208417415) (lf 11208417415)) (node (lf 1433745) (lf 131948912214060) (lf 1433745) (lf 1433745)) (node (lf 136904298930377) (lf 111063492804644) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522863) (lf 7231925411090868355114) (lf 3522863) (lf 3522863))) (node (node (lf 13892968591) (lf 837748699420786704) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 7896071253637961613364) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 6272523563778688778248) (lf 7315726437) (lf 7315726437)) (node (lf 3162467) (lf 13556842570) (lf 3162467) (lf 3162467))) (node (node (lf 10330573015638220111880) (lf 918820090991181852) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 118210990497927) (lf 8855337977568157040698) (lf 118210990497927) (lf 118210990497927)) (node (lf 13577380161132323242088) (lf 666609717912698892) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 1080953530431176720)) (node (node (lf 4362346513) (lf 8855401011470265925660) (lf 4362346513) (lf 4362346513)) (node (lf 63227757764691) (lf 1008918473160163404) (lf 63227757764691) (lf 63227757764691)) (node (lf 8657969249) (lf 891794097059708948) (lf 8657969249) (lf 8657969249)) (lf 864786796906020910)))) (node (node (node (node (lf 155655) (lf 918833290969448500) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 918833285130780716) (lf 1368103) (lf 1368103)) (node (lf 48933972254741) (lf 9150593984532266614870) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 801734195516096548) (lf 3293453) (lf 3293453))) (node (node (lf 10403029131) (lf 1008918479804039244) (lf 10403029131) (lf 10403029131)) (node (lf 102816485367955) (lf 9150404811357684154414) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101173917) (lf 891817741525762098) (lf 15101173917) (lf 15101173917)) (node (lf 3195205) (lf 882803390747803698) (lf 3195205) (lf 3195205))) (node (node (lf 10134659219) (lf 810727103401459728) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 1116991671688134708) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 972852292208590856) (lf 66528037642343) (lf 66528037642343)) (lf 3178869)) (node (node (lf 1279039888305635340) (lf 7527082315773431414812) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 119310502125705) (lf 918839882737614912) (lf 119310502125705) (lf 119310502125705)) (node (lf 13724904574675183108148) (lf 107761535320076) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 927848736091652124))) (node (node (node (lf 7158066364012550996100) (lf 927848737836482614) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 918836583665713196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9076798002144061571270) (lf 972882532000006152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490077) (lf 14496235556) (lf 3490077) (lf 3490077))) (node (node (lf 80999653353768227677749252) (lf 136352529055828) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7852171301) (lf 9150485876150976970798) (lf 7852171301) (lf 7852171301)) (node (lf 1585337444088922144) (lf 945864786217418822) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3457359) (lf 891820485607211076) (lf 3457359) (lf 3457359))) (node (node (lf 83418980840616371454885892) (lf 864770298930003984) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 680003) (lf 8265006136212335362102) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 7969876220142187741192) (lf 15772246187) (lf 15772246187)) (lf 3539327)) (node (node (lf 10537312397) (lf 8264979100320919928860) (lf 10537312397) (lf 10537312397)) (node (lf 129207314800843) (lf 9150548936441364922432) (lf 129207314800843) (lf 129207314800843)) (node (lf 8658034793) (lf 972854492306014220) (lf 8658034793) (lf 8658034793)) (lf 100066497314860))) (node (node (node (lf 13221601413) (lf 1008913531397734458) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 1117002666804314156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 66526963769429) (lf 860280997248581652) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 7969876236634862157862) (lf 3309863) (lf 3309863))) (node (node (lf 3154255887) (lf 6420169578360718196752) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220062870) (lf 8855256909476329340980) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1876131) (lf 884831) (lf 1876131) (lf 1876131)) (node (lf 3391835) (lf 111063962566726) (lf 3391835) (lf 3391835))) (node (node (lf 12282159251) (lf 1116971880478834704) (lf 12282159251) (lf 12282159251)) (node (lf 918844288368394372) (lf 8265123229802647207990) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175194343) (lf 945830696323792904) (lf 16175194343) (lf 16175194343)) (lf 900827137522073616)) (node (node (lf 1237135) (lf 9150485866255372320796) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 981894675970031688) (lf 1695823) (lf 1695823)) (node (lf 1007727) (lf 93468420816916) (lf 1007727) (lf 1007727)) (lf 119859854393388))) (node (node (node (lf 1140924423) (lf 1080969474624847936) (lf 1140924423) (lf 1140924423)) (node (lf 1581201) (lf 1080983764853276716) (lf 1581201) (lf 1581201)) (node (lf 1117015867454570696) (lf 118760074313764) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178809) (lf 801734199945347114) (lf 3178809) (lf 3178809))) (node (node (lf 10035172900632860393480) (lf 79170474704912) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11585104751532957909018) (lf 9150449850652492824628) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852630117) (lf 7453115184498247565320) (lf 7852630117) (lf 7852630117)) (node (lf 3342691) (lf 118761349382226) (lf 3342691) (lf 3342691))) (node (node (lf 3959660571) (lf 981870486713892892) (lf 3959660571) (lf 3959660571)) (node (lf 8486466154191170060422) (lf 9150503897146556252218) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990771) (lf 882782497342259212) (lf 1990771) (lf 1990771)) (lf 85764860043292)) (node (node (lf 15100813457) (lf 8855446047466539712540) (lf 15100813457) (lf 15100813457)) (node (lf 102158438020456222141603906) (lf 9150548943038434689100) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 3187075) (lf 909808495569223700) (lf 3187075) (lf 3187075)) (lf 927848737299611694)))) (node (node (node (node (lf 1204357) (lf 963877534721294388) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 1008905279020367916) (lf 12282355879) (lf 12282355879)) (node (lf 1761367) (lf 860268901815189512) (lf 1761367) (lf 1761367)) (node (lf 3440913) (lf 93465736462372) (lf 3440913) (lf 3440913))) (node (node (lf 13624270987) (lf 113262784577614) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273753084066) (lf 8043618181331607306286) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 794719) (lf 945860937054306354) (lf 794719) (lf 794719)) (node (lf 3342661) (lf 111062620389426) (lf 3342661) (lf 3342661))) (node (node (lf 12013723795) (lf 8855247882485865283600) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 9150593965840568942644) (lf 516143) (lf 516143)) (node (lf 66528037642313) (lf 91268592222216) (lf 66528037642313) (lf 66528037642313)) (lf 3342709)) (node (node (lf 10537361557) (lf 8264952078723155656732) (lf 10537361557) (lf 10537361557)) (node (lf 110514207752328) (lf 8855355995265201438784) (lf 110514207752328) (lf 110514207752328)) (node (lf 8121147447) (lf 108861046964236) (lf 8121147447) (lf 8121147447)) (lf 981891931620196380))) (node (node (node (lf 2483101701) (lf 1008913531129298998) (lf 2483101701) (lf 2483101701)) (node (lf 1053937981793255562) (lf 918839882200645676) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9076798001593970114710) (lf 860268902083624972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3473695) (lf 118754235842596) (lf 3473695) (lf 3473695))) (node (node (lf 86321394720907) (lf 1117010368419266646) (lf 86321394720907) (lf 86321394720907)) (node (lf 12148162708) (lf 7896134300734210031662) (lf 12148162708) (lf 12148162708)) (node (lf 843877) (lf 13557555274) (lf 843877) (lf 843877)) (node (lf 3195219) (lf 118760409858116) (lf 3195219) (lf 3195219))) (node (node (lf 85771907383428) (lf 9150449830861283524624) (lf 85771907383428) (lf 85771907383428)) (node (lf 1728707) (lf 7896107283534492270646) (lf 1728707) (lf 1728707)) (node (lf 62129722466349) (lf 7969885227341442498568) (lf 62129722466349) (lf 62129722466349)) (lf 878287698908119056)) (node (node (lf 270359) (lf 7527136358968959959068) (lf 270359) (lf 270359)) (node (lf 8634058123378647646346) (lf 8855446067257749012544) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2040054) (lf 76973599424524) (lf 2040054) (lf 2040054)) (lf 105564055535660))) (node (node (node (lf 4764803079) (lf 1116999922454822970) (lf 4764803079) (lf 4764803079)) (node (lf 11745452175) (lf 1008918473160097836) (lf 11745452175) (lf 11745452175)) (node (lf 8120901717) (lf 9932890132) (lf 8120901717) (lf 8120901717)) (node (lf 3375405) (lf 115459861659686) (lf 3375405) (lf 3375405))) (node (node (lf 5301985295) (lf 7379400270195359711248) (lf 5301985295) (lf 5301985295)) (node (lf 532535) (lf 837768492375031860) (lf 532535) (lf 532535)) (node (lf 1892515) (lf 115461539659858) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 13288439878) (lf 3318163) (lf 3318163))) (node (node (lf 14429905047) (lf 9150593946049359642640) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 7527136375461634375738) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 74774039298056) (lf 16040943791) (lf 16040943791)) (lf 89619862028304)) (node (node (lf 1318945) (lf 8043699236229295472668) (lf 1318945) (lf 1318945)) (node (lf 131405532684431) (lf 8265105225299742343240) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023647) (lf 7305793440084505690132) (lf 2023647) (lf 2023647)) (lf 136350381572140))) (node (node (node (lf 9731907719) (lf 927851487487967304) (lf 9731907719) (lf 9731907719)) (node (lf 131954281660560) (lf 1117024657037197356) (lf 131954281660560) (lf 131954281660560)) (node (lf 12765696389844702937114) (lf 765703202493775910) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3440955) (lf 882798992432857130) (lf 3440955) (lf 3440955))) (node (node (lf 1224996691971768328) (lf 1080943082922672144) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12550758555) (lf 8855337974269622157364) (lf 12550758555) (lf 12550758555)) (node (lf 7852564517) (lf 666607514057605128) (lf 7852564517) (lf 7852564517)) (node (lf 3309929) (lf 14496366680) (lf 3309929) (lf 3309929))) (node (node (lf 10537361555) (lf 6641611578635998052380) (lf 10537361555) (lf 10537361555)) (node (lf 57729259987013) (lf 9150566947541339553850) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255332403) (lf 76973061996556) (lf 8255332403) (lf 8255332403)) (lf 783715955829489692)) (node (node (lf 303139) (lf 819750793317302316) (lf 303139) (lf 303139)) (node (lf 120410953375891) (lf 9150666036628746534988) (lf 120410953375891) (lf 120410953375891)) (node (lf 3293443) (lf 9932996628) (lf 3293443) (lf 3293443)) (lf 981891932828155950)))) (node (node (node (node (lf 1204359) (lf 1080962877555081268) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 900819985864507436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103367511432038939215052822) (lf 860285394489851912) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277077) (lf 972875381952888868) (lf 3277077) (lf 3277077))) (node (node (lf 7453250302387237781643) (lf 1008919579315667022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 7527136368864564609070) (lf 1482805) (lf 1482805)) (node (lf 1843423) (lf 891820491177246788) (lf 1843423) (lf 1843423)) (node (lf 3293511) (lf 118759201898546) (lf 3293511) (lf 3293511))) (node (node (lf 14161436819) (lf 7896026197850478526480) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 837769591886659638) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044872) (lf 93467615510536) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3187075)) (node (node (lf 1286299) (lf 7527091322972686172188) (lf 1286299) (lf 1286299)) (node (lf 50033081294923) (lf 8855365002464456196160) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577880247) (lf 115458116829196) (lf 16577880247) (lf 16577880247)) (lf 1080971123422527516))) (node (node (node (lf 4630618117) (lf 900827140340645946) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 981890277923356716) (lf 59926403964965) (lf 59926403964965)) (node (lf 5973401685) (lf 860285394758287372) (lf 5973401685) (lf 5973401685)) (node (lf 3195173) (lf 7785480228) (lf 3195173) (lf 3195173))) (node (node (lf 112710479126669) (lf 1117012565295038554) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691307031) (lf 1116988373153251374) (lf 3691307031) (lf 3691307031)) (node (lf 942183) (lf 14094426194) (lf 942183) (lf 942183)) (node (lf 3391829) (lf 7969939303522319876164) (lf 3391829) (lf 3391829))) (node (node (lf 98966516703364) (lf 918813494458548240) (lf 98966516703364) (lf 98966516703364)) (node (lf 97926681079912863791333380) (lf 7896125297933001785398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13429734148749316948012) (lf 7969903241739952013320) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 810737552788455440)) (node (node (lf 188431) (lf 8043645193033766928412) (lf 188431) (lf 188431)) (node (lf 42336231399437) (lf 918844280784126024) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255332443) (lf 81371108507668) (lf 8255332443) (lf 8255332443)) (lf 112161125400620))) (node (node (node (lf 11208302727) (lf 927847087293972544) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 1080977167783411756) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120901705) (lf 105014769303588) (lf 8120901705) (lf 8120901705)) (node (lf 3408175) (lf 11141021734) (lf 3408175) (lf 3408175))) (node (node (lf 11745222795) (lf 8264843985735028801552) (lf 11745222795) (lf 11745222795)) (node (lf 8120705077) (lf 7379562419573154644020) (lf 8120705077) (lf 8120705077)) (node (lf 1990851) (lf 12818743404) (lf 1990851) (lf 1990851)) (node (lf 3473761) (lf 972886378411655238) (lf 3473761) (lf 3473761))) (node (node (lf 5972860937) (lf 819740897712635932) (lf 5972860937) (lf 5972860937)) (node (lf 98531217785703672605851654) (lf 9150449853951027707962) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855513644349823500462) (lf 7231790286609372577804) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 981874338628845584)) (node (node (lf 6509830173) (lf 1008892084881096732) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998018190) (lf 9150666034429723279432) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 135255903944894) (lf 882786897804951572) (lf 135255903944894) (lf 135255903944894)) (lf 819750800632234030))) (node (node (node (lf 13490069641) (lf 981894683016511560) (lf 13490069641) (lf 13490069641)) (node (lf 32439284424723) (lf 810743596075876398) (lf 32439284424723) (lf 32439284424723)) (node (lf 999919527894007962) (lf 891817740988891178) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375425) (lf 118758665027626) (lf 3375425) (lf 3375425))) (node (node (lf 9731940489) (lf 7084333429808762830864) (lf 9731940489) (lf 9731940489)) (node (lf 12550840477) (lf 8265060178308352278580) (lf 12550840477) (lf 12550840477)) (node (lf 7047274567) (lf 7748299118475156291592) (lf 7047274567) (lf 7047274567)) (node (lf 3244397) (lf 950376) (lf 3244397) (lf 3244397))) (node (node (lf 14698111115) (lf 7527055294175667142684) (lf 14698111115) (lf 14698111115)) (node (lf 57729259986953) (lf 7600959383852160712768) (lf 57729259986953) (lf 57729259986953)) (node (lf 16309182643) (lf 6567806579146423091212) (lf 16309182643) (lf 16309182643)) (lf 878301993364799516)) (node (node (lf 1368227) (lf 927837185984806956) (lf 1368227) (lf 1368227)) (node (lf 1089990970752647314) (lf 9150666037728258162766) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3383707) (lf 945837293393559572) (lf 3383707) (lf 3383707)) (lf 1116988376039227438))))) (node (node (node (node (node (lf 286725) (lf 878304193998700596) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 1116988373152940076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734814781461) (lf 1080987063388209236) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 765703198936973348) (lf 3178765) (lf 3178765))) (node (node (lf 2885902347) (lf 112163272949836) (lf 2885902347) (lf 2885902347)) (node (lf 102816619602099) (lf 7600878309163263246382) (lf 102816619602099) (lf 102816619602099)) (node (lf 14698520733) (lf 105014769844266) (lf 14698520733) (lf 14698520733)) (node (lf 3522881) (lf 93465736970282) (lf 3522881) (lf 3522881))) (node (node (lf 3422724115) (lf 7084360451406527102992) (lf 3422724115) (lf 3422724115)) (node (lf 1581213) (lf 963869282075836468) (lf 1581213) (lf 1581213)) (node (lf 16577781959) (lf 765686706262540296) (lf 16577781959) (lf 16577781959)) (node (lf 3482023) (lf 118755041312856) (lf 3482023) (lf 3482023))) (node (node (lf 10477894764999764770828) (lf 6862999529118679597084) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12101460469257547055112) (lf 8855337980866691924032) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13724918087124272316468) (lf 765688910251900940) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 900827138327379996))) (node (node (node (lf 1597579) (lf 878307492667850806) (lf 1597579) (lf 1597579)) (node (lf 58827026571307) (lf 1080963973643681836) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311441649815) (lf 12818907144) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391773) (lf 972886377069330468) (lf 3391773) (lf 3391773))) (node (node (lf 42334217707533) (lf 119859854393428) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412517) (lf 7527172397661583638574) (lf 64324987412517) (lf 64324987412517)) (node (lf 1585337444088922200) (lf 909835989198389318) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3359055) (lf 7453376426261984362564) (lf 3359055) (lf 3359055))) (node (node (lf 5704425477) (lf 9150422809263519252496) (lf 5704425477) (lf 5704425477)) (node (lf 565315) (lf 864791189650931766) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 7305793433487435923464) (lf 7181262891) (lf 7181262891)) (lf 3408255)) (node (node (lf 10805813389) (lf 7084387479601361141788) (lf 10805813389) (lf 10805813389)) (node (lf 99740291179273090748661770) (lf 1116998268757901376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528306077785) (lf 7969939272735994298380) (lf 66528306077785) (lf 66528306077785)) (lf 98966985670700))) (node (node (node (lf 10000343173) (lf 963877535123947578) (lf 10000343173) (lf 10000343173)) (node (lf 1351139264859242508) (lf 963880277192015916) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 5973401673) (lf 105012756545548) (lf 5973401673) (lf 5973401673)) (node (lf 3162407) (lf 765703203366191142) (lf 3162407) (lf 3162407))) (node (node (lf 918820095354028164) (lf 1117024659922944112) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 855784546461073558) (lf 7527091336166825705524) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925349) (lf 1564776) (lf 1925349) (lf 1925349)) (node (lf 3473751) (lf 107759388131396) (lf 3473751) (lf 3473751))) (node (node (lf 712727) (lf 9150503874056812068880) (lf 712727) (lf 712727)) (node (lf 125907571875973) (lf 1008906378532257846) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584210991) (lf 9127657480) (lf 7584210991) (lf 7584210991)) (lf 878304191582781456)) (node (node (lf 1564833) (lf 900805693018800156) (lf 1564833) (lf 1564833)) (node (lf 13758980237) (lf 9150503904843137646664) (lf 13758980237) (lf 13758980237)) (node (lf 1056887) (lf 747678909788897300) (lf 1056887) (lf 1056887)) (lf 117658683621420))) (node (node (node (lf 13355901063) (lf 981891934036115520) (lf 13355901063) (lf 13355901063)) (node (lf 1974447) (lf 136347495596076) (lf 1974447) (lf 1974447)) (node (lf 123159866687688) (lf 1564708) (lf 123159866687688) (lf 123159866687688)) (node (lf 3162419) (lf 7305712387385840779306) (lf 3162419) (lf 3162419))) (node (node (lf 7600842263877932630150) (lf 864770297587662864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439015923739) (lf 8043645206227906461748) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 6567671468958578475016) (lf 7852597349) (lf 7852597349)) (node (lf 3195235) (lf 13556875338) (lf 3195235) (lf 3195235))) (node (node (lf 1269787) (lf 927827290380140572) (lf 1269787) (lf 1269787)) (node (lf 8486466157489772093634) (lf 9150485882748046737466) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657395039200723052) (lf 666609718449569804) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 1080971122617221136)) (node (node (lf 6509830161) (lf 9150548916650155622428) (lf 6509830161) (lf 6509830161)) (node (lf 47834460741651) (lf 1080976068271833164) (lf 47834460741651) (lf 47834460741651)) (node (lf 8657969217) (lf 891794097328144404) (lf 8657969217) (lf 8657969217)) (lf 878307492130979886)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918841538447507508) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109418018) (lf 98961684070444) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 64327403610133) (lf 9150666047623862812768) (lf 64327403610133) (lf 64327403610133)) (node (lf 3326221) (lf 11408850980) (lf 3326221) (lf 3326221))) (node (node (lf 11476770955) (lf 1080976071694614604) (lf 11476770955) (lf 11476770955)) (node (lf 133603213615283) (lf 7527109347266800336942) (lf 133603213615283) (lf 133603213615283)) (node (lf 1843357) (lf 909832140035276850) (lf 1843357) (lf 1843357)) (node (lf 3227973) (lf 7453376416366379712562) (lf 3227973) (lf 3227973))) (node (node (lf 10403094675) (lf 7896017190651223769104) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 8855419039062914973748) (lf 532543) (lf 532543)) (node (lf 62129454243913) (lf 74773770305544) (lf 62129454243913) (lf 62129454243913)) (lf 3195253)) (node (node (lf 1279038238836817932) (lf 810733700471226396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 119310502109321) (lf 7896125303430559924288) (lf 119310502109321) (lf 119310502109321)) (node (lf 13724918087123332661300) (lf 7748515293456293724172) (lf 13724918087123332661300) (lf 13724918087123332661300)) (lf 107212853379100))) (node (node (node (lf 1089541) (lf 107214598209590) (lf 1089541) (lf 1089541)) (node (lf 129204361715851) (lf 102260219002924) (lf 129204361715851) (lf 129204361715851)) (node (lf 8191327264458147414166) (lf 105012488110088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522845) (lf 852004) (lf 3522845) (lf 3522845))) (node (node (lf 81000833945388945089052676) (lf 981902379597906006) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7852171285) (lf 8043699246124900122670) (lf 7852171285) (lf 7852171285)) (node (lf 12987084341976450662432) (lf 972886383981690950) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3490127) (lf 111063828348996) (lf 3490127) (lf 3490127))) (node (node (lf 99516339626131) (lf 7896071233846752313360) (lf 99516339626131) (lf 99516339626131)) (node (lf 1614019) (lf 8855301946572114755638) (lf 1614019) (lf 1614019)) (node (lf 130857655943338) (lf 882780301003620360) (lf 130857655943338) (lf 130857655943338)) (lf 89619861889040)) (node (node (lf 1286293) (lf 8855274910680699322396) (lf 1286293) (lf 1286293)) (node (lf 8634058124478226456770) (lf 8265123235300205346880) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121032793) (lf 972854492574449676) (lf 8121032793) (lf 8121032793)) (lf 107214597963820))) (node (node (node (lf 13221666949) (lf 1080966176089964602) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 112155823800364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510288981) (lf 891817739512496148) (lf 6510288981) (lf 6510288981)) (node (lf 3162411) (lf 882796794214907942) (lf 3162411) (lf 3162411))) (node (node (lf 5301739535) (lf 6641530507245635469328) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 9150404814656219037748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 1564788) (lf 1925351) (lf 1925351)) (node (lf 3473755) (lf 115462009143366) (lf 3473755) (lf 3473755))) (node (node (lf 14429642899) (lf 8265105194513416765456) (lf 14429642899) (lf 14429642899)) (node (lf 8412634141899923931268) (lf 9150593966940080570422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175194319) (lf 972852293282758664) (lf 16175194319) (lf 16175194319)) (lf 918841536031588368)) (node (node (lf 1564823) (lf 7600977378459460927516) (lf 1564823) (lf 1564823)) (node (lf 12322920488879339945998) (lf 1008916274136907848) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 974959) (lf 7748398204264028389396) (lf 974959) (lf 974959)) (lf 123156241842220))) (node (node (node (lf 1140924421) (lf 1080971125838446656) (lf 1140924421) (lf 1140924421)) (node (lf 1974465) (lf 1117012562409111596) (lf 1974465) (lf 1974465)) (node (lf 136354476007624) (lf 12818645028) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277113) (lf 7305793452179133595690) (lf 3277113) (lf 3277113))) (node (node (lf 1224988445433233416) (lf 963849490866208784) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11585104751532957843482) (lf 7527172400960118521908) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693637) (lf 76974940848136) (lf 7315693637) (lf 7315693637)) (node (lf 3178857) (lf 14093713490) (lf 3178857) (lf 3178857))) (node (node (lf 6107144219) (lf 1008892084880769052) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 1008908577555513402) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679251) (lf 9395535884) (lf 7852679251) (lf 7852679251)) (lf 89620667007004)) (node (node (lf 15101075617) (lf 9150593952646429409308) (lf 15101075617) (lf 15101075617)) (node (lf 102158438002440724053245970) (lf 8855419052257054507084) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 3195139) (lf 115458653700116) (lf 3195139) (lf 3195139)) (lf 107214061338670)))) (node (node (node (node (lf 1335429) (lf 981883685752750132) (lf 1335429) (lf 1335429)) (node (lf 12282290311) (lf 1080962874132037676) (lf 12282290311) (lf 12282290311)) (node (lf 48934106587207) (lf 105012487553032) (lf 48934106587207) (lf 48934106587207)) (node (lf 3457297) (lf 93466273333284) (lf 3457297) (lf 3457297))) (node (node (lf 11476885643) (lf 963883583041880142) (lf 11476885643) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 8264979110216524578862) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778331) (lf 105015306682418) (lf 778331) (lf 778331)) (node (lf 3162439) (lf 7969903264829696196658) (lf 3162439) (lf 3162439))) (node (node (lf 14161207443) (lf 9150395787665754980368) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 9150666023434607001652) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 747672312182259720) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3252619)) (node (node (lf 10537361557) (lf 8855247889082935050268) (lf 10537361557) (lf 10537361557)) (node (lf 118760746303624) (lf 9150503900445091135552) (lf 118760746303624) (lf 118760746303624)) (node (lf 7986667575) (lf 891789699281633292) (lf 7986667575) (lf 7986667575)) (lf 1008895937198424092))) (node (node (node (lf 4630585349) (lf 1080971125167358006) (lf 4630585349) (lf 4630585349)) (node (lf 1053944578863022218) (lf 927847081589604396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1777753) (lf 105012755988492) (lf 1777753) (lf 1777753)) (node (lf 3490079) (lf 118754504278052) (lf 3490079) (lf 3490079))) (node (node (lf 112709673787531) (lf 1008926174237950042) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 8043708253324154880046) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 13556768842) (lf 876645) (lf 876645)) (node (lf 3277139) (lf 13154189380) (lf 3277139) (lf 3277139))) (node (node (lf 98966516703378) (lf 7527172381168909221904) (lf 98966516703378) (lf 98966516703378)) (node (lf 1613893) (lf 8855337975369133785142) (lf 1613893) (lf 1613893)) (node (lf 13429734148749317144652) (lf 891787499989942280) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 89619861700624)) (node (node (lf 270351) (lf 7600923335263932383260) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 9150593972437638709312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712122584) (lf 765693303332306964) (lf 16712122584) (lf 16712122584)) (lf 107215269134380))) (node (node (node (lf 4765048839) (lf 900827140743299136) (lf 4765048839) (lf 4765048839)) (node (lf 16040452267) (lf 1080976068271767596) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769417) (lf 972882532805312532) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391789) (lf 118758396592166) (lf 3391789) (lf 3391789))) (node (node (lf 9731956875) (lf 7526974222785304559632) (lf 9731956875) (lf 9731956875)) (node (lf 8120705079) (lf 8264979113515059462196) (lf 8120705079) (lf 8120705079)) (node (lf 1990891) (lf 118760074444888) (lf 1990891) (lf 1990891)) (node (lf 3375457) (lf 13288505414) (lf 3375457) (lf 3375457))) (node (node (lf 963870385950048390) (lf 9150666003643397701648) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 47834058006599) (lf 864793388674187322) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911055) (lf 74774576168968) (lf 16040911055) (lf 16040911055)) (lf 107212048072720)) (node (node (lf 270365) (lf 8265060165114212745244) (lf 270365) (lf 270365)) (node (lf 1071978770998051014) (lf 9150548940839411433544) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023615) (lf 107762072190996) (lf 2023615) (lf 2023615)) (lf 136352529055788))) (node (node (node (lf 13490004103) (lf 109956800512035) (lf 13490004103) (lf 13490004103)) (node (lf 1466419) (lf 7084360467899201519662) (lf 1466419) (lf 1466419)) (node (lf 14698569931) (lf 12819152934) (lf 14698569931) (lf 14698569931)) (node (lf 3473723) (lf 108863060230186) (lf 3473723) (lf 3473723))) (node (node (lf 9731956877) (lf 1116971880478507024) (lf 9731956877) (lf 9731956877)) (node (lf 855786745484361882) (lf 918833285667848244) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778560549) (lf 7231790284410349322248) (lf 6778560549) (lf 6778560549)) (node (lf 3342697) (lf 14496399448) (lf 3342697) (lf 3342697))) (node (node (lf 10537361547) (lf 6862972507520915324956) (lf 10537361547) (lf 10537361547)) (node (lf 40136939708425) (lf 9150593969139103825978) (lf 40136939708425) (lf 40136939708425)) (node (lf 7718199347) (lf 76973598867468) (lf 7718199347) (lf 7718199347)) (lf 878297595318222876)) (node (node (lf 319523) (lf 837765192095219756) (lf 319523) (lf 319523)) (node (lf 1089990970954113218) (lf 963883575726997582) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 3318163) (lf 9933062164) (lf 3318163) (lf 3318163)) (lf 1008901984982138926)))) (node (node (node (node (lf 1335431) (lf 1080971125033140276) (lf 1335431) (lf 1335431)) (node (lf 1368201) (lf 918834384642424876) (lf 1368201) (lf 1368201)) (node (lf 119311441748167) (lf 801715506838388744) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293461) (lf 97863783039012) (lf 3293461) (lf 3293461))) (node (node (lf 1155085) (lf 1080977171206242382) (lf 1155085) (lf 1155085)) (node (lf 3557187621) (lf 864786791604420654) (lf 3557187621) (lf 3557187621)) (node (lf 1827035) (lf 13154902084) (lf 1827035) (lf 1827035)) (node (lf 3342663) (lf 11946229810) (lf 3342663) (lf 3342663))) (node (node (lf 1220629) (lf 8264961079325340647440) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 8043618185729653817398) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860028488) (lf 7969759126551875895304) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3219847)) (node (node (lf 88521223348365) (lf 819740899725983772) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979639883) (lf 9150512907644345892928) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 118756651761676) (lf 16577781943) (lf 16577781943)) (lf 1116999920441557020))) (node (node (node (lf 2483200005) (lf 918841538850160698) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 1008911876090232876) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332287348809) (lf 891817738975625228) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227941) (lf 7785512996) (lf 3227941) (lf 3227941))) (node (node (lf 702640716170477700) (lf 1117012567442522202) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7986405415) (lf 9150593962542034059310) (lf 7986405415) (lf 7986405415)) (node (lf 942187) (lf 14093639762) (lf 942187) (lf 942187)) (node (lf 3424597) (lf 945863681672626244) (lf 3424597) (lf 3424597))) (node (node (lf 1237015) (lf 7896125277042280857616) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 8265060179407863906358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429720636300764741676) (lf 909801898499457032) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 878300893047848976)) (node (node (lf 86441664369572614215221262) (lf 8265006121918684200988) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551710733) (lf 7896125307828606435400) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255332411) (lf 81371645378580) (lf 8255332411) (lf 8255332411)) (lf 112163272884268))) (node (node (node (lf 13355786375) (lf 927848738507571264) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 1117005965339246636) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709622509769) (lf 105015306240036) (lf 123709622509769) (lf 123709622509769)) (node (lf 3440943) (lf 7969939287029645459494) (lf 3440943) (lf 3440943))) (node (node (lf 13892706443) (lf 8855139796094808195088) (lf 13892706443) (lf 13892706443)) (node (lf 991285) (lf 7527136372163099492404) (lf 991285) (lf 991285)) (node (lf 1990819) (lf 5460866824533992112136) (lf 1990819) (lf 1990819)) (node (lf 3490145) (lf 108858899759174) (lf 3490145) (lf 3490145))) (node (node (lf 729109) (lf 837755296490553372) (lf 729109) (lf 729109)) (node (lf 98531217821732469624815622) (lf 7527172404258653405242) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974385) (lf 81373255860236) (lf 1974385) (lf 1974385)) (lf 981891930814890000)) (node (node (lf 270353) (lf 1080949679992766492) (lf 270353) (lf 270353)) (node (lf 8781650092016033906830) (lf 8265069198701746569292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8658034801) (lf 882786898073387028) (lf 8658034801) (lf 8658034801)) (lf 878301994572759086))) (node (node (node (lf 900799099506311300) (lf 1008916280780783688) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92484965266054652776169490) (lf 8264952088618760306734) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15101288653) (lf 909832139498405930) (lf 15101288653) (lf 15101288653)) (node (lf 3408193) (lf 11409358890) (lf 3408193) (lf 3408193))) (node (node (lf 10805715085) (lf 783705505637187600) (lf 10805715085) (lf 10805715085)) (node (lf 1532085) (lf 8855355988668131672116) (lf 1532085) (lf 1532085)) (node (lf 7047274535) (lf 7969660047360073564168) (lf 7047274535) (lf 7047274535)) (node (lf 3342701) (lf 950380) (lf 3342701) (lf 3342701))) (node (node (lf 14698373275) (lf 783712102706954268) (lf 14698373275) (lf 14698373275)) (node (lf 57730333745221) (lf 900825484228100160) (lf 57730333745221) (lf 57730333745221)) (node (lf 135256239390898) (lf 93467883945996) (lf 135256239390898) (lf 135256239390898)) (lf 837759151358033948)) (node (node (lf 1400995) (lf 95663149137964) (lf 1400995) (lf 1400995)) (node (lf 48933972369477) (lf 1008923970718318676) (lf 48933972369477) (lf 48933972369477)) (node (lf 3178761) (lf 972858890352525332) (lf 3178761) (lf 3178761)) (lf 1116999921649516590))))) (node (node (node (node (node (lf 548869) (lf 864790095440904244) (lf 548869) (lf 548869)) (node (lf 10773348927598900822020) (lf 837768490630152236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 64327135158293) (lf 1117015860944044116) (lf 64327135158293) (lf 64327135158293)) (node (lf 3195149) (lf 11140382756) (lf 3195149) (lf 3195149))) (node (node (lf 5033517067) (lf 963882483530252364) (lf 5033517067) (lf 5033517067)) (node (lf 100617462112403) (lf 819750795330633774) (lf 100617462112403) (lf 100617462112403)) (node (lf 1794205) (lf 105014769909802) (lf 1794205) (lf 1794205)) (node (lf 3547567) (lf 107764085456946) (lf 3547567) (lf 3547567))) (node (node (lf 5570207763) (lf 7379508356586416799760) (lf 5570207763) (lf 5570207763)) (node (lf 1482909) (lf 1008905279020630068) (lf 1482909) (lf 1482909)) (node (lf 16577781927) (lf 882780298319003656) (lf 16577781927) (lf 16577781927)) (node (lf 3506545) (lf 7785513064) (lf 3506545) (lf 3506545))) (node (node (lf 10477894764999764770828) (lf 7084360458003596869660) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 119310502125765) (lf 9150485886046581620800) (lf 119310502125765) (lf 119310502125765)) (node (lf 13724918087124272185396) (lf 97865930522636) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 918841536836894748))) (node (node (node (lf 1335443) (lf 900827140072210486) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 1116992771199516716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 135804116164807) (lf 9127583752) (lf 135804116164807) (lf 135804116164807)) (node (lf 3440925) (lf 13556596772) (lf 3440925) (lf 3440925))) (node (node (lf 24740957888517) (lf 123158389325908) (lf 24740957888517) (lf 24740957888517)) (node (lf 64324987412501) (lf 900815588623450158) (lf 64324987412501) (lf 64324987412501)) (node (lf 1585320401457315872) (lf 13289119814) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408207) (lf 108864805060676) (lf 3408207) (lf 3408207))) (node (node (lf 5704687637) (lf 7379562399781945344016) (lf 5704687637) (lf 5704687637)) (node (lf 581699) (lf 7896071254737473241142) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 107761266884616) (lf 16040943819) (lf 16040943819)) (lf 3473791)) (node (node (lf 1319069) (lf 7527109337371195686940) (lf 1319069) (lf 1319069)) (node (lf 99740291233316286277107722) (lf 8265105220901695832128) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121131113) (lf 945832894810177548) (lf 8121131113) (lf 8121131113)) (lf 98960543219756))) (node (node (node (lf 13221568645) (lf 981891933633462330) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1008916274136809516) (lf 1433647) (lf 1433647)) (node (lf 8120901719) (lf 105012756578316) (lf 8120901719) (lf 8120901719)) (node (lf 3211559) (lf 97867675353126) (lf 3211559) (lf 3211559))) (node (node (lf 918820095555379332) (lf 1117024662070427760) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1107989974220161190) (lf 819754093865517108) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990885) (lf 852063) (lf 1990885) (lf 1990885)) (node (lf 3490135) (lf 107759925002308) (lf 3490135) (lf 3490135))) (node (node (lf 3691175955) (lf 1008885487811330064) (lf 3691175955) (lf 3691175955)) (node (lf 125907840311429) (lf 1080963973643927606) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449731119) (lf 9127690248) (lf 7449731119) (lf 7449731119)) (lf 864780748316999696)) (node (node (lf 1269911) (lf 8265042150715703230492) (lf 1269911) (lf 1269911)) (node (lf 13758931085) (lf 9150512912042392404040) (lf 13758931085) (lf 13758931085)) (node (lf 1056879) (lf 6567806583544469602324) (lf 1056879) (lf 1056879)) (lf 117660831105068))) (node (node (node (lf 13356032135) (lf 1008911880586788928) (lf 13356032135) (lf 13356032135)) (node (lf 16174817455) (lf 1008923970718318636) (lf 16174817455) (lf 16174817455)) (node (lf 136354476007638) (lf 778276) (lf 136354476007638) (lf 136354476007638)) (node (lf 3195187) (lf 97867943788586) (lf 3195187) (lf 3195187))) (node (node (lf 1187857) (lf 900799095143497744) (lf 1187857) (lf 1187857)) (node (lf 67623924949019) (lf 8265006135112823734324) (lf 67623924949019) (lf 67623924949019)) (node (lf 7047258181) (lf 7231754255613330292744) (lf 7047258181) (lf 7047258181)) (node (lf 3260771) (lf 13556940874) (lf 3260771) (lf 3260771))) (node (node (lf 1946378259) (lf 85767544471580) (lf 1946378259) (lf 1946378259)) (node (lf 7896134315035445444742) (lf 918836584202731578) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657395039200723048) (lf 765688905285795852) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 1116982327450206224)) (node (node (lf 6510092321) (lf 8265123215508996046876) (lf 6510092321) (lf 6510092321)) (node (lf 63227757748243) (lf 1117004865827668044) (lf 63227757748243) (lf 63227757748243)) (node (lf 8657838145) (lf 111060607123476) (lf 8657838145) (lf 8657838145)) (lf 900827139535339566)))) (node (node (node (node (lf 1106053) (lf 927848737702264884) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 963869282075574316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327135043605) (lf 1564767) (lf 64327135043605) (lf 64327135043605)) (node (lf 3375377) (lf 972870983906312228) (lf 3375377) (lf 3375377))) (node (node (lf 13624254603) (lf 1080976073842098252) (lf 13624254603) (lf 13624254603)) (node (lf 102816619585683) (lf 7600896323561772761134) (lf 102816619585683) (lf 102816619585683)) (node (lf 1679517) (lf 12819251250) (lf 1679517) (lf 1679517)) (node (lf 3260741) (lf 108863597101106) (lf 3260741) (lf 3260741))) (node (node (lf 12013707411) (lf 8043591143241168617488) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 9150566944242804670516) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 74774038741000) (lf 66528037642341) (lf 66528037642341)) (lf 3277173)) (node (node (lf 1279039888305586188) (lf 7896017197248293535772) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 118760746303684) (lf 8043699256020504772672) (lf 118760746303684) (lf 118760746303684)) (node (lf 2023543) (lf 882782499758440460) (lf 2023543) (lf 2023543)) (lf 963877533110681628))) (node (node (node (lf 872488965) (lf 963877534855512118) (lf 872488965) (lf 872488965)) (node (lf 837765199679471754) (lf 1080966172666970156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9076798002144061571222) (lf 105012488142856) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3359007) (lf 884772) (lf 3359007) (lf 3359007))) (node (node (lf 81000834017446539126980612) (lf 1008923977362178134) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 8265060175009817395246) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272225) (lf 108864469794886) (lf 15101272225) (lf 15101272225)) (node (lf 3539279) (lf 7748542345840383574084) (lf 3539279) (lf 3539279))) (node (node (lf 99516339626117) (lf 8043645186436697161744) (lf 99516339626117) (lf 99516339626117)) (node (lf 1630403) (lf 9150449851752004452406) (lf 1630403) (lf 1630403)) (node (lf 62129722712141) (lf 882780301540491272) (lf 62129722712141) (lf 62129722712141)) (lf 119859854393379)) (node (node (lf 1286285) (lf 9150422815860589019164) (lf 1286285) (lf 1286285)) (node (lf 8043708269824413548682) (lf 8855419045659984740416) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 113643749955258445950943320) (lf 972854493111320588) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 102265520603180))) (node (node (node (lf 1105927) (lf 1080971125435793466) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 963882476215304236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526426865737) (lf 909832138022010900) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 108862791794726) (lf 3195179) (lf 3195179))) (node (node (lf 3154239499) (lf 6715317483540607893520) (lf 3154239499) (lf 3154239499)) (node (lf 4362526773) (lf 7084387492795500675124) (lf 4362526773) (lf 4362526773)) (node (lf 1990887) (lf 950367) (lf 1990887) (lf 1990887)) (node (lf 3490139) (lf 118760544075846) (lf 3490139) (lf 3490139))) (node (node (lf 12282159239) (lf 9150548910053085855760) (lf 12282159239) (lf 12282159239)) (node (lf 1026930679425286276) (lf 9150666024534118629430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194287) (lf 972852293551194120) (lf 16175194287) (lf 16175194287)) (lf 927831143100301328)) (node (node (lf 1564815) (lf 918820091528314908) (lf 1564815) (lf 1564815)) (node (lf 12322920488879339913230) (lf 1080973869248577608) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 115457138689183988937637950) (lf 765693307761541140) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 123158389325868))) (node (node (node (lf 4899086345) (lf 1116998271643877440) (lf 4899086345) (lf 4899086345)) (node (lf 1974417) (lf 1080987063388209196) (lf 1974417) (lf 1974417)) (node (lf 1794139) (lf 12818677796) (lf 1794139) (lf 1794139)) (node (lf 3359035) (lf 107763548586026) (lf 3359035) (lf 3359035))) (node (node (lf 1224996691971784716) (lf 981863889644126224) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12550824107) (lf 900818887158333492) (lf 12550824107) (lf 12550824107)) (node (lf 7315693605) (lf 630578721601978376) (lf 7315693605) (lf 7315693605)) (node (lf 3211625) (lf 14093746258) (lf 3211625) (lf 3211625))) (node (node (lf 3959644179) (lf 1080949679992438812) (lf 3959644179) (lf 3959644179)) (node (lf 1646665) (lf 1080966172667183162) (lf 1646665) (lf 1646665)) (node (lf 7852679219) (lf 972854491231846412) (lf 7852679219) (lf 7852679219)) (lf 85766403620892)) (node (node (lf 1008911880453062800) (lf 9150666010240467468316) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 102158438020455122562727954) (lf 9150566957436944203852) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 3219847) (lf 118757188632596) (lf 3219847) (lf 3219847)) (lf 963877534318641198)))) (node (node (node (node (lf 1597573) (lf 981891933230809140) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 1116991671687872556) (lf 15503646887) (lf 15503646887)) (node (lf 103366625961301253300994070) (lf 747672311309844488) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3490065) (lf 909824986230177828) (lf 3490065) (lf 3490065))) (node (node (lf 13624369291) (lf 981897981551394894) (lf 13624369291) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 8855274920576303972398) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778327) (lf 105015306715186) (lf 778327) (lf 778327)) (node (lf 3211591) (lf 909824988243640370) (lf 3211591) (lf 3211591))) (node (node (lf 12013756563) (lf 7084369458605781860368) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 7084387493895012302902) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040712) (lf 6567806576947399835656) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3449251)) (node (node (lf 10537361549) (lf 9150395794262824747036) (lf 10537361549) (lf 10537361549)) (node (lf 118760746287240) (lf 927847081992372288) (lf 118760746287240) (lf 118760746287240)) (node (lf 16712130775) (lf 111060070252556) (lf 16712130775) (lf 16712130775)) (lf 1008913529384468508))) (node (node (node (lf 1409392645) (lf 864793393975787578) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 105558753935404) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332287348821) (lf 860280996711710732) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522847) (lf 118755041148964) (lf 3522847) (lf 3522847))) (node (node (lf 86321394720901) (lf 1008926176385433690) (lf 86321394720901) (lf 86321394720901)) (node (lf 3691405351) (lf 1008901980485746734) (lf 3691405351) (lf 3691405351)) (node (lf 942181) (lf 111063493050442) (lf 942181) (lf 942181)) (node (lf 3293523) (lf 13154222148) (lf 3293523) (lf 3293523))) (node (node (lf 98966046916740) (lf 8855337954478412857360) (lf 98966046916740) (lf 98966046916740)) (node (lf 46734412161093) (lf 9150485880549023481910) (lf 46734412161093) (lf 46734412161093)) (node (lf 13429734148749317144620) (lf 891787500258377736) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 107212047745040)) (node (node (lf 221207) (lf 864776895999770652) (lf 221207) (lf 221207)) (node (lf 1679437) (lf 9150666030031676768320) (lf 1679437) (lf 1679437)) (node (lf 16712122584) (lf 9932406804) (lf 16712122584) (lf 16712122584)) (lf 109962102112300))) (node (node (node (lf 9597689991) (lf 918839888039215168) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 1117004865827602476) (lf 11745419407) (lf 11745419407)) (node (lf 6510288969) (lf 105013293416468) (lf 6510288969) (lf 6510288969)) (node (lf 3457325) (lf 11140923430) (lf 3457325) (lf 3457325))) (node (node (lf 9731956871) (lf 7600761199080276983824) (lf 9731956871) (lf 9731956871)) (node (lf 991287) (lf 8855274923874838855732) (lf 991287) (lf 991287)) (node (lf 1925315) (lf 12818677864) (lf 1925315) (lf 1925315)) (node (lf 3408225) (lf 7969939304621831503942) (lf 3408225) (lf 3408225))) (node (node (lf 188425) (lf 783712100156801052) (lf 188425) (lf 188425)) (node (lf 98531217821735768226848834) (lf 8265006138411358617658) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911023) (lf 666609713080860684) (lf 16040911023) (lf 16040911023)) (lf 963859940119330832)) (node (node (lf 2214830097) (lf 8855355975473992138780) (lf 2214830097) (lf 2214830097)) (node (lf 999912930287337614) (lf 8855446071655795523656) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1958111) (lf 7748515297854340235284) (lf 1958111) (lf 1958111)) (lf 810743601377476654))) (node (node (node (lf 9731907717) (lf 109964249694280) (lf 9731907717) (lf 9731907717)) (node (lf 63225610018867) (lf 7379508373079091216430) (lf 63225610018867) (lf 63225610018867)) (node (lf 14698569883) (lf 860285396771553322) (lf 14698569883) (lf 14698569883)) (node (lf 3506491) (lf 891806191687614506) (lf 3506491) (lf 3506491))) (node (node (lf 9731956873) (lf 6641611572038928285712) (lf 9731956873) (lf 9731956873)) (node (lf 12953542837) (lf 7896125296833490157620) (lf 12953542837) (lf 12953542837)) (node (lf 1876164) (lf 7305577260705321746440) (lf 1876164) (lf 1876164)) (node (lf 3178861) (lf 14496464984) (lf 3178861) (lf 3178861))) (node (node (lf 12550627475) (lf 7084333436405832597532) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745223) (lf 9150666026733141884986) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577880275) (lf 6272640659568023879692) (lf 16577880275) (lf 16577880275)) (lf 810737553593761820)) (node (node (lf 352291) (lf 864786790262095916) (lf 352291) (lf 352291)) (node (lf 981902380672499858) (lf 1008919572671791182) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3326211) (lf 7969939277134040809492) (lf 3326211) (lf 3326211)) (lf 1008913530592428078)))) (node (node (node (node (lf 1597575) (lf 837769597188259894) (lf 1597575) (lf 1597575)) (node (lf 1360008) (lf 927841584031383596) (lf 1360008) (lf 1360008)) (node (lf 135804250415315) (lf 882810539452432392) (lf 135804250415315) (lf 135804250415315)) (node (lf 3424537) (lf 13153894436) (lf 3424537) (lf 3424537))) (node (node (lf 42332338626571) (lf 1080977173353726030) (lf 42332338626571) (lf 42332338626571)) (node (lf 3557187605) (lf 8265006131814288850990) (lf 3557187605) (lf 3557187605)) (node (lf 1827031) (lf 13154115652) (lf 1827031) (lf 1827031)) (node (lf 3424585) (lf 11946262578) (lf 3424585) (lf 3424585))) (node (node (lf 1946329107) (lf 9150404794865009737744) (lf 1946329107) (lf 1946329107)) (node (lf 1441222253865320480) (lf 8264979114614571089974) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925227) (lf 765686710423339016) (lf 1925227) (lf 1925227)) (lf 3416479)) (node (node (lf 10805813397) (lf 8264961085922410414108) (lf 10805813397) (lf 10805813397)) (node (lf 50033081278475) (lf 981890277923520576) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577650871) (lf 9396092940) (lf 16577650871) (lf 16577650871)) (lf 95668450738220))) (node (node (node (lf 4630683653) (lf 927843788759089210) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 1080969471201902636) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769431) (lf 909832137485139980) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260709) (lf 6567806593440074252326) (lf 3260709) (lf 3260709))) (node (node (lf 7526974222789667537028) (lf 1080987066810892384) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 100617327796375) (lf 9150666020136072118318) (lf 100617327796375) (lf 100617327796375)) (node (lf 942115) (lf 14497079384) (lf 942115) (lf 942115)) (node (lf 3359063) (lf 972885278631592004) (lf 3359063) (lf 3359063))) (node (node (lf 188435) (lf 8043699229632225706000) (lf 188435) (lf 188435)) (node (lf 97926681115943859833552900) (lf 9150503894947532996662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13429734148748914294828) (lf 909801898767892488) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 819744752043212816)) (node (node (lf 1319067) (lf 8855301932278463594524) (lf 1319067) (lf 1319067)) (node (lf 59928551661581) (lf 8043699260418551283784) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255266875) (lf 7231871355800711905300) (lf 8255266875) (lf 8255266875)) (lf 113260637044780))) (node (node (node (lf 11208351879) (lf 107215269298240) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 119852807913516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136904298930391) (lf 107764957872164) (lf 136904298930391) (lf 136904298930391)) (node (lf 3457327) (lf 972868785957175334) (lf 3457327) (lf 3457327))) (node (node (lf 11745222791) (lf 9150287701274697891856) (lf 11745222791) (lf 11745222791)) (node (lf 991297) (lf 7600923348458071916596) (lf 991297) (lf 991297)) (node (lf 8929278100447367282850) (lf 630578717038575624) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3514795) (lf 115462277578826) (lf 3514795) (lf 3514795))) (node (node (lf 270345) (lf 864776894657429532) (lf 270345) (lf 270345)) (node (lf 118211393167559) (lf 900822185693216826) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856946281) (lf 7748299120674179547148) (lf 62129856946281) (lf 62129856946281)) (lf 1008895936393117712)) (node (node (lf 532513) (lf 1116978477548601372) (lf 532513) (lf 532513)) (node (lf 1728595) (lf 963882476215369804) (lf 1728595) (lf 1728595)) (node (lf 8658034785) (lf 882786898610257940) (lf 8658034785) (lf 8658034785)) (lf 837765199141748782))) (node (node (node (lf 1138699) (lf 1080973874818842696) (lf 1138699) (lf 1138699)) (node (lf 92487031319406406334308386) (lf 8855247898978539700270) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1843419) (lf 12819185706) (lf 1843419) (lf 1843419)) (node (lf 3440961) (lf 11409391658) (lf 3440961) (lf 3440961))) (node (node (lf 10805715081) (lf 9150368766067990708240) (lf 10805715081) (lf 10805715081)) (node (lf 1532061) (lf 9150503893848021368884) (lf 1532061) (lf 1532061)) (node (lf 6912794663) (lf 666607518621007880) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 972892976018292818) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 8264925057125391384604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933166948361) (lf 7896107289032050409536) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528306159701) (lf 7969759128750899150860) (lf 66528306159701) (lf 66528306159701)) (lf 878304192388087836)) (node (node (lf 1466531) (lf 981880382318559276) (lf 1466531) (lf 1466531)) (node (lf 64327403610195) (lf 1080981565829988436) (lf 64327403610195) (lf 64327403610195)) (node (lf 3211529) (lf 972858890620960788) (lf 3211529) (lf 3211529)) (lf 819754099167117364))))))
set_option maxRecDepth 524288 in
private def p25525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x322f9c5f3001917b62f6800c8bd317a40064fdf809a1a52174c30f05d10bae18782ea85db0c3c1764471892a11c220cc4970831105e24b84168837125c20d43cf89320f3a1d1c32907450e9e19483a687430ca41d043ef86560fba252c4930949129e24984a69fbb079c254434f865a0d3a7a8c32d1ea13f061998fc09fb707947d14f9586623e527bec3311ef93d561928f549ecb13bc7b24f77861e3dda7c5c3311f153dc61938f709ea7012c7a9413b865a04ea12fc31b04bd0f7625083dc845f07f4117423383fa08ca118c1fd04610d261968348876b0cc41da43af86620eba1d6c33107590f5e25083d687ab12841ea43db89420f6a163c319058d0b2e18c82ca859b0c6416643f586660fd217ac31705e9086e0fd821a846b07f411a4f1181223c42148c1ff05210a560ff829487ef0ccc1fb436b865e0daa219c49f086510c624f8430885f127c21742c586320b12164c31905910a660ff8298852707fc149429783fe0a5a11bc1fd046d0db6197836c86d30cbc1b44365865e0d921b3c32f06cd0ec619883b087670cc41d943fb86660fea215c49f085510b624f842c88f7127423d4fd7865e3f5a7dbc1fd1f6d3d3624f8f4c9eaf0c647ab4e4d82462c2a6e2c1ad0269187e38b861e961f05b458746318c6206f26e1cdc31b8a39842058e4c8d8f1b7c3634fd980be0742283c5070b653f5e033850906d9037e06f80db00553f567c68fc4867b0c9419e44a98926179c2544df78bce11340918fc51f1a3f4a6ebcdf707fe10342048dd69bef37dc20384031bb137de6fb840f1d750fe619983f89b873f54725840f1b853f5620684091b7d3f4e0ec8fd182d606220d9c5df092e3f241f086c90d961c8c38f86d50d8206cc7d34fcf82d6125c7e483e10d921b2c391871f0c461b040c481b3836610627e6c5df08963f14316c1db0dc20624343862c9f97079c7e14fc982e217041f084709f8f02847c18186895b124c256434f808e0d3a2a5c54b0a92137a7e2c49303b612a25d4cba317520f845d74ebd84a208c26efcddf1d86100475e43f98af6046c1fc4fc38926179c2548f79063d3d460258f5086a30f041a84fc182220fea7dfc5070a06176a140c1f905013ef6199811107f13eee19983f88de71bcc300c6d30c013ee6065824e9f6f14ac04c82348aaf139c28c422783ee020411345538aae154c26f4fb583ee02041154935926a270c0508a429db33b6475f837b1d513b661c083751db13ece4a980a113d93ec622d8bd29f5f111c220844517b12cbe1c084e706792b365978faf15820b7c5664faf85a60b5c5754fad80763eae276833e8d231b4c348461d8da618727d4c12903113e9e22584a887b3126c06c83d89f4b151418980cb04993e8e24985e309553e86277852303ee02047b282290ccb193431c44b18e3619920f6c49b03da12c27cfc0d902013e767ce8eb709e23bf27cec4eb09da3ae22ffc5ff0d153e6e01a833a9f3307dc0fc8e669f2f3acc1df8d9c9f2b023c1d74f938cf6196639186589f2307140e781009f1f124c25581871f1b1b5c312c71f0c49031e293855a8187030c00880c69f17023c1d84f899f0e3adc7bf8eac9f0f3e1c1dd83b91b413e1e77283bf1b2d3e166938d47077234e27c1c1b901dd3e060b684729eff0ef41dc8d8a9e8f12840718f469efb023c1d94f7b9a4e351c1df8cec9ef31a0c36ec6df0db93dde2e0817105d53dd62a485da9ecf13047b3853c82570a9c207810502553dce27482069ee313fc02a835c9edf3c3c38ec0710c7617fe38e85fe9edb043c02481a902613dae0f986390d121bb4103833d0b0214627b4c6fb0c793d9e37b871b0dc53d960f98039047e08227b1c5210a713d8602180fb01813d7e291823d0a713d7634686fb8e2a1bea07cc1a301f202f27adc52f0a2d17d634885f51eb3190478745f18be21c3c2c54f578b3e054c16446a18d421c6c3444205807607dc11c84f504093d56278803f081e0cfa7a9c4db098e3d461e383509e9f13cc15782089e9b167c0a9842e9e97076c30dc1bd095218bc39186d4869b04ac31f86ff0c3504ee025834c826b04ec00981349e87023405e453f893612c229dc3311e8512d629f84b50a753d0e29580990761001625c8516800700140018f429e93023412882329e6b043408581d08c8b13f479c85191e6a19127a3c55907b13d16250855907b90d2e196834a9e8715bc1404f4189420f6279fc64b0d371b4c34d4f3d8e361a8279dc5a70a311a5619683508bd717ac34a4f39800a000427e820e9e6f00bc0188d5c9e6b1c6c376464d8e361932799c02102711ad62f886b49e6313ec1ad46ef8a3217be2f786ee9e5f146425d85828d2f17bc34b4f2d865a0d3a323c6470e3a199a795c53d1e531a8438d86f69e4f1c743234f25806600bc6b64f23821e04e2790c6570e0a18a278fc71b0c893c7627e85189e37044409c4f1981e6185636d81518e0a18520a6c14d02a200aa78bc14f029600aa2fdc0cb01e10c7e186831e8bf315142f184950196079425586d50db617ec2fc86c90c2a1c0c23980ef077a159278ac07300ee00aa789c0a101d12cbe16e82d905a22cba788c1fb04b608ba699c37307020df46994f0f83e60812786c3e1110d3c2e02f806303a13c267848f0b005e00cc6ab4f0b9e1233cc01c8cdc9e1300c401b803d19bd) (q (ReplayFast.packedGroup 6 0x29c422d8a46a157115c85550ad82a610ca855c44108b22f52854c119022a0742853c457089a2f42852c21304bd41a6119855120d140060f3867b2001428e2ac80e307b540861119020a143067c79a509f809a04da84ec2ed20e30c7c338867c8caf41c419d46538a8a088c12186530cae1964340824d036a401a84dcf93049942660f39000a12f05b47d4507b8b8241ea84ac61501dd424e82b80eea123010c05e4fc99f92061230dc4930882051430d508f80a20842846c12103aa0622845c04500f942261e690878d561b6a842c10f0521420e0a98430a0f7088c7d2907b05d942060bc81d0a0ff3f8c078507d8c5619da83dc6710cb541e602480bca0ef05b423850758bde1b92839c0af0c1a1a4a328c22b00a217cc32850718a3241be2f7868aa0db0264119506b808e0d2a834c52b1e812c4e58983cca0cf37cc77e840f080e3adc777804b1ea60d2c22e83f4a0cb048c0c350638c2a2b62830c6cb0dad417e18f818b20bb18ac341505b819a03ba0bad03f067905ce0b98175005541662998564a0af0544319505584160b2a829c6cb0d4d40ae2a280cb0daa1b6c32c81510e063e9481580ee8bf305c42e085f8a0a314f430686fca09f183c2a1839b0d4a0f32826c39b2097151c1e645798af2176a817c547049940ae11e8564a04f14647f5c5ef0c753de62b786e2962b1a0c36e84ac96273f8c0774ad9819603ba4cbc3371d59245656c826f132e123448a4b0b83c602948014915922a2c4c0f28b0b20952c3e11182ec961709b456cc997091a2b62575c06f01e1181e2f7860695b3265c58a8b13060a178c57581e7200e1a0c36e8b0b09592a060f38f78942f3fac2b2499795b22c54137891504ca2a04065899704da2bac0ec8a17014240ac58980ef0c22189423f8b0f205d2bfe2e8856895b340ac589899715b22454131826b0912285c5408aeb15fe14cc726c545204d2b664cb81d715b22bac80486830c56179450b80a1200606e47268184a08f17bc37c502b932e076c8238b1504da09bc1328a1715d6245454080a10bce40aa823c99703b6411c48a826b20973de45754ad9932e098417c8a1715022b64824c0a12071411e4cb8fff142d4116025834aa04f179481350438c3e184a820c207207f190c349503d80de115c079903b8c2a12b281cc0cb044603bc7d290378cb2183a81ac5c1073611ca819cf17059540c606983cea05f12240c580a315fd3ffe0ed80a11fb63ffc36d81b902a203ba7fcc5431ff140b606683cf06f6159a815c0cb200540a602480bea0070c7c80180eea04f40243848564a04b1b2431150238c4a18c26bec23f1af940860b885c105d935fe6bf823f1d05407e0b88472851f0a3c162501d84660bd280dd003063d40662a183cca02f14241b5501583920402809c4ef202308fc7b2900f9ed214f27ffc1db1ffd40360f280cd0a86159438386dd0c2e1ab425680f1079e10d403483530721402e1af83d6a0130764803c5e5063d4016111824ca007185c34150018bce0c7a7ffcfdb1ffb3e340c54ffb8dba19827bcc5e7063e3de42554ff9819a0f327fbc7030acd3fd60b5818a9fe7023c0624ff183163e342554fef8a860d541e74fed8b860c7a384c6850e113fae7f284ac9fd30f842384fe789563f9636e87069f1f3e3c0784fe38d4a183a7f0c547049d3f260798fc782a218a235ac6b50d1d3ee67ed8fad8c2a03c27d5c6910c692c2e2268b0a9f4f1b9c36a4fa180ae01640e84f199e323f6a7cdc1bd0dd13e3e30c87089f0315341ed4f738a9a15a27b7c0cd01e13dae08d857b052d3d3e007801b02713d2e2788f6a9e93075c7e34f3189263d2a797c4e51e5d06ce2c881b29e27076c7c74ebd80663dba6efcdd71bbd2cbe2ef8fa68e57075c7894729892a3f22393c3bf1f591c9601a8b2e8e4707ec75e435186620d4238fc3131f711c6e1928faa8e2f08fc7d04715864a3e6a387c4951f011c161938f308dbf00f47a746d383e63dca07cc04301f104ae01f812a8d9f07f47a4427d83f209f2100c1f304010936189824c845707dc115422983ee08a2343c1e30bf512ae24984aa86af0c9c1ab435d864e0d72108c1f5042108360fa820c841f07d4107424f8626093a124c31304910e9619483a484970c4c125420783e6081a101c1f3040508260f98208850707e4141427f83f209fa19dc32506750ce61928338867f0c9419f43ed86560fb21acc32706b10d6e193835a87d70cac1f543f186560fc2239c49508e50f3624c83cc8c5f1a1c31746858d0e1a12331c6870cc518663438618837b1b7c0de462b8dbe18aa356c6df0d5919e636f86ce8c2f1b7c30b400d8cf20032321c6790c85183633c860c8c0719e430145f38da617ca305c6d30c151ade36986b68e071c1438146ab8e0a1aaa32fc7050cbd195e38286568d7b1c5c35e46c38e2e1b0a34fc7170d3d1b2e38f86ca8d771c7c35d46718e3e19c232ac71f0ca91b9e39186e68bef1c8c2fb46c98e461b2235fc7230d7d1a9639186a48cdf1c8c33746ff8dfe1c3a336c6ff0cd9182638a86088dc71c6c37145e98e3617a2358c71b0d61173e39385ce8e431cac2e746eb8e4a173a374c7290b9d1b9e39085ce89831b9c26046e58dca1302371c6e3098118de37584c08c6b1ba426041bd8c6a06f2319c633037918be31b81bc8bef18bc0de400d8bee) (ReplayFast.packedGroup 6 0x32846578c6d19ae010410e8c2d06ea180462283bf047e17d438a4601a22e32bc1ba80410c0232dc1dc87150d26190c14e82068c03445c657837500a6010418c831b187a320c11d86011e1e003c31c821b0bd630ba300cc3d190608ec0479117195e0dd402980411e1e1904300807101ce056405f81ab18ad30be26684f91f160f2c1ad4573810202ba13bc573190a09dc296c21d183d09de13b821d185d09de13b8c23187a14b42918c868a5b09dc611852d0ad615d46084c23843a308a614c5ef0a2d304661e8041222e0c6418d821d18423064614837304763c3c320869106760efc6258c108a5b01041928c9903f218dc321829d0da509de0208325193207e41cc83b90a4214b458c82770c6e32b63218f0e9933445c18c831b09f213ec10d805b184114b618b85d906320c6c64a84cd0a5a086c00c822e96330ee4020911704121904348833b06e609e610e8c2084ef0c5c18c827904ee2c6264ac317063608ec1188c87843a3062642c57318fb087460a45738ae6315688b8ca68ae715cc6324c4b88ea023c1fd83b30036133410d4b13806a0dec32086910e2a0efc1dc8b128ae73274623837b0ae61c52623c03309f60dec029831b062a1a4c34586030bde01c428b80e70aba09ca2b9c033062e0c542b98cc9077e0ee458986d31e1e0a6c151823b1896438461b4b1389f60dec02986390c8218ec2f586010bde1c14038851703ba03342af8b12840b0c5c18a86d3040a0a6c1518c4721c231622b9c573187a32e41dd90e3188d30f618b831b187714ac04c82368ae70efc1dc8573011a026461f4573862e0c6c117457189f6014c0fc852304763c3c31c863b0bd61b8c2f7870506ba15d42b985710a2e14642a190bb0bba1b1c37441cf98ea445c18b83190636073c26184e1098a131c10d804f0032006c02d8237053230ec62a836f187a32c466c8c9918e2336c643832709f607e4019852304763c3c31c85eb0dc60d742ba84131f76334a61ec36f062e0c6414c831b046e31f46458c5d192a31dc64b832709f607cc019852304763c3c31c85eb0dc60d742b68c3c98fb329c66283270ade07e41b78317063608dc27d8cad0bd61b8c2928705190a0f2c29083b118f932b631c8c6518d700cc15286d28a4b13ec193852498ab31d40e7831b0632130c10d800f069514962f586e30e0a149429183cb076232e261dcc31185e30846168c151832306c291832709f607cc11d856f054a1b8c31c8202986b41d428c4c2b9fd6145a609c5230dc5073e63a8c3b039e30ac2ea9117039a10d4218831906361a540078013009a011c10d8c131842133c7dd8c29082a10045ef4c2b839e31d46158349071a3092615c21d185530ce6358b3e9677004c34a41cf98ea445c2ec81cf06320c6c1ed8b3b0d2a003c008821b099a0ec259dcc75222e2cec2098069062e0c6418d8695001e0044009802d009a012c10d84cd099e13e411b82991f7630cc61a80830652329c0298c511f32331465d8c6518fe323c083800d09d214942ba86369677315461d8c75062e0c6418d83150d2a0d240078013009a086c2678299167611841598acc98d70b4c16b8b9496770c6418a8b8d05a62cea62acc3b0baa31d488b81cd0862058466a8cad06f613ec029835d0d3a190c34a8bdf18d600b402686d3024e315261dcc3b18e9409e27490270da5446e2f8863ea193111c22c894c929f253c2208952994b126406981bc8bdb1a5c2f64c8d845e31da631c23118ed30ee88b83170bb2073c18c831b0d2a0d240078011002600b402680470096086c26684cf09f208dc61d83db0761313e35b864098770c5c18c8299186630d4194808318a23094653836f18ca014c18b8319053207cc61d85eb0bd20d740838105187b104c7dd8c92987717f431c8071014a432478782a309d2325261acc4f194a31f46118c63191a0c9c0fb82390102014c151810522324322619cc45186630f461d8c3f182230d461b832703f20a8c0828053010e1b4c88cc5f30c81445e18c831b222b1424033821aa227133400c821aa22301f4887c019017d44363218206a217190c101505da0ba0622884c5a108d9441e04186410c1602c2882c4fb06ad440e23a8f7ca203107487fc05d06d543f60438525074d43ee04180b0a1f316942068588a1ef18fc37f8584a1eb0c6418d831515070b5c54150f3860e257a878c317063243be08d857b053143b637d853ca1d71bec29b50e98402439e30480ae8e432edc16b8b2c8cc7151412586630e414396185831b062a055c0af90e705ae2a8c8728932a1cf0c2c18c831b062a2a0c48b90e581963e9432f8632a1c70c5c18d90dc944f29041698a26a1c306a418450df810202c2304c6090c794376046822ea1b70dec27d805306b943661b984fb0aad3ef620e8fbca1af044409b50d5871a0d3a561cac305a62b6a869c2090b12434637f863ea19f15bc2c450cd8a8a159285dc4472175432e2f2900383c6400a6e4c041007a3722864c03d040116be05181d70315110e2c884430b5d412e069904aa113079406690890959431e1be8556a18b035406b802aa18707ac29f50c18bce42f285fc1e520b542f60f284aca17705142c88418a17319c437550b78c8618da85ac4f5067942ce78b802b050e0b22858c1db02da3ff67fe84ac9f63111c2298bfc9f5f3ebc7d88c0aa15f))) (q (ReplayFast.packedGroup 6 0xd5c13c84c10cca357243ac4fd00a2083a332cdf3098a13842618db71bea08fc787863d0df618e40f9832b0ada19946f38521077a1b8c29c850d177519962b6823f1e1e18e435885eb07660ec423783cb07de0fac005841306d619946f04705854a37422f8c0830a421c12260c4e11a0233cc6818cdd0ada0aac7b2863f0dfe2c4a13cc4c509c2130c0168011001e21d40ac8d090ada041c19581f3055e326c678827907da0fbc209846f06d60ecc6748ceb09f614842f884c084f30abc13c86b89937351c157856d22363d9264cc4fb06f6014c1ad4c978a4608f47da4c9589fa423a627c4fb06f6146243ac1591a911c161de83a48ccb0dec3824357898a130c008800f1be20d5c77d84e10ada19947808e331b5607cc11f82af22361b7a332c4c509c2130c01686651c72354c6d882af189e15b4083802d0022003c1f683ef082611bc1b583b31dba3ba4029808310e9199627086651b3d313e88686b890eb0abc0f9856d020e0cac2f4800d0e161ae41f846659c5a15b408381f3047e0abc36f86390c7e1ac437f83f187da162420985a108d10d662918f0f0cca3ed21abc35706d6104c1f8835902b6354a1f8c15b19dd0d66083815b1aaa0d64686435786ae056c69a4357820e10541ab83791aa635546868cef06b315b40f9823f07da313c36f4357882a10d41ef887517762f240ad8d531aaa343467783bd047e0d5c32086de86af1054215842d0ba2072c1ab83b11bd6056c69e43578d6e1a6c1e583dd06b20d5c1d9800b097611bc1f84c8f8b3e42b2646c0410411322e0418521077a3cac1d24c89807200cc6734c8788ea3f02642c45b13d9320e2f384aa98ff13d463ec041040d31ee279856f040e0a0463bc4b10c7131d60ec85e120bd31c60ec905e98df07642f2905e98db15bc2c54c6989ea01048204c6389ea01047874c618bea0cfa62fcca50dd131761e2910298b711d461e83fa98b3012462bc1110265315625d8280989b1c2c2c24c4b808601f4623c019018130fe0219110987b004c01080be986f101c1854c1b862e0c641589084983344343894c0f839e082c10f4b19a1e232ec2018ccc9627169c2c44663839e16ae1058069043d0c2e2b6858a85cf0c6c18a80fb04e509e632186d2840b08fc78741cf9992319463a83190636073c034805b0436133464a8204839f0c2c1cc8c65039e081411f823b186d08161858c3d18ea445c6538c7f0a460b9a0e7cc3f187a08146328cc509d2073c63a9117078609e411d8c9d18f6306463b8b1318960a6c3694279987e319466284e91e1e09e464e430b98ea445c1858ca68ae33da429c430b98ca31d4659852105ce08ec60d8c7e85cf31d41028c8f18960a6c66284fb064e319427481f3040618e4371856b1632314410e8159184908160e78205078e33246238c4d18ca33142748c75062e0c2c18c8315043a3e4478786390c7617ac2f78c55064e13ec6078c2506f6014c2b885190a2e0d7416f82d70b4216442d590f521ca2c5c173866298ab315463a4c4798ca31d460d8cc9047631fa60fc5ad0a31081664e8205189a319466284e91e1e09e66328cc509d2073c1db8c75222e190434882790675081663a821d189a327463a8c65198a13a40e783b7222e307c19d8c250d26190c63a8c1b189a319466284e9222e311c63d823b0409313663a821d187f31940198c24986f30dc61e8c3e989313ec28b4c45840e40fc19d4c3183520312616cb2105ae2e1a611c2ab040d308616b82df1431307e1b983811841306e18b8319063609de1189113045d073e0e78277183613a42738c5e9837328427a8c6c84ef31d40e78276982b1aac3624c11821217a258cc3170632043c14c47258baa16ca300c0410e4a081a292c00f003604da13bc2770a4a0aac632452584ee445c2928c9b1942317c27d821d183e0dec01982070c7617bc79d452d9fd61452292c2770a4a3154300852d18de010410385a70e4b18ec2f790d88a5b18042968c648c03445c6578c6d19ae087461683750c0231141df8f65207e1c52292c277198a445c2928c61191601048788cab0ada100c88d82068a4b0dcc60d90f10a4a31bc6688041080614be0ba82068a4b43c41b984fb064a0c5c18c831b0a5a31a42b684030a4a086c26684cf0532008408782371892316c01f81f70a463eac19e452586e60c9418b83190636013c00c801b00b60a6460a84d50e4a08dc3448c5b03ee1492296c04103e60dcc27d8325040e3d2c320863b0d2217bc19e833b21b2145c2bf83e38a5e1b8a13bd11704ee33142968c5705360f8c02d8ca3196230c46388cdb006a2c4c10343e398ae0a6c60d8ca3062e0c6418d821b099e0a6408790f10536445c60883e318c232ac58c8c4c982331bc6688c5916330104369840502e90f8e18b83190636086c2678299021e008427c84cd05360f8c624815918f90f8e19281f300821b4c31c86410c762c4c2f586910bde325458c833d0676145c611852f0762304437183cb07c60d5a60dd1171912322c62e8c970082306c3694c57a22e0c5c18d8cb11946312c62e8c970082315c2668c1b1e1e08ec6314c1b9626087460d4c5780820c5c18c831b0436006402d8c1b16263c3c11d8c8c98970c5c18c831b185f0a4c14884cf0036086a296d117185e326c1bd852c985f445c13cc373070209e213bd11704ee) (q (ReplayFast.packedGroup 6 0xccc197842a944f308451347d583fe0ccc2bd84de8fa71f4c3ea84de8f9f1f343e784dea3930a2416451c7829a10c2871d0e3094d47160488232a3873eec23d51c19de63acc1b98ecea37f2f0422d8bf0a0a740d4829904ca37b11ec0e38432a377049c0918972a3731b5c05486251fe946de3388630a36b0b7c16e8a08a3670bbc11851b18bbe12b28d7c0a312c146b67c684a6a3570a147ab51a99cfa0e0473742cd82a60b320a4c1490831469e8d491a7132946a609081231611469e09389dca283469c8a08958a34f04840918a0c8c5b18b425549df93da11344ef47058e0a38c46db82a71c31438e7c690e28c07014c86d860300e146966cf85a71b45468e2e885b2a3430be41818296a33f0f8420c4b4f85be0b4c5a7519da23e38b28cdce7506e639ba88ed11d1d71447e88f8e1ea32f116c0a29196a33302a47fac1db1fe9465e1aa841b8b22106a8cac5e30959464e2f184a49db33f5c1c94d339db234ca8c8cd091c3e0e04716518f89f6409a8c6c041067d462e02986f31891462679a8154a30f115c22c8b86a30b113422c8a64a3070d7c2ad5181822e07428bfc0d90116023c250915707ad27de16f89f6a2fb00cc89a837b00a61c728bdc153059545e600d807c9cef0dd473b4edd88ae42f26a9cd531d8a0dd476e517785a628922fac0410be943ae875863c996713fc6595175838210c28b9c1c10a7d0de61bc8ed085e3045c17851718d9619f22fac5f5226132ae01c8cab0ae5063e17782b2831b06340d8818ea2df05ac0948fcca2db05ac7e6516b855e103c69a516996f2459e16f8bc4966b2e141698b349203459c16b82dd1201459e48f82d11229459616e8bb6a2c70f1c1a55151811645428b0c04700f9457e5da915d889a2e928adc17d05e9456602885fe9a9b11642298c049a6735346998d2aa2af0194212836a85e30bc414b4f9b8b26050c7cd51558bbe078422c84aca2a738c41508e18a2a3065c05e4131809204c28a7c64b0d363dc289ec0112279453652582df1461452e53282df146d45261aa841aa28f06bc0614eab86f60e0475546f38de601c27d3c5c11f4d04c60d48131228b008405e514384260b2a8a0c12712cd31463058c508bff00d403885ff0e2944fe70f83bf1ad944f600c807ca27701741b442838ade04141414cb999720cea896c10521913ed62738fb4869b00e41a6461b83c2186a81ec1dd20792c4e2728b128a5f139c2974c7b854a31ea300c4e70c0106ce21f81b2a22f10248965113a22e444a605c4531815440e0f291029a6b13d469a509181f64242102c0390409431e01e90c69aab00ec6aa5139862e176a658c1f3196143ce18190f2994b0c4c65250a788b2429a826c0d3209940d60b89034a26f078c56c4b2f89262cba898c4f5226144860a79120a26b00cc6514c8980823222393c3250e4d1b7e0f986dea26703647c0513180820cea897c4fb09fa393a7f9c04b07863fca896c4f106fe0cf2895c475076544a62738c7ca107167c841512780ca0d9a1dac527076944962808368a24701840e85121842a0b2a692cd252242445c1bd8eb4a243444c6934d25a242444c6925121a22e3a9a88fc3731c45447676a83731df5446e68d8ced1a8e1c5c684420f89fa083a382c70505460abc75047058e0a37d288bc38106ea3b42889cd4506e634c2250c4a101b20742888d111024604845705111930e049c4db4c0b889a10ec605502d8a86033434186810c2e1ab4381902d01e144362a884dea207032c84a8fdaa1f303342a183ce9a6b010469a5081811a08d224ec49d210143d62a18cd8a1e305b487150e5886e1ca483084a6a1c7076c0c550e183b23fd259dc3f7098e2cea864c56f050142c62ef90b0a18f0aa410350ad9932426e34d8640a10b06a483c4cd1807a334283ac4070b111a3634686fb0a6914be020837d0a5d417e24d849f0ba616cc2335057808214ba820c08d046540be14d8ff7835204d2301c6030d390ce67fb83389e33079478c4c1383ee138c6095017856e083280ac021002204ca7fbd06f0aad3f9637f85829f6b0df4863906f06753ec62b685889f570aac48a4f998b261b9a7c8c9df0142252a7c5c4fd0a2d32b62748cac9ed3415c07843e98bd20fa43714f59819a079481d80f08ddf1bbc3864f4b9fca159279dc0391e1d323627a8c8c9dd33ba46004f2b80aa13fc1ad4ee98882301a6f5c4591f6135561dd833e9a7b004c1fb4d35867e40fc6464d0d813214ac1da4c6180823182679c10f026d33ae16482cb0512085c26f4ce981a640ba66dc0d30a8e426a66cc5e31fb6335e7f2856699ab3fdc3404cd1855e081a666c05d06cd32ee0339016997341bc28b41bf837e40524a7d0c9129d32de27290f88d6f1adc22383ec996701541074cb1847e1b7a657c2391a4132ae3058f58994f0bbc7db434d869a3d92388caff0b61187630e87110b15328e2748f0e994311645f144c18a560eca1a3cfeb1e1d0d160258047009a00b4008800f068e0d1413c84c1080e35240078011005a05642604c5181060ef405744c19be233e42708d5d098237cc6fa84c509c2130c6db8de707660ec411f8f0f0c7217ac1e58c9907fe31446f04c9b88da165c2324c51893a0dac1e88c511bde108c2ed44c19be613046db466584a208ca260c3bd0a4208fc1abd00f1e1d09e60168011001e) (ReplayFast.packedGroup 6 0x2a48704d4d9a9a46e45d7424184c609bc1b782df048146e62a0853324b9461e33a865f19d1457e8fb915ea17307849084fcf9766488491991b8975f114c5f14ba98d0a401a5c7c44d139d27a66ce8ef51cf638ac2778caa84830a6c2a092650cf619f43408fcb0cb219543818a7117e230342998240935b194c137826303d6430c22e8307020247f423f869f135a27a25c6cb8b16a62e3c5c681231f9d2e6e5c98b9b175e2ea490f839b1bd12eae2a089b512ee26944dd89b3244626e258acba5176248645d583e11ddd27a64f4920d24763d441c949e98aa23df41eb838709ee443493d828913c747fc10f49ad8bb2175c85483f69303178418689e9130225bc4f189ad092a1704810859121711a7e00a80230189194e329922b180e1a7a2b1c563230d1a7e329922b04de09ac2a0869f24f2077c7728b1524294a0e054927f8a66368293cd18717062de45188b850bbe078450bc533142d49b61118ce88d3f194c915826f04d6150493f926d230e4a0c17e9279137a2e4451e869f1765419e17e906d20cd4a0e915846ca4f307842ef9279250346542898cd6a4ff07a408052778a26159a936c653245609bc0ef85411f963b94641c2df190629c45f88533181948ae0f58100a44f489c5e8843b17a92cfe1698b3e8ca7194c183846d23f6301c8555067a30e49b493b81e124f2419c5bc85331461461e8c39219972a2edc2998a40a0cf49dc93c85131de53b960ef92650bc20c7a52cc2df1699194e13180fd04de09ac24691fd08fe430c17e9219241a04ec8928d2523f6194c5bc8b7d14622e1429990668ca747ec3299169229a14cc91546539f2a02747728eb71a8e3be48338381154e29645af8653179d48662ec85510aaa3df48bf83d7018a455c0099218a43f487c4df520f80a6483a93ec4e9195549ee2e8857c8beb13d42fa51bda37a119a58ec16d02d62c728ded1bd092149ce0878132a2db07ec10f4b59937e2d648b68ba293330b5c4cc526fa4e62ed28c3cbb7176a07848c39274a3732e4c51f89bf23722d62936d26f24f629044e08b95176a2d6c0f0926ca4f749dc0f085df142e49e65c98a3f137e49b45ac5277947a2ecc54f8b8316ae144c1118e7ca4df158c93752758bc6285a939c2d7165549c660591f7174926d63c0910d136949be8c38bb4a4db02a48d6456388b2116c5c14241957a29c460689ed16ea17942b182230ca6092c12080a724d713f48134a4b88ae292a58ac5e7162949a63849006a3070e4c1cb918308cd25fe4d589e712da40844bf4ceba3ba33aa655c2391955499e0e081cb020149960ef9099200e3032641c6830d021b743818c8324ba3032931c2c9058e070410e81009527093c549526188b2271a92fc459215d49762f28564a3030cbc196839082ef05dc8c082f4a4b70b4c4d1525996e6062a5a6c2d31699493e21a924ea1c327b48708b74a30714048c1507d9eee41f484b4ff183ca028c7f85257980234ca92ac39b1b2d494e7b58c8ea4a30154108524fa38e3eba926c1df03aa2342925cef70b4e3bca924c1e709593f662ec85d724623f6410d52479f8e03aa922c11b07f5490e92182d905ba24ca921c91505be24128baceb91daa0dd46a450a7a2ea14fa48fc04300f9245e48f82df05ae245a48fc93305a6247a603d0a7180e116c2298bcca21f003c887524185ba2b6a8dec5d1237948fe7f58202a30317642eb8113230148f6020803d1bb1156e26984d90ab548de1979236a47714041b6523995c62b3c572872915c148de19891e5246b03641eb52338bbe17845d952238626484a75ec03318f52d3e0298ebc8e432d3c39050aba446350a69dcd0b1a76353c69584ef215548c603191fea45f350c767837b1de548b65c2922b85be2f6a914d1212165489e229844717913006222845b08a23002912cd431d660e04779522382b237ba8b2d16515d148860f08bb2a41b130c906521f82462e8a90ec1451949486e1758b76a43305fc25052179bce37cc1dc8dd4a42b0b7c5ec4bc785be2f1a855c3b90be93ebe8558fae966705140a18b32a38f10ac8e352138b224762908c1d51379483e27385fea41b13142ad4b7382da05ac5b9520b89da17fa8f2c4d123c947fe2ec85d723fd482629383b0a40f022c04481d0a40b012c05e52038a5208ca900c09503a11a7e299869ea3ff3efc10d4fcf8b223f3a8d6d1ad1fe947f600780190189301e8538c0708a22f628fdc04923f303140108132a3ef11642298ba0a2b707f40ff886322b620da7d3c4931f4e3f128fac16d1e6146e68dc84aca0db14a41184fcd8a5241b2354c53315ea048c4c5469f815236b220bc1231f990e160378355028a114481886a90c3e1a7c3618163070a101420b51f38d4a40c28f8c355095a421c81851ef803a0da28f6c4cf09aa156a8ecc499206a17048ec4a5f946a28cc1cd8a3a94b32964526839b14bd47ae16c891498bf050c2c98c5ea30b47ac8c28a70a3d7114c8c28a60a3d3048c19b8dd4a3cf17642eb85d123ba0b2c8598fbf23cb135c2ad51e382d63ea28f0c4632185477e60a8feea3bb07ec0ff82c6a3b714a482051d98d961baa8ebc0330e3a44d2886c5552219475668491d382b236da8e8c017004a03128e7c5d90bae3cd409951cd8a260cdc6ed4c21842630828e5c0490265308614482c6943728c41698a1a8857)))) (q (q (ReplayFast.packedGroup 6 0x3e7a4b5c12307360f846f4495d8bc63d2c8c9471d8bc63f9c2b243a9875208ec6be43a9875235b2301c4e906f6014c2bd45278c06149a064c0c91c1e08f46b74709847a08fc7064603847a08fc68245fd9d0636b411c8e348baf401c384925c82eb323427a804102e9156e646903f226112a627684e71c7110e671783b91c4d0d0e1a18cf519f6100c68143438686103c2028d4a868734bc2038d2881ab10cc23340c788722f4a05dc5511efa48d2057c459178901c68d48d1a805b098c057807b005a01c42f68489180e02ec1db80e7095227a2057c26f04c602ec01680710ba202bc8c081bf018e0d0c1e0821f03f60e54254806723fe42cc06a809a8a4f338c11d8cde875308f4706439184723a121b1ccf1195e343a063c391018e0f22064c23b1afd02be01680710bda12246038263017600b403883b701ce0d8c1e0829b1b3a3bd406480af075212a629482fd046102be65580af005e342a1d4ce0f095239e21b1c3b701ce0f247e689e8819313bc2718e32818f14041b180c6817700b405c80b5017601c424483b701ce1744131826f01f603d407e91db246e17b42eb81fb0a0648a47ec91ff239e013c00d8067072a471c92780c924ae156c29380c707520bf40bf45ed8ba216d22ebc0fb043d15ee019871d040d158e1e880c68a4f149c90581591bb1156e7608edb1e02483c6a745279a3a342c11d8d3a895314848084071a34601c224ec23f201d0ed62bd924486c70f441e44353810208e48744071805a1224038835180f611b20bbc4ef040d03261e18f2d07ae4832038c02d091211b4064926704c609bc91b846708260dbc13583b701ce17441b1834306820e1c219835101aa035c06c92030ab6431408183f302220ed491491ff02ee01c21a8c26304de00b41db80e70ba204040f48c5706a20f5c1a991ed090649141fd926305fa040c00d906d23fe05de0bb84e3093a33b468d80af006e33e224ec49d1e6e180a24ec4e31b2600bc73a80af8a4608f40409051015d05de0bb8d3f1a4234046788d151a6e0ca404181f7006e01542f68f7082ef05dc301802f0062358a1a9c26f04c609ac07385d107ae47b424183fb248a008400d9263240647fc038cef900e2347c677823d144d01c61a980531b3e00bc03885fd0bd63dc472b4363a306149c1e440c984c609bc016848908da48dc233826b017602d407a80fd017212a48ed809d08da03241e3839286a705646f1417782b23792064c5d90bae119c2ad814d03a2059490691ed048611b421a835306c600ac0bb849d0ac61504064818b21c6188c5cc91f3153d158e1218ee51f961a0c33d862b0cde062c4bf44a9805a122407a826304de15441af83d70786460a20bcc01244d090e0ef90b8805b468c01642418bca335480440c9938226d44de89a512ee257c2ef84a504461b5432c8ce8805b09bc1319237060e090c17e826f01ea09ac2a0802d019209045ca8a33172247dc4ef4241895215041209283082e28f2254cbb71766487c5ac4241a17226f44df895f1a9a285a064c02d0486072c06a80d701b203dc25482fd0481021e2f2853324d21592016c2430396035406b80d901ee03d4254826324060bf4137920d23da4824064826b0536430c22e847f086a48ec1fa8563162a25745c691ed07ea48347c486951fbe00b45cd8087146e297c0918de6810f02a42998cf11b0635cc6d38d991b2a36c46b1805303ee1b4c1958107010e44624aec9bf0bba2eaa2b1d1ed07ea48ec90685410ba20e4c7ef821f041647fc16482750ac626044b5867b2012257452a496b8cb219bc1278a8d1eee2ab24aecbe517da2da45588be90246088c1f08dcc8ac7158c0ec895d015225aa4aec1d921c2178418f8c710cf605b40b586591525158e18685630bca257429989af05be260c1118e7e935f0b7c4d74981861a27344d389d313a2260424c817103be05148db496b92d64024341867b0cf2196412789fb13fe40d44fa496b94d6296c5178a69140619dc0b5921c92bb25944ae896b12d2484c4b84981a2ba258a2b1c98113dd12a6131826f241a09ac2a091250952278c2b1927908da48ba4f1c46d180e0d246998fcb242912a6892826304de47b42e890c308fe11a421983fb0026479c4f1424384de098c135824300f6299418384a90a82158c23690668953077c2a08ee50d061b746418c070951299612180ff01f601ec03b821d04de09ac2e8830721860d2c8e7846908fe45ec17e82b304ea29947e78b1d21e628dc5188a41147e048c8e64b1d933202a493f8720933326644e04a65963a26b48a685410ca607648dc91e914c946e62f0831f0cf61a04337870324ee29ae5358f77145d2c7658e8b3ea2bb269c4e9902112f52c7632980a9163a43825b0c16d02d62d82870c1d916e6496463886230b861794337921a963b178463882d516393f3e5ca8f2185ae2c8a4d6c2df14ad194e16f925a8487194c4d68242882f0c1c17e8416967f0b7c59f4baf85be2fc25a9cbaf17e1090e18382fd04de098c13585410482090c20bcd4d16a643cc51b8a41082e28a26a6d1f722b92d4e85c89df172a2edc50bc5e3142d277e85c8fcf0bbe285c5c589b316a6105e0b58416848742e45ab89bd17222a7c51e8bb3174205ac0548533044641947908242848309bc77286830d0218ac3818241230a2a046a689df17e2) (q (ReplayFast.packedGroup 6 0x13d482b49b59ed63d5a473c54d24750d161a58345069110f6066843d1fde421c60546e583b612aa34ec5330e391a6622f90c28c6b07948d845838b22111c0a28543019a0f3460a8418859b167c16644e188ea0ed220ac4fd183d0f9e029832b0bd617a41f390da87cb014c27d832b005e138c0fb80810a461b9431a86970be60f9486d43ed8a123d5c10d4279877e09e4743435d995e239a1a6c0990a5608ca13cc279069a37441db8b68869b0fb41938279077a0edc1b78dd11d263f7c27084c71d423a746438e1909f63a640f9823f069a15b474d838d1a4644d4682863b0dc617bc7ad434d882a13ec2d283ff0ada0d34005835d1fca1a621f6c3b7077a09e41f68e9d06de37447498e8f1fbe0e1c2638ea11d3638642d282050c7e18ec37f85ef1e5e0ffc6438e9887db2da46e8434d8ada13ac20a85a507da1ac4385858284f30ef41db82790026008434a84c5069a0f7c868434d936a3a5c1db827900260d2c08189b5023a0e1c70c8e9d0e0a3a3c70b823f22fa028c1a64279a13a26d403483b7023a0ef404e8e95217210d434e8e8d06920d2c13c8e989d1b0ef44da909d217210d434e80371d1942e64da8e9782b63a6a74ad09d136a0ef485c869d1c2d3a3674e83871c323a6474781f3047e44d4195810700a645f431c809f0bd1385e75084071d311a767dd8e17083a1a7484d8e969c2f426c74a469d8d3a0dec84d8e8c8d3b3eec209909b09c61a7470b50b9a13a0ef42008e9921363a4a34ece8d0d3a436a84ec9b5076e135426386950692004484e90b8a1a33a4c8958e98a1730ef41db8e9d1c323a4c74d823f226a0ec41c3863907963a3c2f58c98a13b056c4dac3b7023a427469183b71fce386474e8e9b09de1c147508f650b4a26d284ecd231fce3a6c2068ea0a13711d41fd4b9983c602845cc5097a4a63d5a830c0bd12fd1b362bc82988d5702a463841b5873617040b8903520c21b340da86ab07990ba60b582e8a0ff3cd409b40f383d6023c1ec85d90aaa45fc86140ed81da06d407943118622050c317507387364182833c1e3019a41fc87c506189564184239505188c607b2824c22f01224802818c0cb0a8a1c7c81b80f0a05b16642db502588ae12b280dc5450bc6335c60550118bc640ac605500f83ae41227fec55521fd3ba67748da29fcf0e348354fe190b2215c0154fcf843a1ada7e6cf5708d13df616f91ea9ee30f8485d4f4b8b3e11a2687c1091a1d3cde0848c771a1d3c2e27482029dd33ae41df8efc9dcb3ad41df8ef896472c8c1688adc9db746240e84e8592fe289a304c3bf1c5d02ae01c82090c1202aa5f5cef51dc20ef46ce4bdf97be114c21d8bea97bf2f7c2238be6935b26b45194bd583fa2f52741c31b0a9e176a73cc59905910a1e14382c49cef13bc2b8820498a331443204e7581f6247a739c5230a7939b627e82b70a321bb478f84b10422002c1404e35a0e61c5260cc4f318320c2a1f7c107080e15b41f74e0f89d244d47f58c4e9bf7425c81287289bd7032c8494de98b8a170c1f0841908e2379636586c082f7076c7fe417982f605e238dc0430e3537667ab83b51e9937360908b069b5b1a547c44da7832a04ca0bcc179005536661ea83d70ba2072c2194d9582fa11ea6c6c0d907b535fe0268f2c9afb005401381329adf107423a912b09aa0fd26a7c05d123d3536023869497f316945fc4d4b871644022d8c5970b6134fe0478f609a77006c0994d2987120d2a690c1ad056204d268fd09b1a2934761578a5a9a33011462b43a3893212541d143eb892a125c2b683ea987f03ec61f471b811e00aa35ac495092e100c2b6871b0d6a0faa1d0c499092a14841d04d158932125c88243a381060e8a0b7c2d70a3102163268085045605bc2f44d0f8aea0a02685c521074d341631c8d048d3b1a742f586431a0b1bb489a853318912c560698b149a070c642cc85da898302642604c8380ce320a680c5970b6533ee00a8023018133c6785821a99df0e0473b4cd59cda39cc1bd8d18995f02948d74c838a120da262cc4f321a515de2bb85da988b034c7f04c21993616ca20dc145088e106a5e9c27301c615645e94c0b8bc642f2600c35f21452fb6214806506d518762cb8430825713c4095856f0c392fa628285da97ab07ec12f4bd39e8e3edc12f4bc983c60c7a5d9c5e5205a0c7a5d5c5dd24ed2c562a3904b162a093a558cab11be12e6e26991ee9733406c0794b8d819a432a3dbc7b70f7200aa030c36506d601847a04b69809a0d2a5acc5dd25012c7611185e50a8a2c7412681b50372427258ec65b0cb219c433d82ed0362401a58ac6ad0cc12ac66ea83731bc12ab62078174895313d42544a9f83563162549c1dd24992a362cd91c894d7166c6104a658a8e40c252fc035222d296e01986d2840b13bc10246b78b3e45ea1f4c32b07d110fe08386b6818f10fc0638bd9086e2f521a9c03906a527fe0d591fa93f7302c6f58ee8818f10fc22580c6887f2f345e8843f179127a677a8f9713d125fe1d4897f1b4208e471743919c720e446d8437186e23a9c1bb8eb486e30df41b88ed093c7017489249df9b3a3b841dd8eb2937f377c6eb840b07fa37ea4dad0d10b1911e604b847902fd26be27a8041188926962038d8c8bfb00fc0208db6819303242fe49819dda3b341bd8d4092ff0ea473f497783d6) (ReplayFast.packedGroup 6 0xccc3ee8c8f0fdd217e19783330b22164c5ac416f885605bc2bd802510bd21de4568c8f106110ae2158877114537a62a083d498ef150c2a2889b213a1fda42cc0cd0196216243bcc770876111443b4c77886a31da6e8c2690ec1228e451843508a231dc43c467d8c4a19f484c4d338f2e123c4454c8da13a1fb263ed05d179131de196832f071d10ae63b843508560cbc199842d038231f429f88c298fb11347a24c7788b231dc22988a698ef10d4197833322e610b2630c545113d277e051909290cb0284638485fa1220322333c66705360a7c14e88651b71199e333857b13be318410e885e98c3277c333832f18c218e43768c7f1c4a43647194c61865e0ccc78f84b110aa343c76b49df8af60adc10e89df1cbd217e1998e091cba13d46878c7718f9199e2bd832d0cce0adc42f4667865a0ccc75d832f1d5215ec68786671e4e215442f4c1f8b320b1a4dfc2b7137e343a4efc32d065e382472586011ca126fe3338f2710a905be0b7832d065e47024cbc18d03ae491a4b5d10b0e2521f60f984ef0a4242dc104487189ea3182434c017076e0094060416f90d206bc0b7486990d20cb419889de90d31ef4247816f82de005c014813910721f0a0b7c16f053638ac198833302ea3234320869122620edc60f91d11dd606ac2028dee82df0cb4710832d02de13a475f416f865a0a6c2bd816f10bf0874725416f865a0cbc75484ff040618e431d8ebf1e3e17bc0b788548af70cb41978d33065e217c14d88691a8638ac76784f5135e0edc01280170662014c2bd80e70182307a434c85f065a4604014801f004a135c00b8869087a1a9c3f387b7046639c411182f7107521a68c082d305be209c816888090cb00a400b8dd090c306a405e485fa302202442f826d10c1217e8c0880910be0b6421e485fa30220243dc885f0e9609ac430c2d90d4d217e8c087e710fe039c13981dd202207b443e485d8a8a150c42cc7e9213a220a276c4ed047a14e47ae871490ab13fc9284839865a0ccc6eb8ec3104b38042028efe8fcb1f0406987a08f0709b4353474984d61a9e42a886909261d2421e87e5062600a400f8025065a005c198870f10ba1a9c0698fe11072123c3c181db10b20f24430809d104a408c42f485990b21b5442a88690882051400f8017005200943a4870f0d4e3f8441c848310ca12b46f4885e90b3007c00b8029004a1d2438786a71fc220e421e87e510ba034c42a886909260c4c0a285f69073120c432816d02e21e0c17f88388e1f0cbc19892348d4f21544348493087a1f94189885d01a61a9c432848710da1e0c0b281db0e1e129c36a85f7104a0514430470f90da071c42f885510d20cbc1998435086e21c2353c85510ba21a421e87e50736413482986a70d4a20e436586d50e1e0bfc3c1470f8e1e170c37248558e9200a400b832f06620ccc244847f10b221944cb88552186117442f9235091a04cc430885d12d61e0a4cbc47f10ca1d242448859065e0cc41b7923510ba217c1cd89968e9310f41398029003e0094196801706621d247f083c9003e005c01480250e923f8424780bc8e931d24880486d86620ccc23d474990da1d2443447b5886a26fa3a4c74903ca10f43f2833106661ed40528ad91fca183c11186a51072413485c486d876e415c436885ca20b07940775101a0ae217284ac1e5212a12aa412c32f0666323c0a18824a0af0cbc1989056a1d301ec1c9499790b20cb4198899710a910f6131843c9f8f3f1c87850e383ae226c42588a709320334187816b21c6408e8119064a1c70cbc1998143028a43864198c8f115d434e4438311209f323c41447598e82323c3ac4cd799ae129280cd0191186178c46350198bba177c460443d84c210f2806c801101e3c66066831096b31dec647878e8857165c215443d84ca10f2438c42d10c121b642c8749004a005c198848d08fe1e0c05f88650146495221ed0d310b210f442a900d066e217a21ec43d21a6216484e885d10da150c3a4887103ba3c643838b590ac93c6606686170d5a03bc80c80a307361e0c240886490e303342ee887108c612348c0878300d2075c78c80f1209e2192806c85910da0cb43da85331d6d10f686988590e92427442e886d065a21a42f1843d201a2d6629987b4887b1d240f2854310aa10f4438845588aa2d6221ec74910aa10f443085e30a86007c19680170b2e10ac03e843500de40f484483bb1a4d434e3a490d300d20cb4197839300de2152869c74910da427442e90d3091221a2869c0cd1f7143462cb845f08553ee60f28fb89e33121c3c1848308fe216443480a31e3142762ac909ca1733654432509d865e0cc407183dca10f0cbc198854d07b9415e2a683d49fcb42fc81b8ce89e0b0cbc19880cb019a3c127a2c45908823d14455859711453d6e1978333028605144164f45886a110421588a29e5f0a1473c482d905a323c4514f0591263d143f64ec78a0a167c87f4e9782d602a40bd4e959d663bdc2078dee8c5b076c3164e939bea10147784e8d8a0a165c87f49e38a9a278a565cacb05a60b445744e178552102c60a4c298c7612e46144b2d9c66169c71b4acb95960b645964e039c2e37fc2048e029c2f102c2078f049ba306b409c4d239dca367a682cddb081a3b1a657c4e709fa32e2643c3b91de9307e77083bb1b3910fe200843e982b))) (q (q (ReplayFast.packedGroup 6 0xcc42468489111203147c440d58ed20c8c06a88b70f96177c215832d066205bc44483c9091e02743c9816b02f505be2ef842b02de1d740f283e5095a1fcc370843d0d0a2f220b7c27115021a9a06ac16f064603540da878287cb079431a80a520c506d62158fdd0daa1b241f2903520ae06d21f2c769065e0ccc44281b3110e323c16a8828836b1da444981b30bf105be06a8323111605bc3b485e120ae226c81a81b50da2151c34287f7179237420b7c88b087a1fdc82b905311350356191876901aa0edc0b8832d06620f24699809d18ea0cc4196848f0792009400b86a704e202f206ac76908560cb419880d5091e1e3475d86d70c4a0f2404e8ff481ab123c3b481b30bbe415c2e08495061e0cbc19980d510be1e2c3c78c8f0ef60b5421e87750a8e1b9c36a81e1165d035621580d51f9610f206ac42b0ed206cc82b82e3004a135c11b816f1156076c3b485df02e2170424a830f01aa09c41f240d588561da475d86e103b605c424a80d50fd63c6445140d58ed2177c187842b065e0ccc06591f5027a129470485471f4e163c06a44a588563aec37081db02e2125418843e58ea21ce43ac80d30a8e3e6a191c769065e0cc4199901907ca0c8c45488c1117206cc4588c8f106a129416a843d0ff2151c6cc889e894b0cbc19981b31162323c41a8593061e10ac7d3848f0f350c8e1f283b720320c3c3b4842b0646129439788b710ee124c2d18897213a1c3c3f9875d0a8a07946058e5f20361b5493a850b0a1e1b9c2de85bf1ecd168e2d186590a86173c21592490dc21a140f3831e8b9f10f43f980d3200a1f2a2d1c42b0daa3f142478792894b40641878769065e0ccc24a85c1094a38844538c770dd219e42e78833191e22bc1f085a28b9f0b5c3b445a3a0ee0edc699414987c20522252d0190ed2168c2e7870f094a150c2a288930fd606cc21e85f985aa3822252d0190ed20cbc19984a50bf21bae2c88593105917e62e08495061e10ac3738fa70daa1e349248ec2894b40642d185cf0b821254187876908560cbc19981b3094a1b5437385930bf2144c3658e5d191e21e2365c32d065e43a22fcc42b19ad173e2e08495061e1da43aa81b30eb2164c2e786e70daa45522e7c5430a8a1d4484e87388b4705c42e08495061e1da421581e518161b542d1859121ca173a2d1c5a30ed1173e37385430a8a323444945a38856302c36a84950b9e168c2c986e70a86151444a909d0fdd168e2158c0b0daa1b2c37385a319b1173e2158c0b0dc21b540f2832f0666173c36586e70b1e10cc09e862f019603342fc46cb8a8615142fcce09213a228a2e7c42b18161b542c986e70a8615143ce832f06620ccc6cc87ea87cb40641878769065e0ccc44083e5110a222c447885d11121d340d984930b823f6c448888687cb1da419783310666214c3fe83e51152230445c81b31b3222c21f2c8530ffa427480c830f0ed20f9424a85c10bf238843fb8c770ec2173c37580cb02a21c0c3658565203e0ef40ee80ee8bf3170424a909d20320c3c3b4842b065e0cc425286dd0bf237a437445f98b22164c45185f90eb10f96187876908560cb419783310666229445b87f310ee1d7424984a50196406c2a281e522061b5436d871d0cb21b9c0a883bd077e09342de80f11d4a0f947574853a03210ac1968853087a22842a181b5116e1fcc3ae81e52112440c38e809d1efd214e80c842b10a606d445b88b90eba12940f390890db61c740a88fe091573f2c35348a19172414c3fc48818e1e1ff44508881115622f62a185470ff122ae80c842b036a22dc45c91930db61c0c82c87ca90ef0cbc19985910b2621da450c49920320c3c3b4842b065e0ccc442888b111e217444481b30b82221c448919291031c3c3fe849920320c3c3b4832f066610f444088851116223c42e88890366079c2e08887165e224664786d51f3220a2440c43d0e1e1ff480c842b10a606d445b88b903ce285c3e541b5836a0c3c3b48e2123b1214e2e58543118222e40f3817120e51ff680c830f0ed210ac449889b113e225c24981b30b82382425285930dba1ba42a287eb0f3b0b5421e47698f3a1da4429479d85fe1e723b4c42b1102230c45588910ffa231c8c986d50d921e743b48487117a40d47a247fd8f3a1ff424388bc8ffb220446188ab11220cbc3b49133114210ac13886a71fba1b54352904d1dfd1e76455888109220cc41998d9510a61ff444088c30f3a076c21591ac8ffb1e74455889109b6132426b84d101521f4a3b4c7691eba220446188ab112210ac0f284a70db605440528ad90ffa427485f88a09fc30ef485f4f5d89b6132426b84d10fa53d1638788a09157120c45e848f0f3a220446181db0856129c0b688811186076c45586d70c4a048c1968331030e02741e44f27866637b2440c025065a005c19884891122123444080bf1f1122ce2018da2910311fc45e8489112222ac196832f06620ccc91a90c311420e6c7568edf066e0f84440845d11653bfe13487fc9daf209c03787409d870c143534ebb8bbe3f123f0c30f06261f82754c0cd01961e2c84e87749ce320ec03787449cbf07948084e5d904e144c41a4e51a0ae2072725c1e51f5938962a391f09c430cbc19985910b264382456c497092a22b2704c32f066620ac64788948eb30cbc19987589c03326420d48a3865e) (ReplayFast.packedGroup 6 0x21e42df81dd0196125c268c1451ed10d8e197832d003e005c03e8d248493149c1b1415f82be1ce403787e682bf007c00b807d02be01bc012838509ae08dc3a2824904461cda124c32d065e33bc66a415f8a1e082c0ab815f065e0ccc2528c8f070a1f84215801f002e01f42bd883b0e9621e406584970b7e06f43308029003e009400b84d1049116fe0b8816b10f61e1424084648a1f007c00b807d043d134611187b6899315b42018c58894b00941c284d7046e007c00b807d09b600a419684d1065e0a6410d84a50d4e13242df87450e961ce439b82230a1e173c15b8e4106ea390a2e7c32d065e39941ba8e628b7f0e1425286a709920b4400f84d1043600a426d8299002e01f401285bf0fb21f9c180806f0eea02f42e787a08b7f07741c284a50d4e13241688143003e134410d802909b60a6401284d7046e005c03e85bf00de20ec40483010f0a02f43dc8223014235ec15b8d768b7f009426b82370fc2143c2df8301100a088c3d445bf804a005c05e85bf0efe1ec42e7c0a119c20adc67245bf8196088c3b8816b0b7e305c7b445bf81960adc60e8f688a1f345c15b8d108993007c01284d7046e005c03e88211dae1d043ee83050ef602f43d682230142338a252c3850fc20b4c4108ed70e821f74134868707bb077c05f842b0c1e054436d90c1106643444178497028a17dc0b8816b106212043bd438587ba0b4c16c838505fa20021c2c3dd05b20e1417e873d0e1e1cf4131880f065e0ccc64788130e7a077c21587d9094a20642f38e250d962022252c0bf0b32168c404832f0666323c409880f06aa0cc46ca8817091220341cd8eca870b02fc25283dd05b2077c1c2850f01ce02fc2cc842b003e005c132881d0bca1324034807d01e2168c0a888190db642f2264c213043d0e1626484a507ba0b6417e83848b47118c2db4385865e0ccc64781df017e1f6440985470b46179c40c902d08c620241c288108b470ccc1988d95065e323c4568813028a205c2d1816d05fe1de22d1c1df061a164e2fb867b17911646105824e899312941ee82d909920bf43ec880f0b260cbc19880bf0b22072c0bd820b179219ec32c8de9049d164e2f28e508b230cc419783d6899302fc84e8590894b0f7416c82d3017e129484e84c9019a20ac2c8c50f101d13261ee82d305b2129426482630e8113261ee82d305b2129405f84c90a1f0a141098c1e89930f7416982d9094a098c39e44a586620cbc13484a505fa1f6439e80d3246a203a252c0bf004a135c06587d91e5e0a140e3901c84d30cbc19887dd0196034c3a09235105505ee2cc82ca81ab1de4168877a817f1da425280d5017e1dfc3b482df1d8503563b482690bbe05ec05f842b01aa210c41e8fc509061b6442386c305ae3dc40da44a585be0f72134c269017e212c06ac0d507bb0be4353427185f209ca134c32f066609a4647817b0ed2122416b882884d31224246826902f61e1c4428029002e04cc0918f2684d305ec4428f0d02f602fc1988333107a3654444417b82f60cb41988f8882f70edc0128017018a02fc0bd8869065e0cc491a848703560bfc423884106620ccc1cd8ee71bce101c76f41b5865e0ccc4228c8f104105ee05f884305fe1da40bd88a90bba02fc421878d06660cc46ca88a505f21a9c0da87c282f71f0c3b4817b0bc20ccc19880bf1086365445281b505fe1e320dac16d0d5505ee05f884306660cc46ca88a5076e1a9c138875502f60bfc3c680a320ae4954449417b804a005c060416f917a31843f540bf82f605bc05f886d02ca120c23f842b09b6132426b84d104de09ac80c86a718e23f2c44580a90f9d05ee0b780bf090e120c23f826f0f0e1e5c3cd870f0f16150c215895d0a661dc20b7c0bf10da0594243847f061e1da4215816f0f2e1ccc2ef81e5095a1b847548493065e0ccc30d831116b105be05f848310da059423f830f0ed210ac0b7888b0e9a177c0ed8fc510b21b84249832f0666186c869416f817e21b40e4847f05c61da40b785df2032421c0da416f82de05ec18186a682df00a419980bf090e005c099816f10da07240b2848308fe0b8c3b4842b065e0cc441c91bd08ce0f7464781b50926177c0ed8fc50dae1b8431291e3201a1cf20dac7610146438a0bdc0bf10da059423f842b02f61d8474b873682f7136c26484d709a23fc443287ce82df02fc43681c902ca11fc18787690856229c3aa8f050bbe3d6c79840d585be1da205fc0d5091205bc0b885c10ed202fc0bd888f20ae220c0da87e90f7a088c8c382ec836b12342448787087a09a42f0874d10ca1ef20bdc0d509121234196833123a23e2205fc0d5091212340b78769065e0cc42ee817b036a02fc2a0854307aa224a0dac769065e0ccc37540bf910a170424a830f004a0cb400b832f06621ba437391d90cf21c04449901f213a48d43f680bf1efe43320bdc7690bba0354244848d02de170424a830f065e0cc4199817b0f0e217c0da86e923b219e43c587291b321e3a0dac32f066215042a183d50f1505ee06a8489091a05bc3b4832d066205ec21e91d11f1206d2191cd8b1166366a0dac5dd091205c42e08495061e0cbc198833310ba1fa40da86790e52221c6478d991052220c0ea8c5e836b1774197833310ba1ba42c88593209e221a0bdd0090d0618ac0918fd282df0354012832d002e)) (q (ReplayFast.packedGroup 6 0x62e0f2817d03161c040508ad902a21a0484c915a83171bac37440bf82fa1f344248795014202fc0eb8ad9116a18440b6862503151c063d780bf0f911bae0f2817d01423f1c56c46d187c20cbc3af874305f22a043a343e187c21aac197817d0e621d3c3af873503b605ac1118ce90cc2196c36e8671161e170c25543e18d560cbc0be83e111321f343ca822303ae0284674903715b10f860be80cb0d560f8413686d10f12216c3df85e70d391b4636886e995021eca368c17d04463f9467480a10cb240043c046ab8d561b2e13683e08d570cbc0be86a71502226417f88490f9a088c674865b090e19c481088b48d4f05f442d82ff106e1ecc1118ce90cb6121c338902110c50f8619783e10f32227445f817d060a0bfc435884d0fa242641118cda87c31d8c0eb889d02fa091c3e880a115b2183c32c8ce9044609c4426432f891a12240fe8023002a02f44bf817d06261cd43b687bb019611fc3e483e1065d1a7e032912287b325dc1ec92350716430a1ecc0d912ee0f647fe83d68d3b028480140878a86021a070c0e100551a3618282728cfb13cc155896b162519e60ed869c886f10dc7e5466783ba01bc7c78baa8a3b013486b451ba29e2152259c51d0966146a2fcc50117d10cc6198801e802f005c38d4179802e05e20b9c01702e5173e00b90328b9b005c67545c5802e48a22dfc0172219165600b90c48b27005c8594553802e154a2a5c0170a95164600b8f16829b005c0a6457b802e3c52015c0170055137e00b84de8887144c2214149807a15bc0a445758b42497a293c1db23c5143e0f0902487db019c1f6450389d2308a26dc4e9218d135e24d8e82850f052c14340df802e091c0be80de817702ec6c644d18a063f62252c17d1006088c3d2417182e241ea21ec0d91e8110ae24684668273009c00a813887c307fc0fd81430f560b340a287c487bb21bc0f388228753076c7d1438f848e09ca1aac07b043d0cce137888c859f207c42881e783fe07ec60f417d86aa05f41c7826304c21d1c132876306661d3c2a1873503ce07fc01181fb03fa00547e185d7075202f4167873f059a11043ab42cf860e0b3c39d438f871e0d540be833304ca0984435885b0f66039c01181fd002a0f742999061091e215a1eec54303ca1c721c7ca8106ab0d540be83331132099445f826104c6219c3af87cd03c6150c0fe8b8d0e12175a1aac48906a90e161c6821e86ab05f41aa8263066613642658cfb00460ec400a8dac86ab05f41318cfb03fa25fc3dd433381c615645ea43319bca1ca2197c49502da075c4ef417d865e05f40d7869e82fb05f4197c79f03fa25fa0bec17d0fc612243fa867d065e12243fa8773013a0cc2197c307065e1f5a198d0f10fe202fc7fa87de865f05f416c87e282fb05f43ed82d106061f5a0bec1ff03f6307c3fd830305ba1f5a05fc17d017d0cb61aa86a50d7e0f3c2e69148861b1564904427f842212ec13f4269883a32ea11bc4b90d1906d627e84e90a3105be6eb8ddf0f6a20920afcef10aea3a820a4c2a518b102fe0ff81fd05e900961f08dec803f16540a44017802e009400f815f017e4784196832f04de349443f415f802e02fc13586a705a6009438791e1093615740af882704c64794681415f802e098c2ae8017017e09ac35382d3004a1c3c868849b085647940af85c91a0620bc4158269028a477c8a4415f802e09ac353870f070a057c00b80250e1e0e1405f826b0d4e077c16990d102de077c3f282370f8d05be0b780d3163a06d411bcfef17521aba0b7c70f0aba05bc2eb853309121fa20afc8410fd62c743e040258856005c012815f03c209ac7e186a6804b0094215801f0af60cbc1998c8f08c9057e00b883305a61d22012c30d003f005c1c2802509ae03ec1318237003d00a668084650b71007e19683311f120f241ee4017803e0e1400b86a705a6077c16c838f0d4e02fc26d8029053210f4231815e887b02fc2d0842b065a0cbc3338e891c363a8c3008e90871f035405f4017817e005c06ac5990b65005e00f832d065e0e3c00f83850052136c14c8017087a09b405f8463060a035425282d110661d047ff8834894b206439e8fff103910f63d682d10f510f764bf87bc802f00a400b830106c704cc159430d865e0cb41c9417b8a8a16420afc42b1f8620ca00fc385017e0cbc198833302be10f4169836302ae3b5c647821304ca05ec60f81c704ea11ec738843d03be10ac00f801700fa15ec18687650bca1d748388f76861b10f40ef830d213a01bc439887f0b7e126406685e50b250d8e21e81df061a4274197833306c612943ac84d1036a382464783dc89a310f484e889504ca2ecc45844a586c610f484e84a50e8a2104132835520ce213a252c363087a077c186909d094a20ac3a083dd819a0f7407844a5a13a007c00b807d017e136c014821304ca307c14b84a5065e1d441aa8d30894b051421e81df213a10ac25286bf09a20544340831f200e17148a4889e89a310f40ef909d085603c4066889f09a2058c30f867f200d1346066909d060e3aa40918892894b10f40ef909d0c1e19ec07880cd200e227a1b1c43d03be0c3484e842b003e005c03e857b065e0ccc41d88270e9621cc6478499019a21e42df84d082bf10ac00f801700fa15ec1c2832f06661f842528c8f02be0d8c41d874b0fce) (ReplayFast.packedGroup 6 0xb4c5a347678ece376c67f83751bc51d9e3b3838106e633da3b3ccf506f6374a2cdc59d0b36137a3b2c4d505311d8e37f8b128ec3380c760475f9b26362c1b98d9e8ebb00840aa475b8936067c0c9873c8eb30bcc0e84757812203923aac2d315151d4e01d87348ea30534893474fa33639f23a6cd531d5634b41b98d368e9702a405288d28e9302844d847479e82320c69247458a763e220d2c20b039e07442c884dc833306940cc81d08e870f2c29d47418e3a36da39fc37b23151cf60aa81d08e77103c1578c148e73169c2818feb09651cde27d873589ce32e2399ca9905be2aaa060c57901811cc607e80f503a11cbe3978123024e2332397c90b02422362396c72d1ae6138c6b8472d89d213bc6d842ad85520ab471b471d85520ab4718471b89e63342216c14d08591c3e01c823f18a2081217ac23f05e90a5624f82948e13020c17a470182ba37521b8c371238116562ca81008ddf101c6a446eb870e09a2374c55301bf037c12f46d184a20d32366c2a103b11b2e031805f03a11b1e2728f1c8d5703fc0e846a78d6e0fe234fc2a7225906460c881d0812b02540e84677855e2ab2338c59708c216da334cae705f22b5232dc4ef04050346068869e8bf303442fc45db81a23b6a2e9c0d120fd16ee06890488b6b0344366457981a2481a2bbc0d10aed13760688cf089b3034468144a581a244e224fc0d10af1126e06890a0890b0344854447181a23e821f0c0d11ee90f760688fbe873f034479a439d81a2176a0e8c0d103a10e3e27286ef0b110d8e22f85b085eb3d9401c90e685db13fc37140d1a0be174c2da849b093e0342166c63b0bde312215dc16d0c590ae62b68c1284f708fc1df85f483e30ac47b641e7847639ca0ecc2b71a1d04c627a82a90261068e1688b2a82fb13cc1528c6c826331a48c6412b854e04aa082cc7f09ea40fc8c640d193f6330a067c2d3167902fe7be8b9505ba2b7205ec00f188d029e1a58349001e130c1b4402783463d0a00ac13102fa009c39d830305fa0c1c3a387430e621cd40ec816b002a19dc3418fed161d00560be80bf019e034401381310e760c1c39882fd0e8605ac39a822306061d1c0ec8023002a02f439681ff03e207ec0fe862b0d8e041415c80a704f6042439f82cd03ce1d5c85d87668573009c098873b0e6a05f417e8743044607fc0fe8e0b047e39a2053c1f1004e04c439d8735060e1cc40fe81ff0e5a008c00a80bd06061d1c0ec817d05fa1d0c111816b017e03440678105014e17cc334864b0bd218e40fd82b90576081c25b8281056e391215dc131004e1cec39a817d05fa1d0c11181fd1c250ae60fd81fd047e381415b8c55042104166b38d7b030a00f408285e91b06059631c8176817f009c098873b060e1cc417e874302d60c0c39a82ed02fa088c3a381d9062607fc0fd81fd017e1cfc0b28e3f18f20aec0de416582fa0c4c0b282b9037905960fd81fd056e31ca05fc02702621cec183873105fa1d0c0b583030e6a0bb43a381d902fa0c4c0ff81fb059a0b143ab813d092e06f2013c131017e05f418981ff004607ec0fe80150196009c3d28165100e0be418284a510061ddc05e816b03ae02841768d7b187206f409e82b9058a1ffa0b2c1650bca3dcc40d4165863a1e940ff81fd179219ec33783630eee0c2417a816510c90d8e3d2817d01960bfc4019021102a120c585880a804f0c1c0ff8027002a0d8a197c22301961984341824d0b8e2f22176c17d0446198433b82cf849a172c5874131826209b416e82d105b20f72138c36b1a49062e30290de82630b740c5817d09ba07fc265802309b207ec26981fd002a04c415a8c1f058a23140e382f5059e1f4c0b88271117633ec24280bc82630b7416882d9104604c417c82ce82630b443d5829b02fa07fc0fe822304e20bb409882a1055a371a138c1ff03fa09c415582a11ad2382c11e8e1c84e30bb41388239053f08f471e427183fe362414f829d1b7a09c46ba42ed83fe07f4735829d1c2909c6011801510c1062e0c582dd0ecd062e0f382d10e7d04e62f18566817f02fc09c818b05da2a0413842ed83ca178c35286d5095509c605f818b065e04e40f2817d0a8a3fe487c82ed209a0e3c38e817d04e20e741cf8329019607c47ed8fb9220643d436a802f00a6138c27d86c90a7a3d9c37b85bb010a0f9c238427183ca178c7d282710cc10e3e09c818b03ca02fc2f1865b02f90bb60c580bf065e3fe409c81e502fa178c2a282ed0cc21c1c7d290cd0ace138c1f0838f0cb740ac25543e1877a440a1c7ce731e5243f2197c17d10b60c1417c87bf0f12403c41f42ed83ca178c138c6dd0955062e09c817d0e9e062c3a3830505f20c0c39887350e861cec1118ce90cc218ac293875283172a0409cc17d04e202fc09c818b060a0be43ca876d0efa05c423f8790831705f40c580be84e304e405f817d0e621d7c18282ff0d4e1d0c39a8b1d0b8212043ad418b8aba0e3a09cc18b02721d3c3af87430e6a05ac0be822319d2196c33882ed0b8211fc3ad4139817e062c1f081d702fa032c19780ef0c1e19647d281390f66088c41b413983020c0c252813904e10cbe050832e87c305f406585e521961a74197c0a30f9a12243dd427183fe1c120c5c0bf0aba05f41238270817f1b441f086ab065e008c0fe80150d9602fc0c590610ed9))))) (q (q (q (ReplayFast.packedGroup 6 0x3747a048a1814623aa44fc15d02c233e244ec21304e5226e0508a0a91330294466425d84ba471244ac8951229225e53c8a0b15f62bf472f8908912b0b7c504489384261ada448c8551d4d223e10e8ed88d8f169c363488d88060c2a442c8851229222e48a8889a4961e1e2d485ad1df517363c38eb48b37166c2e64887842e087a442c2df0ee5220e16f898691030e4c88a821e90ff35846d784071b4920064008ba090fb21f401bc037007a35b243ecdb70072357243dcdb71c52101c71848799a8238a47668e0f1dd9219e6418f4710cd10b6088842c90ef3d545584873802645e219cc4e706710c5e06e83da85230c5c148486f88ae46fa0a6d01518ae0532145c28b00e921b62b782a506cf43dc10141c3838614fa00bc015187a005a068c0d106cd21ae6ea8df1070233e20b9ca85151e2ad41988ab2825f04bc0b948698b4a16120cac1951039219e65d8f4d2229038691280e106fa0e0c69340e19d6a0dfc6a240dd81ba0382431cefb1d720e046a44861822616d20cac1a1032a074242fcb9f153a2d548298b9690bb3ad477684031df50c96192832b1d61216e16f8ae086cf118c22f83668dd3248c48e89510662253223cc28b0dd1046608c847890b30c4c6f548579e7e2152429c03b1ad91dce53a82dd154503060ce80c08ee31dc43b989a51b2121464a080a113a902562d485ad1b6502460488094909f08ec6e5484d92fe1f2a425c01322891d2e290901286bb24d43a5835c880b3bbc2028df2890b3f2c242442f958610bc1688b20894b468c25247498e92249a424c06f03ca3eb4287484785a6256a422ca3305a62872067c0cf1721210e8d18568908328f41698a228ae3148c2b848379efa20da41fccfd081e35423bcc7791ac120f60d59028907748545c1483985be24e2329c653133120de9208b86906b2f4416f8b7c8137072c04d483391ca0b7c47a47358e6a0b7416c8bb49063029405488db1f962342417cce91ff64552416c95f01462392415cbaf17211cd648a82df15cd08de19d82370e691ede3db844d16a515c62778571041115de2bb83f49053003c1b54827a1d63c3a412c8e9149e258c5288a4d141628ac0eb8dfa9047208c05480a511b1208e4e780a112750d96641836484bf148c3ed422d845a097a410c1a901850b2e2cd82ca86cb1adc1b291270a0a0b2a40fce2b1dea08ec73d40af815e2f0240ec00f1a75206e2cd82c6853f35d414f8e148d4f1a9c8774819835a40522c6d1cb202a0434085873120f10b0e190827720da3c441ce82c30eb1161e0898298818b023406244b78b1a12dc2c34817811a205612a92028b7f16fc21e48138a8a49d2408c113052d203e6cf83731b2520361df8cc890173a3c74383731d391e866d587a11e011e3e3c783c8901315a47b99208900f050c5a148059c5a367c11f8ef890072e745518bb120a62d6a400cb2b175a2e9c1988b568fff103477847fd9c4e0ef471747a58f4a38623fdc4f31e0d1fe647385688fef3c1c11f8db28213042401c8c7a8feb05e423d4117876e17d2089c113022d1fce89584d521351fa670f86091ad90fde577812113890d1e23a83f6836b06d427483468aab333487f855508791f963f4834c8c3b01043f244458c3a11123f8d0a30e891fbe2cc85928fdb3d5c2708c8e8fd7114422b8be28fd3428c29d47e79d7e37f42078f028fcb00e401e8d5a8afb17442be85be87cf0efc1f3475197361d420f3c4ef03cd110e2ee84428257103c09547e38096458a147c14b051d1f8602090b48fbf11d41e084c5076600843eec4c707f501d603c807500f6005401543dd84160f72276c1d718f912fe01a8e3487cf148c27641f7897e0f9a042c1f701091f6e11f8e768b2747742c94745876e1d123eccf971de91f5e0b5908c8f231e440fd82c48b9f47742e747d385ba2e922bdca5924dd068e0d1848585a60b64564442f85b22b0a08bc11703a105360a6842e886701dc2bd814d090a10ca384c3bd0e111f468da91eb14811f3e2368cbe8f9b29c416f8a3c8f93012461840b3816602dc01544458f921f342228a668f9b115c3e447cb94a63f2c51947c9948e110452247c785620b122bac575149642ba3e2d0eb04110f760e783dc8f87065c398473d865221f20e3c37b1a11026e0e3809b0b21176e01080970e7905ce0b985da8f830fe40b747bf873e04ca3decd8b047239ba3ddc44d17751cf6238873c8f732e2c7e58be28bb317642b447b799422f9a3dac23b047e36023d9c39f23951ec67698eb706e63be23d7c4c51e591eb635b84688f57346c11d8d088f5308fc6c947a58ade38c23d0c23f1c651e7e6b8823d1c211e76117875d0b751e6e2da82b28f3346cc15947978b2e05523cacc2d05a60b7c59b44af895e30ca3a0c7410e3b1c741558df48f27077446d47918b360b223c7c47d1a190a4e177829309aa42023c6c021045d1e2e0ac8df28f13167c2e247598eb216ea3c3c5a71d71141e28385b30b32086a3c2cf43011a0bec117475d80321d723c1c9b51e991e066d585a71b5d1dfe0508994861300b4184477d85de3d5a3bdc4cf1f75068e0d18ae68ef3103c6d74777984211b2063c9c5018e2f445e690b117951dd677e85a71df1107e20f83f48ee710142078da88ee3356c6b284031abd12be59f8f20834f069c25781ee8edb06bc7a147699746) (q (ReplayFast.packedGroup 6 0x7360e685d5197e27ec603838908610f5e3f78fcc87ab251c540892a84bb0f5412e83d68ebb094410f45879bc2101c76a42998226161c14c82bf0af115ce15888e48aa704bc3df4527807208e42b944df889a3f5429340db89be154c06d43cd8ba2003c00983cc81231d7404849598ada41d24abc1ab0b19239608781ff0b2a067c79148c987da32ea25ec039055617ec25e9012914313cc0198c22910b00c41578c188b07313c6248c990b06436a42dc04700ba0e2403e48479d8e0b1a166c4e9226a0dec16646ab81ee1aaa1e1c3c3027520a62718517208e3d7a413c26f139d1f4e89e90848f6710d46ec89fa8ee7221416c87728f371e6c16c87d28f37216c48a479781ba402a3b7c0ef220a22ba14cc02b042a0a623b5c4ef104d1a6e1a4834b098620a2333c915024e2e92324c2730c27095c10f460786ca323a302c039220e3cea2fdc4f3055643dc103430b8e160c2a2a7c8a1149915360eb80a11f91142e2d685a91c750ae619582b8838718140e143cf82da3fa21e6c4d90f2d0c6e0d587b2828f0e6c7fc40b1863609b41e788c9016225b44b3844d03c21dbc3b5896f0bc6302c36a86db0dc219640a887030a9a09844ab850b0a8a433438f901b1f4a138c64a81470a4619241e690ec8a9b02c44b683cf1192259c2268c0b0db61c0c0a886d50cb21b842f1876f0ed609844ab8545219a406c16b8146879f09ac18dc95f079e0c6c4b840b1941602c4464826b12be0c6e06a8846816302c4133c4630b7102c64b3831b12ae099c4b4896100de032c0ee80e70876051405880f10c26187c3618163023a450439285b309b2163c423841912be1bbc43982f70f35116606585450ccd0c6e130895f063602c416f884712e216641ce43dba27a087a133c26712e202c422f85970a7e07141ce426784ce11644b041c388ba0d7c0e183da84cf099c16f895f0d3615144f9426792b2099c16b895a8a1717ec4ab42678bd20b7c4af8267019627ca133c2df12be0774037866701e225bc30782670cb228aa058c541016225848d189710a1625bc137854d0a9e23244b2895700de07747b786130c1e1b0c32c82d7232e1c7c4ad89690bd3082c35b450b8a1623248d189710a8202c44b08bab0e0e185c03781dd0cce3dbc0658a1e8a17468c3038970865b03347b7832d0c1d116622e81ed079d02c628580b0879f0b7c4af40b192e217442d1896d016217a44b840b192da02c450b896e8163116447288c918161b6c0588151079e42fa2f4c5e912cd282e285897092b3181c464450b85be142a302c35f1415142e16e90f312b102c60ee89650ab2255c065854d12de150416f845922aa257c80d86d50db6142c32c81511f4a1c7c88280f1079a020401780510162181478f82d704210f3e22c81e5143a3dbc01780cd0bbe150431a90890daa020c32c86a5079e0b7c4af83cd0162181478f82d70a8221541308a2b8e3e255a50ec1510db645522f4c5e9143a25ba2f4c44d0b4217a446488e591ca11344b348e5894609ac472460785be09ac4af45e983c2178c2a0876f0ed6302c93a86d50db61b8432c86a502a21c0c2b384e3028e255c2ac89651eb2422487c90bf00da0ef40418c4f0c0e02c20a3c4e303c2124c18980cb0e3e3e9488280f100a213f4291802f010201bc28c86ed1e3e17a4042908f028e18ba50fc9570ab2259250eca17234625c250bc2df04da257a505c5d108ba429a1e6c3cd0d3709b44b743cd85ae09844ab83cd04d623221e6d1550db605440f080cb01e201ac882895b0e061b5435286590db21b0c22c85df219a151480d83bd079a093c285820b04221adc32589690d3638024f9c26112ad1fae3f58bba93cb35646b1823b1aad277e0f081df1721273e4e78a3e86cf13cc1b349cf84de45da4dacee11c5636741168ef4934b18fc37f8589219e15b474c4999856e31ea4b5ca1f209627ca0b2cf1f02c9258e16982d91589254649c80a113950a0e153828280cb1094032418783ae028c0c3494da4c2272a2ebc5450bad248e49183c89283023483449359b6e37846f8860319f1158e2b18d9e92630da422e836c92470d344bf48c1847e38aa2b1ce2d11823be2280c5010ac505567188efd047e368a032c06502a9239e1bd8d9291cb25b47e5895e91b72f746748aae91a713f410846f38de61462463c23f1cb123163e082b2893b13bc24e82048bf317e41b544398872387a461c4ef0f6923061168ee2917f0fe415948bd83f6019c01548bb9da6351c71786031df122e6740823b1c6122de5308fcb146d22d64e38fcb136122ce537851314e11fee65d821e8ecb0bbc3b291b28f6b1e7c71c84eb1c751e7e27484e509c638f21c8c3910f3e1ed41c846798a8a19e20bbc20702ee1fea458ce2d1df208ec73e48af83be077449848ad84763612074c1bb01d122ae22089e4910728e450c8a3b066228a214acd6d1b460abc6ae429185220a52060c0c3009203023dec7bd1c3d039604480e4862f003c00d831687bb0f7410d47578b5a3ed23aac8831229096e12d87568e8f13a491f85188e1308741cb4017a21e005a294c10d1b4d08b611f870881b7036c116425d8a520972199c333002911e61b78746834b07ec0d243618eaa2a8a18bc361062d0a361468478915302844c948a7a286072c85248a580223cca164c8150739026e04d82c89147) (ReplayFast.packedGroup 6 0x33040cc8a5f002e309a185c49507d60fbc1858c53054a07c4648412b830206ac629812b12ae324200bc3b7077232d407d801687470a9c4578c42862b0e1c18a42a7999e332c35a8cbd07463304633823f0812327c1df82a718a604443478cb509c20d1c648841d054a32a4515855a8d1f126451c44098d6a32f417389cf19690a9e35a8cbd09d6027419a83bf1eaa103c35086890d1e138425886ff19220a9c34f82d7219d0e8e6338a45193e102401d84eb077e0cfc3498643013a10d41d18cb50d6a32f47b282a5143d291635a8cbd05ce32d463389cf893217c435186430c1a0ef435a8cbd007208fc6588f6521f6273c62946b58d6a327c5238cb5148a33041ff83eb0d72190c6338cb11eca314c525c29b1b8929161e08a44948f126451c8c66948b3f9c6638345184e319c1b78387146e347c65446b580761ad251dc47517c1273e14d8181139d28e6275823f19151ad61df86b4897b169c25e4a37847e44d2515c373198d0e8e6218c9f198213c420483a28d43310c65a8c9f09e2103c1d1c3bb07461a846aa455789e2155a50fc4e11921287654f8c5287430ee41d0427f856e0a7413f43f587ea3eec2408c3c941701bc2ea904302c527f62a98e4892fb2cec1fa496381b63be247ecd25113e34f41a5489f9a4a0d144c0452d8b4e14b42814185830a2a7444f8962830b09b455c830313fa258c53d82d1150e1664182897d024221bc47e81dd01420be4548816b0a9a061403781610c4a2a9c36b85a318162ada0ddc1bb0ba9258e5058abb05be258a505ca0b10de09ca50bc1dd014205ac07681590309282e55d830305ba29ea4b1c26d153925366e689da90df098c430480d85b22032430c86f10c2227e16980d5150d21be43082df15752186135826315390d5e277835684b3096413948238b4e17ea11ec9e5047a08fc6da41778da605da408cdff1ac208fc6dc42eb82d60baa406c2d3158d1f3e40285a702a9154e6bc83bf1cb107160e285528f7f07143df4091838a02422edc1c50bb50a660e282988637071418d40d1838a0342355c1c50d550b0e0e282c28593071416445f9838a17e23cec1c50f3904be0e2812e832b07140ca47c3838a21822bbc1c50aed1d6e0e28810822707140894199838a0662219c1c508651d660e287588eaf07143e14731838a1d6a365c1c50d951c960e287308ba707142e945bb838a16ea2dac1c50b6915e60e2857889bb071426e44a1838a128224fc1c5093d126e0e2849a88e3071423843e1838a0f821cfc1c5073d0e760e2839c83a307140e8437987060de2331c0cd0edd17560ee8aea8a9f227c855452983c207544ea450b92c62c8a205c12102462bd2057c86f015d0fc6204840b1be90dd688a8f4d1fad09c61b7827084bb428c1a6825c86330dd45a740e983ae063431386290c3e05440748162820f15b4203810707e10766411854f0161073e2858b2c838b073c105821f038a076483585d50b6612240e28c070f9d0c566bf84c71f7907364a68457190907163318c2503b20e340e285d50b6607320e2c1d9038a14fc1c68c0e85cf0f0429441d9998a319450581cf0416087c64e829b05ce203401d84fd0eae32fc369863909620a6c64e8105135e0dbc18c83150e4a1ddc257848b03b22c6415941d9983601140ec465789ce195a505c319062a1c9456646f383be175a028c051006a139c27e83810de50b9e1738c409333169c627484f883a213a4b0c3bd1ec5162623a84c08aaf0cf434585ef0d1e1bfc2c484bb0aad213e1a380211add201e1c08cae8fe7051440342ed864e0bb22c6cdf3109e36da018c9991b6e00c4684458ba1aa130c6a5443f878e451a0becd9f01b60edc77d843f1be201347688fdf16d21f7c1c38e2d100a3bb477983ff0b1618fc37f817c8b1713ac79d417d835a49cc0be8278887f036c1db858d0fe6162c71684eb087e32c23f9ceed1a8a1f7c6a6458d81b60edc2c6815b1da23bcc77683870fbe0d222c6c3b702b6162e1a28ed1070e3bca294c7df0d2a004400987f2861713bc358830a81b7036c77183b91d6a0edc0258cc50b1a3bcc7f389611be206ac8e585290216162a4b0c1591a8916362c68df112c2056c6a24961876e411403d91468b1b06ac662858c92b70ad410d4957890e0ed22c5c73118790fbe15784eb0ada101c1f786b10e16162a21fc63f0dfe1904157856d087e256206dc9611b3d008e01180da86570cac4ad48af85ce255a060c2e70181155603d855490ef0784457425b80be096a0c8c19d05ce0642436c33510ed08de2718236851b07fc146409ba3ba026a0a6cd7d029910161df840490d313cc436485789ca21a2317c2e70b19093e42b8f2a827b1b5432c86e1062618bc127813d20a927ce1b29082939f013478d41c79c5a071c71148b991723bf24ccc033007a33e24b8c3831a71221620388848bcf179c2ef85e11705179e5ec85e7170d1dbe0f2903b0edd25be0f6827292db0acc0c790ee897f0e0427384be893b14841de849c92d332b435144bf8bfe002425f496780ba09bc48f4965853a3a82473cced11ce367a4b0c3bd1dc5257e8d58cbb058d256e0fc8c1092570e046a048e59fae0b1a0a7c14f058917660b5818483b3073c62b813502660a6c08185d91d42076466945d98082073c201899919250b9e2ec82e7181d1fbe0d583c723f5))) (q (q (ReplayFast.packedGroup 6 0x35417e8303027a213220cc3eb08320e342dc441987d616e421a841920a209ac130826d043e141c2928741112d106620c804d213e33cc0858e790a1510663a08add0e820fac20c85b9086e121c43e443786de16842dc80a7071a34c4684918f1a8910661f580690a9e11842318af515ee10dc57d43eb8b7230842dc8b69014e10d419a845f20d60d141a585b32346004c2c7859907d62ccc5de8bbb08321b0435d84110246049c196849515d919e66cd8e2910f208fc777437b86f6378233bc08d2409199e27984e789de3bf205dc4e7017518ce4488e4882f7032c60586d50cb205ec10f46159efa45922fbc2df13dd17c616c89c08b9f07bc0e842198986133410c881a8b3f0a846b4457d8ec2380c6ee840d1d9111c623880410072362a238c8531c3d00be01780391a110f961f28c891a0e00bc6b543698cb219bc16740f986d211841b640198b32173a007c019001e03e407d915108e115ee23790fc89af340465d42338bc2177451f41a195fe135c29f823303424052294c4b11e3e0adc864800b11a5132615585a7231d007619f865f0499006e007801d003647f42ca44158082132205dc37d082a41bc05d44a18afa228a24cc0a3014a02c21fbc56f0bf506de2fb83f683630cb444c80b08307064c0cf81d081d706c40db81b900de03ac0c18162891f27dc502423d847a27946dd82391b9d121e7f383d18096029c7a88f53035e47e406180e704de0f443a089351176450435491a687a3132c07e80f500960bf410f829905650dee1bd8df0814f0f440538eef070e0d121e8c387083a1a6a053c38720d60e1c1a2834909860d2c007836b083a38a41c39045068a029c1e5834909860d2c007836b083a3bc42118b691e12366c2438edf07a20e72243c23f0be21a8c3218969196237e223bc23b0ae10d861b08a270ca61c8433c857a87e70aac4b243eb91fa349444f834b06921f7c23b8013098e470a178c0cb01e23f8c82542979aba37541df8df2852713bc11f860482971f543c8402785de4204046829309aa0fcc14b82f10eb6004c0a58725004d0f9601d80350082337a18bc049073e22f217fca5d05be28d2156cf5706da141447241b39dd63bdc2038dee8337066c4218307036509560a2919e83670c140cd80d5159612340d1848702e621dc2dc84351a020bfc8ca8fcb0daa1b2491c82d1162e2c9c59290e5165105ce243819b01aa098c18382ff036601ec8b685b9086a468c680848f060a12340b98317093105ce56581a302e63f2c591885f0a66220a0b9c17312ba033c40082d316822a245a59053163d05ce2a2854302e621820d9c48d0eee16e40cdc48f060a12340cd887705fe0c1c39a80bf24861f4405281b304ca1dcc56c81510d0242648af80a510ee2b64307865901960fac1f285c7200a2d6a0d9c305060e12340cd87350a5209cc44984870c2a123418283070e6a3f2c0d9830705fe0c140cd8529113a0b1c1398f6b091a02fc3e89243014a224c3cd8467035e06b443f41b3860a0c1c3e882ff0a5212340d681af0365066e183830504c6123439a80bf0fa207a429482ff090e06bc0d6819b0f663f2c0d9839d04aa0324233815309421f3c40141b38f661e6c39a859f08ce20441568667159e2b8c0d98ae48c2b2a04938414f842a053a059c757029602ca294c305060e2b321b0c36105be2a0a167c16b04460b3a196c529065a0c0c16e898a8a530cb416f89b2865b0cb425185290c2a18cc196867713ae178c135826111aa25ec605902b016119de1368633865a26cc7e58615971e0cb64ec89d5065a1852318c4fd0a590cb613788d50c62270c03781dd0e2210d422f89d1028a0cb47b989cc8c63118c388461593aa27644eb861513660b4c06a899a8c2b09ac13088d5016225ec17c89a702e211fc4e945f78246049c4c445898b4a00f4157871b204e18fc25d86ff196d152e290835689d7015c02c81948933136424bc3dd043d039602f80e4892b0acc17d85b4892744f4021891f22a203e42384445853a3cdc32d43a18c4a0e82204cdf307eb05646a343f384a608ba1f7c61518150fae065876e84ef09bc00a854a84ab0954836413d8eba09da00bc01702790ee600b88588623005c18843a3802e424a1d0c0170c610cfe00b8632837b005c0de433d802e17da185c0170dcd0a9e02c908a835710d42228574825710d42dc8c0681770df4273833c802f0a9c6678c43002e02ec65e812b193e103c50e412b999e0a9c621801700960f1c1a58c67198e04ac1d18c52825712642068cc11fce0e1c6138ca9215a347205dc403080e327c3f78c52802f0a9c6218ccb199e005c64f80bb197a0fac35986970d72190c1e3804b092a0d2c1b78c6707de331c68a8c53195206ac1c49273184e31ac64840bb854e310c00b8c9f078e012c24c8495092e124c17386950696132c05d8bf718062ff41f987968177005c64f82a718860f1c0258cc70696333c24c849701762fd422e836317f2330205dcf53078e012c1a581c312fa3eec1fa8477022a07ac2504017999e332c27582a7188612546338041061632f400b833f0d123cf41d08cb5078a28ea00bc30b197a0edc1dc8cb508ea162462e8c8109aa08ec7e08c530cee1b7c1b786410d22005c09583b9196a317426a83b718b5005e1dc8cb518ba13341db84751f2a02ec06c884f17da) (ReplayFast.packedGroup 6 0x28c2d78c710c46170c364847280e70874692405b80b6428c7b9822880b7016c00c8d2506de01cc89e88150ad101ce02d820f044e025c238874f233a07142ae80730ae21ec2039cd25233a00640e28f9d040618e478f80df043a01cc11c884304b508e641683b705aa18cc19b81d8841f34948ce836f0032025c0c082390916120489e83af044e037c7ce820f1f12181211cc371233a07140398435044e060411c8307142508e67e590f31411016e02d822980e60064139420f9dc63b2c1b98eac80b7349410e919d00b6091c04b80191a4a0dbc0e28f9d08e2081c31c86411e3e1a441148ed11d4e393c107804f21161fc4436911c845332cc72b83731c91037e04b875e80b70dbc02d837101be224c2344227a33a025c34a40dfa33a01cc04b869a80b70dbc00c8d2510e6016c55882270b32468c453405ba116011402d91a301bd089e8ce81c506de00646928873007a08748ce85a1048e025c3a78f9d0452081c31c864d1e3e32cc7688d93225e08e4113820d05c60adc8d185b5101501ce03981c5233901ce1b780191a4a21cc03985a1063a025c181821d233a3e7423882070c7e19b417082b504520adc40591a3052108a672b8e490c02393a039c0191a4a0dbc03984eb211501ce7ce919d1562431c3208691045201cc181891480e7447404b80730b4e348a114c2a92339025e1b78d250032124a048cf4f211501ce88e886d0b9900661b88d2506de03ec07b80ff003201cc1e4809103fa02642328c9b086502460738d2501f61a8c039c0731a4a097400c87b101f619442d0919d1f3a11c40488d231f121d141d7897f0e9e11d4787911d0c7219041558691012e105415c84fb1d4d025e7588d9b066e1c9a048cd2504ba03ec07380910a761a82048cd2501f600648ce87b10ca216840738371086a07142b18097047e024204bc26b0f9501ce69280190f6203ec32885a101ce01fc8ce8073012e0716155911c812f3e2417a856301231a7c6c5407386de34948ce81f301f609bc12e801908e23e7410e826b04c601fc3d880e706e210d41cc80970a761aac4bf874f0d42061c78785231a4627f4286855f0ac218e4326822904560c4c23286b70842210419291930dc61b542de86a506160af44b540199a4a097407f826b0d1e0d8c00c807301aa0faa039c0191a4a0974135868f06c603ec07f8f890d52035404840199a4a0974135868f06c61acc10e80fb01fe098c039807701ee006435a8f890a161aa40fe879d038a063a354cd2501f61aa235ac25d0d6611fc1d746b39a4a03ec12e878f076e1aa607386a08d470edc350d19d1f3a1d3c655875e8d3f18046c9425d9a4a03ec12e897f04d6363410e837106de468c3d68a268d37289c34ac74f0f7a08e4407468f9a4a03ec328837106de11a434a869707921e3c34746979f9e12ba34ac37106de11a469280fb1f121d14347c7ed1d0919461b7846d06e10a7e77e829f047e22b22cfc22f0efa44521d0c8891cda396a1b0c26f15420b7c55f42c984de0d842574249821e427a0c3c3a114aa174c0c08a630b2623cc0618249030e2924328833720d6362a0c3c59f059228fc0c385a30b3245da328c5d303020e842c988f30492030c531812314aa292419b806f19ce2da466e45938592209c06a859e85930c0c2e98a63024606041d0813504d623cc06182491ab9061e537859304d629bc1d08a550ba6298c09182c914d210ec0ea818111e6092425386d70db618940a88f83030d174e0cd80b08b931b0c12a43a18b920e8417c8a2e874317241d0830314290e862e980b102d60c3c2e482c914d2122453781e1028a09ac13088f31406298c06583a11f51176e0f084ad1f1a1f5a2e9c3050b9312245378593947e0b2453484411f950b260cd80b1059228542cf8593142a0d8c5378a631bee0b4c51791ab1449167e53982c9142a0b7c2c9c303147d0b261688a2505ba035453942498932028452a41b183620924164455b9c5e156c75b454987e6454a294c2610309136e1368261234e450472f91bb030910b638f865104990f3e1e785c904a90086010842c89a744842c944958b4e38c2233c48b026910de150852887a30f1c1e84293877a0a4a12ac43b04a90dd601a880685db13944cc42c383ea0bb214cc2510585045608a83748433134c10c417384de05ca0e2c1c50ba507fe0ff829888630ef43a54419850a257a1f5c0930bb50eb61f8877885830a44160839c875330ac26d437588521dec5f6433387e6167c6ba42c991362422124c2490361096e24c88f50152237a124c499015223820e0d1991f1a0ea20d3c4352185054e21a85b8827b0da4307409b82a6026c136813d0f6e20ac4448fcb1729054e04d826d027a26b4243826506ea09bc7f38467043e25fc12e825b034e1d640a992310ad106864158fcb172a2e244178a9a8137070402681a10ad2152409e826d15fe121c04d88190591026e7b9855d066602fc25782b10b8a026c80a8481075907060d085690a9204f413682651fce121c4d680bf056646cc12441a184da09941ba826f027a15a457f853f091a15240e080c308622f7c4d680c9017e06843cc4375814e2224136813d06ea2e545f887b71f950dd613283eb222a019c0538f7306ea0ab423f83b487d7087c0238d28849309240ac823c827b10641f585b9086a121c1c68463043e)) (q (ReplayFast.packedGroup 6 0x39bc0218e1f1d6a349c52d86391e3e01fc29584d5098a133440b80ab01de22bc6ea40ef9d72349c70f815b1d661354241839d110a107c75840ab835e003c737808d102e3ad40fe8e1f228e1f248fe80e70b7e3754301815b1d4e3acc1b68423073901fe0078e6f20821b3c03f4043801e39bc07d80430ed901fe12382b8809f15b42fd400f801e3ada015c70b08a2433a007c04f1c3e08ec277800f1b1611c41ac400f915e04e470f8dd5007a013c291823b09de0aa410486390c9a325c1158d8b00fe03ec00a80431c3e375401e82a9041218e42588eb9023e0a0c7588e870236003c015404f9c3e08ec27782e3009e362c07880ef023e3ac487782b51c3e3ae46ea86df0c723c7c380813901563acc07d8493071618ca08fce1f1d72375436f863f0dfe0aac20a40f1809e362c70f823b09de3a1c0778dd5007a0a8c10486391e3e03c208cc63d0df6079a078c70102723acc07d821d092639241c582b7112103be02788af1b15013e0278eb88157087409c404f809e3a1c0558d211ba9013e0408e1f0072148c11d84ef03e60a942b782090e2e18e43218247096203bc1928eb10c6e0cac3668d0f09f2013c4ad8e4881df387c15280ab1baa00e411d84ef041206b408f81110c82182c38b824705ca09d404e82e301e206240e981d70a4e0edc7c484750232426c1a38491099e3d5c29f84dd1a32213c07740f1807208ec15287170ade148c314870309de082431f86ff028616142d380f0823f387c11d80b08157387c04e823b09de0abc36f863909623cf40558421023e048c2198e8721920b5c0a4443389c20ed47568f890af5108670f86df0c7e1bfc1578c371d6110562e689588157387c11d852301020abc38b824709de02ac0738e1f0dbe18f437d84ef016214dc2ae868c87d715bc21b8c4c877b342411f8d4687731f7479643a38dd6087a1b9c4bb0b090dc677d8eed080e37c2187c2b305ee43ba186c21f04c64452185c5871d990bd67678e9b1dd63bdc72a82a1137d0bae2dc88890a92245215ece95057a3ae42068dd485a7091c88d42458eaa0b742f84229861a14020decd931da60ef4765416984c21f420b2cff70191049e09181271325050e27787c48273349c0ac8dd481df03bc75b40f18a8a17742b340ef9a4e387c7248e8700660adc14e81650c6503ae0cd8017174204f40758b6d128e276c0b585e510ca2982075c2fd002e2e8416c8b06802f0c0c1828017131a0b4406a899c802f03bc1828229048a005c07580f102422c1422084da81e304f429485e30b420c4c2a280cb01e21984383871f1f4a03542b281390fe6148c27184fd0286110430d8e5f141605a40b5822b0a3217bc327414396860b4458240f181961b7430b8c0b02c203c2075c13d04c206140a18fa514c2088c075414393b609840c280cb06262ff40a28661037a05ac075c2f916d9005e182824501de08a409e8017160e0b445a286710d6e09845e6820b030a01bc8184017848a03bc182822905f204f400b80b101d619c44e240eb8bc63b748158528802f04f42cb81430f06425c7ab843508c20d9413a8c0b0db21b5436d861f0cde0544075816b05d6172c1ce8559030a032c00b40eb95a62d7c090806f01d61534516414385a604f42f1814305a22884050903d0ce22cc20a1c5e302d60c3c5638143141a0284807903d0746061457780cd18022c02169cad305a22c6a122c30301aa242c168891881df1224113848d060604d409e80c303b203bc39788eb0a66358a077c48d0606122411382f903b20b4c0ea813504c2061406580ef0c22189432a82f50a6640e4122871d15a50bd60ea91410bb228b2169c8d9016226a40ee90390a5104f6169837306160dc417a894904c20614065813d00de41445e74373830e066c4ee8b0906160dc417a89490142469c16c82d117462d1c1308599030a168c0658bcf00de1cac308862503190c2e169826106e60dc4602819b13ba0bd44a481870142075c0c283b901962b64338860f02a22f3c32c86db08ae282c18581430e3e17a45a343b997fe05140cd89dd05ea25240c380a103ae06141dc816b05f22dba1b9c19b0606469a1b8c37118120c0c16f8ba286e3302416e8b08827b0bd44a4830113ba061c17b872b027a2dba185c2f5129207942e384aa85eb09ac169c2d317450b5606c81eb06361efc022897685a71da416f80d5181107e60f981f91c310af61f88e9485733ad472488751a4d0a466db8d5d1be249f46e5427986de11a420b922e84bb13f432b424180ba17e211cc43b1bdd08a60ea81e10f25089e1148b8b044e09b45f2422784522e2c526826b127609045f3822716720b4411c4227844e2eec1308599205a06142d184351cbe2f8a120c229171609ac49d8a4d05ba08e657a826105ee06145b3900f060a0cb2114c2d305be2ce406a8be6844f08e45c58241127601bc1138be50bca08a41968b99149908a624682288483089c5f2886f0a8a08e45c58229091a0cb4120851317ce0b4c06a8b38847308e4135893a847309840c280cb044e2f942ea860f0cb23e94526822305f22d9a114c22717ca2f8c2f1850f0db605441148239127617540658528847309ac114c36f0fd61ee2113c26d171609bc49d806f05be2f9c1328185149a1a1c30b832f16ce089c1698b38844f1664252420f9b0e09e474f41c582da) (ReplayFast.packedGroup 6 0x195a057cf8901a2277c02d826f019e12bc41580af06ca3f2c06c8f4117262e542a08454819f03447c4805b01ce03dc07085ed0aaa10f44f980cf0a16115c14d89b481ef03447c4800f00b610d407b87cb01ff03741c0880481ef10d42aa80f701fe10941318759109903467c480d112ee0f6434c869681a307ac02d90c301a2016c1b284ae81a31a640688ccd037d0426093894c81e31f4416884d9143103be5c888db1f264022055c2b3031e1e343b2404d8bca08cc520402788ba1fe2002c4e3000a1daa00bc26b002d001e10e86a68003003c000802b000e009c77b804d1e5a0d2c77a8ef3111216e471584c5076e0aac48a82b11d3615bc05584bd1b3902ae71583670d9e207a013c8af004d013e2d38d44804f009c0d68d7f098601345b49273103a04d480a83d70436095c13087bf091207ba013c21d1afe130c02682630ae62324013881d026a40541eb821a804f499c0df804d0ae607ec0cf859509ba04b473c80268057003c0008021070e0e341b7804d1b8a0a6c15888af0056352476a8e311df6139c77e8ea11b46055452d860309f61d1c16b86390c7611142f585ef1de2160c62b8181052500ae6e282b103f20e1c1c6836f00561ed43d28e231c5a342471785a705da0c9c27d8c350dda304c28f80ab1c1900ae6e288af05620a6c1c3838d06de0134015804f12fe09440d6901505fa08ba06ec3bd19d902ae332872305f64052027c667040618e402785a70e8d013e0fc8ef91a8a3b4474e8f25064e15bc371873d0a463b8c3688e7c8087201427d87a91da500ae015880512fe13ec128834d1da63b2c24e8d928057199c14d82030c7212c40158103060e04ca015c4bb09f20ac414d802b041e010c140402b89f212e4158829b0056010e15a80430326067c18086cb09ba289c12b84610e61010e40e821b04ae098c13087bf144e118c0f7402b8056351c7178ebd1d3d00ae461853d0dee1bf425886432192196c70c40278a3a04d484f8525093610ac647825707b90086000821d001e00040038ef31dea138c6a1836f1dee2224715803305562284813863f0dfe0dca003c78702a6001c1b7843503f601341a58417004e044401083c110cd009e0d6813280170ac46794007843a10d40a98007082e0e544fd81ad202a207420b8fd70ff2002c2628341004e3d1c23f83b2804f3f5c21a89fb035a0b544b7400b89123f7a003c435009a002c6bf8fdf072a06b42448006801707ec21a804d00160e54010834b0256122c099400b898a07ec21a804d00ce002c0f681ad24e6315c80a8f5707da0c343ae879503da1314026834106be0ec43fa883d12fe29b452b80b111ea290452e839b0389002e21a80070352002c09b82fb230a1c8c4bf400b821e04b41754007a4e604cc7ab83ed02160434186861304c2173a000c00f0002001c72c80071cb610d42dc8e570b4a381c15589150562391c2b7821f0016013401383ff1ca606b462b40278556395c33e838f047e44bc0278d788017001c72b83831a260ddc727805d06de396c2d28e07086a01342dc82ab122a0ac400581111afe0ee408a84cb02f21aac42d400b85560e0c689836f0b4a394c1ff80270072010c6bc4007886a002c3cf80ab05360ac42dc8889043e001c75082b701ba0e841b783771daa211c01540dd9d420adc2b5815f02223eec20986b700562cdc28d83891da900ae2288b48800f10d444482b105361e7c026802b000e15ac2b6856f1d3e3a640888fbb01de0dbc1bb834f1d1e130c265913b0852109c06e8183029903be14d84fd0e8e49ac11d823f0c8a399c6c3824701f61e12003c4351112215c27e81f50e161c4c3868f1f0c8617bc0bb82030a2a001c01c8f390dc6091c112851f0a6239fc8208da080571e9470c8437005639b2055c43500fe0baa005c00b1162201404681a92122087a005cefb1c5a10d40558e9d0562002a055c1ad015618bc6cf40ab9df238b427982a5040618e478f856f013a00e40558e7d01de091c659817d01e2152c77140f185ce0f0477683ff044d03be7168ef9069a10c477140ab8072027410186390a460b0c0be835680173bec2dc88891f55000600780011cb602ac4578d7f1c622da41db8efd098a368c10286391e3e12c40778e8101e20b8c17785491d420adc13f800b04f903c640c823481df046410240ab870a3bda000c00f000201fe15882488003003c02680010352315c00182f5043e013e1c4804381f61f4a001c3c7090d000600780010a3a000c74e8e191b0e3a642d38039009d000e175851d054202ac2d38043122a307c0018d79007201fa055ce2d1cae367c77682b70211010e15085a7122a307c70380038542169c272856f1cda0adc21b836f0cd62da4170846709090006007829b000238b47038e190b4e13941f540018536010c00080391af2361c6cf82b70006191c469404389e60a6c103863b0bde010c74e8e471b0e1b1c1b78b69076e12f474f4043853613cc103863900860a6c03fc4f3040e18e42588f1f00fe395c15b86cd10aa3bb418a8ed080ff15bc41140439de610dc72a402789e62694103400f9d6e387c0138d8b08e208fc03f800f1cde3edc17780431d0d01fe7568f890a95010e75b8e1f004e362c10286391e3e3ad40078e6f069a1b441238e4909fa405a013c00f1cde387c021829b004e0a747434043801e)))) (q (q (ReplayFast.packedGroup 6 0x44049800f0002011c10e807d02a60034137885a801b20143cf87cf09fa21f42ae85150dda1bd4321800d00ab38bc8638df2801b3cf427e81f504ca25fc1a6836f000e08fc3fe8e231c4e0c9c02a80830a42342c006846f07d2040c1dc8e2880fb0044049836f15fe003c13780470136448403e409b95fe16cc1368a268127004419a805b06de278c2b440118aba001c04d814100220cd425486091dca318c31d85ef1f1608744fe4011801e2bfc049838d04da16cc0084093813605040a68399001e011c57f806904ca09bc00a85b704da00441c4848f10661f4451381dd0b8a0bc40498f8105fd053600783b70aba001c4b187fd09d200e4651863b0bde12cc62485ad037a029c5f5414181360994003897f100a0d3410e8f8702a6000427e815b0ff9026e57f82650aba001c0a68141100a0d3410e815303ea13f43a9800f0002026c0ad8e2f1c4e138c19485211f161bb4371856b04da15a413b85b3068200420adc55d09d208fc1d48df282a7231c70341418aba05047168ef90fb614841a68ee28283054c2748039194618f431d86fb0bde3e2c28b84b90a7205020a9ce2f09c6054c37c85ef1f16053a0a9ce2f1ec60d34713414d8aba001c4bf8153007238b40a68e0c82a7054c7068e7f1cfa13a46518c290fb5054e0a68e2d04be3be20a6c14d1c5e20a427e814f843a381a0a6c4e91e7618f431d86fb0bde3d7c7c58141843a3962083c8c11de902ee0648836806f116c22987e0800f46946cf8107006e36746b680071b4613c402082ab0a06180431c863f1b261bfc1c580bb04d210746bc843707f2361a083c00719da00d46b681591aba34846d183f71b0d02ee6d18007066a366c1918fb0806f0584676815d1aba001c19a84711ada011410e8d9f1af20df405d926b07fa0a6c86b8d9a800f00046ae80071b3a368c6b6871b052a103431f86ff0b5212da003cd6d1b16367c00381070536092414a40079b46001c1998036820f368c6cf8007006f05040008d5c800f0dbc0008d5d0e3618e43588d8b055e13cc31f86ff020e366c0f982e71b2e36841948521006e239c00383b71fcd00de375841d1af20fe427e8f791b0d001e1b780011aba362c6d0871b0c721ac401b82af09e618fc37f81071b360b9c6cb8521065207cc6c988e709f61b8c2a5856f12fe361c1778006828300dc0a08da30b1236746c58387006e1b4c31f86ff0c721ac427481071b36162c1d1402d8146416a00ec0c90f2a1ccc8a681490a8a05340cd82fd05be0ad44d881d516a2088c0b5801d04ea0ba433986750d86197c1258ce90416093c35b841b16fd00761118f57029e2dfc0a280d316f600740658927005a363465d836b0a0a0b1a00ec3130039034e18980d324da197c19f414d970e077c0a487330336272c8048e4d0d0614cc36e9169091220ec60391948293004491640c98f2a084c13180c9043e0a9c3e340c98f2a084c06482630292087c8b080472242053c02b85d1050a42943d7823482931e541098a6b11261e54143883508d23eec0b740c98f2a084c13183da814b1ccc41b819b0f2a098c44982fd229a128c7d785e703c2128c2568fcb116a1b5c36d892716a218940a88a16802309bc3ca82b504ca1ccc00891690192249c0ee8f7316f6029451840c984de20e40f1801122d21e541328733056a3dcc5e3914d014b151c065826f0aba029456c860f0cb21a9438f824d14ca082c02a84ff0422088478f86ed043e312c3968c4907210046132873304de0534008914d0192122c16f8950819309943998011029220ec7d78fca8023091c0a4815308d62dfc5c38447029a027441b826f229a1d2406482fb187608bc11883c900221eba0a6c14904de05345c3892716fe111c0a985e71076198c7b98b7a82a705245bf814504de249c0ee82651ee6122c3998b7b13620c4c0658547229a054c652833f0cc2054438f85ab0e55054e24589b102da11f45c0414d906e09bc3ca883904ca3dcc3998bc715fe44dc0658547229a183c30b8659065e1c7c801820b0bc20b1c1428b6482933dcc137814910721e5444987330d6e082c7ab89f30c0e10d45e38c450cc21b7430b8fdd226e20ec1da847d22d202948a641498f2a20dc8d588930e661adc105826f170e249c5a881dd1ee62dec4f986070292311421a83df107619843158835029a2de424589b1229a02840b59064829b2dec62286610c2e197435e892703ba416c58a8f6f077605642084149924e1adc1058b7b13e6311421a86610dba18d20a1c0a3048905066c98d9f1ada13246d1413f86f234c41bb8d448273444c000837b19f1043e14d87410a92043c160413798c6080478580391b1d04ce1c5839d08460902095c9130efe061a092c0a31311047e1e082e7068a19e208dc13f028217ca08cc40107fe37d208ac381001d042e0858d2f19ea103469541118fce0fc4682410d90c6103c435410b87e220fa07bc00f1ada38bc89f84be81a30edc034838301a2029c0de82e7113d03461db8beb05ce0d1477540cf897e38b2028cf89015e2de400780511772033c1ec869922d1033e5e087bb1f9501465bc81df04de2f0c80386810e0619ec32c86830d5a19fc30f85e50a86159c1318aa514ca311427d805117823f2c16f844d067101460d384fb16f2459c5bc81df01ce168434c8051177a089c0a28163024a) (q (ReplayFast.packedGroup 6 0x9ac13180fb066a000401c804301aa10bc023c0ab12fd010e03d80d5143500e6017803180f600e2017c01d04c635140178d49012633e4684858907a2350a017c0071a8e352468482ab01ce00bc1db822d06a6015469c402f9a92013c6a284e3003a0cd402380a71a6213ec28c86f50c860814684401d84d600c400e802f1436098c4404031803a00bc1318031110210ba018c01d005e00ac031801d005e0a6c018800e805f01ec07d8007001e0874131826b007610bc3ca829b00ce16844d78e0704ba38b200ec02f0086003c03d80fb000e00ec14d8073076e26bc10e826b1c0e38b412e85a1003901ce007807b01f6001c01d829b04c608741358067135e2de47038e2d05be0972033c02b077e019c054807703be01ca03bc077060e25e203bc5d700e70c1c4d8406793f21bcc5184043805e003c02183b71f0a3dec04787c919f2342439d8d4880c714cc6a34043853600c64d78d08805f003c015802f1a8e00c40214055869a346a021c26b01aa1f42018c5331a1203744d78ff7055233e2017c26b00f603ec238800f043a00bc7038e2d106e16843f4825c805f01ec13180fb000e003c015827b005e2b6c3798a76805f01dc3a0800b07e500ae02183b704de164c01780fb000e0874131802b0b4225fc40281530f3e0d3427e83c90a2a0cd437a86f10002190c37d8055047e00c2021c02f00f641ac1378593005e03ec03d826b04c625fc1a68050805f00bc21a85b9005500be1378593005e25fc0308159115e1632017c263005e03d407e821f0086018c3ac404384c6141c015402f84de164c131834d0056039c00380dd005e041c0aa91a3087a087c402879f0e7e010c033850901f1010e402879f1c46010c29640618f56351a015c26b00fa09bc2c986150e4201cc015814900c20d3c131897f069a07f4003829b01ce499c54685bf06ca22ec11f81c680c303ec09d804b078645b405a84d30f1217442ce846900c200fa015c073066a09bc390861506aa00ac04180fd01ea012c1598285051207fa041c07d06aa07ec137859304c601cc4bf834d0e42185403d9267151a16fc40280dd066a00ac1b08155031e169c2dd8bb717f62ddc0e981e902ae17dc0b580d280e7003c13787210c2a164c131807d0106052404b81fb043a085c10a807301c203fc8ab82710166320c46480fd01ea1c942bc859b151a46ac2df8113075605fa04bc2630d6e087c07d801912fe0d342aa408380f6087c1b7800f04de185414d80831c5e3be4894863b0bde1dd4259408384de164c131807b0726025c68480dd047603d40418d1a812f09bc2c98709086a01ec1c98721042a07ec443836f001e098c30a807d012e001c4bf9267077e0f9c1a68a8d0b7e0f2449881a0812f01ec1378593072608540fd826301fa03d4059808302b21634024831703e20e7c62b808f09420ab2041c08d0b3e2504447407d898a09bc131807d04620bf430a407d84de164c4bf808300fa0d0427b408384de03ec265821f00fa052430a8721016a02e43c48cbb04f101f607d84f7066a121c023c0010a9d00e61358027803a20da008cf5905fd00367498403081e37b2002c00d000a2014006800504ca2bfc01388b0801b09b4132826f1ee600147168ef909de210c17f87d110660a6c32d863d0df6003424781dd05e216ac58a400d800a3be42ae839912c63d8a002c26500fa001c04d80830aba00144bf801100721dac03e800701360044023879f000a25fc79d863b0bde003c006855d0972148c28b8d1b06de0b340684083802201f4003879f000a25fc79d863d0df6026c2ae84b480fb22bc03e8005002209bc041858d117210fc39d800e810701f4008826f087e451c08b800e80fb001406f8083012e0dbc4b3807c8107025c1b7801104de353c155886280fb00440078041013609bc2ae807108ee0edc8a3400595fe0014013c3e120810016008809b0aba001c0068047047e003c002834d004d00fe09f922e804f0044023855d0f3e026c003823f1e7618f437d8961001e003469c803f059a009c765403f92e23b82013c23f0aba029c1db84b48023009c0008db7002200340ac8d088063389c2908534804f00440068d0904ca001c04d879f0aba0cd430483810e2a0dd41f386890d16381c7068f3d0bde312428b84b30da209b471184b90b4216b41e48e2700fa019c7158083074a009c1e581a0802300444578db6802309bc008843f001d004601880db0aba00fc08183b70021040e13791468063037c018800e81bf09bc21f4031866a00c41db8439011e2022018c55d01b6047401882370135004610e801081b70dbc06d87e32321036e06d836f12cd036e1b7809d0fc6037a04dce2f013613a42ae80011be600f406d8d47043a3bf43188e5881b7026c000878a81371574023809b1dea0df470b85ad1be612cc37a8643205e31fa04dc0db008e09bc04d821f00ba0e2c48f409b8136036e76984fb066a38bc023809d01be01043cf826f0aba0ea439b8df3076e208204dce2f008e01f41c583f5115e37ca049c3350001001600382050c7617bc31e86fb0c7217ac2778039000a12d429b8d45076e05f406d84b90a46014c1ad87431cf9011e0238335001a001c10f809304f63bf2023c335001a001c10f804701270dbc02d807d9ee6320a023c0390aba09ec39c8ef8802332bc703400d800e) (ReplayFast.packedGroup 6 0x12241a4413f88160cb2093d141234e049c09f8e5f237508160158b0d0246079e05085e303cd080e1368016805b075c016404d8aba0132100c36f113d07fe11e840f053d07f6691800f07023dea0fdc00f10c62174201892a83f3076c0eb80e683eb0fbc88241f18142001a0f4c0c303d104ce099805a83df392c60541eb903a063a0f4c1b1000d025604a8780838f071c1968a57014202e20f3cf13037242520f1c00d001d077e24a8e2c83b31234061412b9426440c4f84009801204aa075c00901d5074e00491608123002404841c78012096a0e2c0090ced06c600481b0837f00247c841bd8012124a072c00901c906b600482a68353002412c41a7801207620d2c00915250686004843e833f002444e419380120f520c7c00921150626004920483070024324417d8012216a0bcc0090d19030600480c0802b00542cd417380121ba2097c015025d05be004835c82db0024425415f801221420adc0091059055e004883282ab002441840bd801202f20a9c009104905360048fb282930024842414180121db209fc0090e5d04ee0048bd2826300244a7411f8012490a08bc009122d041e0048900820700248a34101801244f207fc0150b21030e00480c281fb002413940fb801223e207cc009120503de004890481eb002448340f380122432078c009122103be00488e081cf002447840df801223d206ec0091249036e00488e281b3002446540d7801223da069c00911f503460048952819f002448d40c58012252a05cc009128902de0048912816b002448e40b3801224f2057c00911dd02b600489388157002447f409b801223b204bc0091211020e00488cc80fb0024468407b8012237203bc009119d01ce00488de80e300244aa40678012250a031c0091259014600489328087002446b403980122482018c009125100be00488e8805700244874027801224ba00ec009127d005600480148037001400d801d01aa2cd200dc01b091a27240ea813d06060be45798b631492478c31186590cde09ac13089371552032c167401b97ae04f4226801b1f962e1200dcbd70336272417c8b63003605ac09e84df0fae170c31182610cde29245878aa8803b05245ed82dd00370c0c5794019901a2c941688ae08013009c00d8263008600241e4834d1f3a00e401a8007001e039c00c8cab00e226ba00cc01b004e098c021800907920d344bf80e71a1203dc71640098086009c00d8f9d007200c408e803504c609ac1f28007001e00ac0738019077a25fc110834d00a20dbc4d791590e2a17fc7138e2f1c0e1a24349800900a6148479e860d015a388c1d39115100a0e94017856107960aec0774019807200d400d826b000e010c00780e7108a006400e89af019d00e600d80070086003c1df80271a8e05843ec83b71f123e7471780e704c60d344bf83191da6213c777803518fe18fc37f888d1df900c601a801b0086003c013803918fe1904348803102b235247bd8f548063009c021886b0072006c0038043001e09ec0184039804e475201aca4b0e81006e00d8035004e03f407a831b00c633e200dc043004e00d400e80fd04c60edc00c81730036125a01ac26304d6010c007826f01ce056401a8067115e36dc27a8039069a0f142c68f0f063218fc6f086ff0a02213c6f68073111a37d2039c29b05b203c201cc073017202d40ac88af1bce00c42908043242e003c6db803501fa03d4131802706ae00e410f407382b222bc6f380310a42010c90b8db7001e00d407e80f504c609ac0b983570b1a205c06290dd0e820e743ac82fd079a3df456e4067804e22bc2a740638086003c01381591a1204c42078d4880ab0a5c2078ee8808f066c1214043812600ac013854f00c6011c24380a7000e01540ac8d45003a010c1b78513023d015601380e719f237c46db917d1bc1011e049802704c6087c2a7806301ce0edc02a8cf91be236dc8be8de1222a0e1c464836501b2011c02580fd016a044c45e404781ce001c14886d1008d015601380e702b235146848067000e49f402a804280cf009c1e84063804e0f44031403980721632031c031004e001c06e823f23a5013e0cd8ff2808f039c6db8df30e1e379a021c02701ce33e46848d471a720aa41164039a082437426682f3034900c60138408805f009c0f5810101ae3e7c933916d07260e5c49884c3099a1424165401986de006401784d7004e087a017c36f004e0384236836f004e03847a5802f004e0dbc00c836501b248ac07981eb04de087c18b886b073a08a40ac8f84805f0dbc00c836501b2009c91580f304d6477405f85c5083202dc184839c804f01ec01380290062009c03d802f00323a342d9403180d20072013c069003a01ec07d826304d600c4013800f007225fc1a680ae807326b419b914a804f122410e8173006201ec1358027003203ec1318039144e248c164403984c603ec018807b01ce1adc7d7846b0aaa0d344f44031808600e4017826b02e6090c07d807b04de00c439a87d10c2a001c10e82630d6e1dcc7d788c1102500c614d8043056a00e4017826b02e6090c01880fb066a01ec015800110fa001c10e86b71f5e3bcc7158e550a1a144428982070c7218fc78f866d041a0b847e585d7047e1f32021c26b01f62b345138263066a0004023403986a200be03d848920d50076017807b003a))) (q (q (ReplayFast.packedGroup 6 0x11fc1fd403183b212340d38006805f1dc4202800e804b11fc00c848d027e009422e8463017e123409a8df5065a075411382f902a6098401780ed15f2025c568817114f100be2c082a117de41f45b540258032123409a832d03aa04fc23f801d004a117c017886b014e04e2017caed05ba2f12012c227065a00944358aed177e2ef416c8dfb00620be45ae4025868a029c4be8981044e01d45df80251779007600e8019091a04d4040401d8032123461f801d03da16e40038085017d0076246847f0032024461f8007003a04fc6db8df31be212f46fa401d9fce04040488c3f1f120a5c1d783b3036e1544099401989121234061847f05fa0c0c00c801d0162001c0d3849902b602bc06d812305be3f4c06f86270c460d8c36186c9079e026a00ec1a5018600740318f47098225fa00ec0070152126403e8043010e01ea00cc48d034a0cb4113803100da0d8c133802f0032019c0598039003a401c8b8872880330064050801b16c231ba017c02f0032290a036c227065a048c01882df01e602e45b9806c824b04a4316405180a204947ff8a408223003c60a822703061fa2040c03d030e00ec715803d8076222438e803b06de020401e815d0222305475f415da47a1c74813926b02ee12ec10e863f1b861d8c730403d810200ec1b783891dee3bcc7678def007a1322040c08102ba00ec33385b903261c7448a8303043a0e246fa836f00c6091c6f08dc10c8a13220c9c15d1be102060ae8df50e3a00ec2dc89150566199c1b78193010230546ed4081922a0dbc2978ddd043a36fc27e926b0e8e1874322823b048e02046e44193807613dc38e85b9122a0acc6eb88c500f2087435b86a7061e25b41468062829f1f642d68d22828303d40508070807700ec1c68141079205040a7803b071a0dbc1db800f0bea26bc14d897f1b8a329c3824141915e053c03c803b076e0e341b7800f0bea05040c9419f8536062e4d7800e829f00ec1db838b071a0dbc00781831c4611c47ce818b029d00ee1c6800f0206001c01d838b06de12a410e819f06761a4c34586430bde06a413d8e230316381a0d4cef91da638bc86c82dd18fd067e10e838d0716003c003803b06de067c1df87751a461fa40da89fc8327003c0c98182833f0edc0cf810312fd067e1db87e51f1202347b04193935e0aa42c6418d83f604120c5ce2d09f6195c19d86891e3e0b5c42a418782ba36da0c1c1830342003a0c1ce2d066a060c1b7911f00ba39d20c1c8af1b6e38c42078e2d03be17f43a0855682f30c1431741738e82003c4d791d482cf22a4078413f891204fa03ac32d044e04a45764005800a01d2004c0050011058e00281a882bf00140cf4155800a060a0a8c00502f1051e00288b2828b00144ca4143800a2b5a09ec00516ed04ee0028a7e824f00144f540b7800a02da03dc00500f504960028bb6823700145884109800a2afa038c00500e1019e002806681ff001454b40fd800a268207bc005181903d600289ee81e700145f940ed800a2bf2075c23f03e613ec2718a37059a0f8c31c40e981fe0b12071c29b014502660618199084a1fea042c143023d0206046828b21b901be09280f480db17942764031833628cc018832d018607c2035c54501960c4c0f2919503de397c409901b03ea1b54370806b00da19647d2871f0a46020404c808500de062a04cc311067a325408d864a80df032c0b58167085900b603780f7000a2ba40cd8987005a2b9c06680e3013100b6244806f0796001423f802c8133178c84a406f95be01bc04c80a30386118c2468ae315c2444409a82388147005c2dc409981ee006456d406f800a2ba407b89150bba026456d80a3159a0774037845b11262824571814501d242ec07586210e32058c221840715c103ae07b815101da02840cd898681d303dc03786c50d7e054436a80ed1dba0284573848d130d038e0508a08814724540028ae901ee116453a4099800a2b7c56680fd00eb15640718213214a3d1c09d8099051e01d43ae4063800a03f2016c0f715ca2ba456e8adf028e1a9436a8fdb15ce1abc30c848d005a261a023c0191229009e0028186803f0dfc3ec40198b72009c00f836f002e0b6400c40278336035424480c3000e126419680a11089007e251836f0051006600b8019024201bc21a80e9014228f200cc19b002e006416c89bc8033005c14d819b048610d47e589b100fa129c36c86db0c3e0544084806f0376058a00bc029086a005c18183070032007c0c98005027a03ac7e58fff136d007e00b801905fa0c1c1818461086a03542d991a30b1e007c2418577008e009c00383c70c5e078a023c04700c6267c4d589e706622782031c4a71f961b644dc85c91375009e02380a102e6129c54086d900c61724013401f80320c1c18184350186001c0aa815f065a2a0405080308033001418380b105fa0c0c21a80d5116e061c0238841094e178c36b86e10c4a1a1418f8a2902463f4200bc0190b66163c1368017060a0c7421a8261024e007c4c980f10cd22c44509900f14f9007e230843503c2129c00f86db02a21b5c31280f3131e3d24507401f886a078425386d90d8609540f4848313220814508401988c210d40cd80d50212006402381a3094e3f2c36c86d701ee2b8c4c38ac10d86189400f818d15ca028c241850a821304247e591108413) (ReplayFast.packedGroup 6 0x5414d8013002e289a008c001043e0c0c0af400b9a42002c008801f80020382008c0110017003c0058001043e00542fa83b702050046005800f000200ac38e8005021a34d41db80c3060200040aa836f000204348898105076e0262005c71d0022003c0178037003e002c60a4037857a0412017c00102163dec0824011800200ac008800f135e05d47c484e1005d0046002800f002200040868d2302090046000802b070207f40008871068622fc20e917522d61d9a005c3ad04f615f2000c001002200141f9804500150046000800d8e3a0012000c013001a024c10e800d0536004401d800102f20dbc0078041135e154c691814f24d5000602b801100760dbc000821d0536003c0888c7f135e190402a869113f6457c01b844d0d6e2d3202bc011007b00ec2dc4011801a063c0d68057032900061db829b00020dbc4d7803b00420032000c00d031e01741db829b00020cd4008400d807a003202ac7d9190e34fc770400d80260032026c00f0023016c4d7400d801a41ac006800f060e030c00380e302de071c0d38337089e0c0c02187ca801b0c0c0218063001a01a40be81d300b2428c0d580e3004e01340ab80110f990036080829b005a06f402a826105ee08bc1db800f020a07fc0064055837a00b4021800d876e003c1e4887109c20032025c04b014200ac0348081023a15340dc8996809f0984023404b8142010c0038303000a05e43a04047808e0be4031404780c6011c0258013009e2af2025c5a1002601545004047808e012c2d0802700ab0094029c0290b71012e02385a10096178c0298025003a0c0c4fc800508ae176a029c5e30946012c07185b9000a10d401485db0039012e025815112e9012e0098a9501f6012c4fa40478336011c0c280530212260c09181e71409014e027806280a30b74002404f85ba0022025cfff01fd011e0558047030a001402582db01a5012e00282f901f645bc18280d8808f0c0c03140438006018a01fc15f144d00e6014803b043e057c0b18a270026043c00b4029807600aa011c21901d229ac01140038052009400180390f42169c0e78efd047e025201cc003004a16b42d48042800706f4014803901c200a401c804f037a3d1c001803f0096094c04681c50ea20662021c7f71c7500e613080250b4202ea014c013221200960128013005100c608a8ef8800722c4030897f07020e0c0078003103d009601581bd033600940038013029a2a0402889c0804b09840098031060a009406880730bc60c0c17c800501ba05ac09280c4804b00940098305007200c402189ed201e0be45ba4043804a004c18280390062397c22481e505f22dc40df9038807300c455e89830bc6028481e403181ee042418280710196050407a91050c1e0da417c813c804b004c0cd802b004a16e40f58741002d00ae00a821e804b2f6405681e50036178c7ed902b1556098405681e50036178c7ed902b0149005600a825100c60be414c401592fe06bc45780250006030c1db821d002a05540b1802b08f205ca012c01500c608740aa8163005616e401281a108f21c2406440258b72057c5664015843a0274015826102f20be4190802d006207240e5805f01ca02242838039042e010c1e98551004a062402d839309ee00540a5909708f6004c23487c1018d00960bc802480870c140bc802d093e05b48d0403985f230bc268830102da16d2018c179005a0c8417c82610062074415f84d10f8500c60bc802d0642044c17c808b032e05fc24180c2805b0acc38280048057087401586d10b1a1b440ac806080571b444bf808f029100961808741000900261818005802600140048a0c800b001400485d2803b0c140584005805a00940158915000a076c00e8fa30daa1b240048017090616c401682f91422283c3948a06805b00140ed801d1f461b843429099005900ae0158005089600241db85a102d200243d187a701de001400e806b13e100ae01285a100122252012c181003a002407781b104c204aa00ec009004d00660cd8244801300ac012803100320be401280f9001200740e080048057006417c80050012178c00e8fff01f200ac0b585c10dca1b543378b0f007100c62418096804b00140048fff0039002600e80050032098409d80b70196060400481db15b2183c17c83690285007600e8019060a051200ec01900620064182801905f2261400e80251321007600c82f9130a010c24181b120720072021c019000a0794018403984c2035a018c305010500960b8801d84c225ca00cc005150200b2002c005003203c4182899303ae284c0b3831d023640e433440058346284c00e802d0236179407880050d3a066c4c9400580c603c40668004803b00b40788af105be011a002c005160500661308a7c80271224009801903da00943cd802500260064246813508fe00741da888b026a1c12012c0130b7100760d9813502321ffc6f64013802600642468135006200940618055001d004e0098019091a04d40128003000e11fc00e83b512fa1c1422e806e803b000c0038019091a04d400e8f09014e004c018802510f60dc4185804300721bbc67c4039864e014c01c8a3701d608fc31c81f7013e475a021c327000e19e47778d411de215fc07540399be63bf44428eee802700c4012801d06de0cdc00782090696029c26380130402)) (q (ReplayFast.packedGroup 5 0x1400b800700020be4007800b0021000e003800305a200242208015001a19c40674015802e00240148003002a1adc81681308037005c00480290006034481680b48027005c0048029000601dc81680728013005c00c80248007001400b8003005207b400382dd00120b440034009800a004c00b804b000600a418280088027004c00cc2dd000d004e00382d1000a013c00b804b002a004c18289ed1346397c35b88aa8027000c0298016801303d481680fc80070014001801303d9000e0028305002e012c01285a10006073400440138026005c0cd84350035005e0098019000e005c2dc8019000e007400bc01701bd00760028435004e006407385e3000e007417c81f901b612b40b586d70c4a3ea41014019803e16e4002804f004e001c21a82d100320354511401fa30a00140278027000e006416e8a7080370014004804e8033032c0f7806902f50026065804b004a002472f85df1092006a004c9c708b2049a003c009000b00d40028043000e00648a64007800e00640098043004e144c52081470aea3f2a00cc0130145005e14d80508007000c023401185360592007c29b1149003614d81068017091c1174001800236e2002c005007616e4005811f0fa2012c00c400b800a00f40028079043a018c0058081056213dc0118a27022e012c0cd865280170004002803b066a38ac0108186800b00e40024007800238b2002c21f0b72005a000c001000a22bc0164001801a0dbc000821f002a002c14d8011026e190434880071ef644c4007400d801a000410f800b0536001c00288c904a20b4a006c011000e00047bd800b05360132003c007001a058477a400d805e003400f83b70016000410f802b009247e4180812d0182057c032402b80160a6c008802f0056007c1db8007006230547c48ee9109e100c7774031800a000410f801500160a6c7458ec51d9215bc2d38366805f00ac006801f076e002c000821f002a00bc02491f90602067405e815f02aa04bc50d8461002d00be019800b053600447ce82070c7617bc00f80071a463ba41768ed280570034008801f000e0dbc0028001043e1d340fe85091192455c12b81910c5d007e008800700160a6c000821f002a156c00380110061001e01583b7001a27fc00f80068057007c008802a803f00bc008801e800f0044007827b000d00be000821f002a00340088005115e00bc6918ee9041e169c434402f8016004414d818b0002087c005801105360dbc02d8269031a003a015c19f00150046049800d800a00b2005cdc5001900160088005001601fc38e4011802200042dc821f0606005e00a803e80230c0c0088001043e) (ReplayFast.packedGroup 1 0x19000a005c004802903da001400b80090052001c168804f0036000c18280130242))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25525 : (runProg 6 (evenMask 217) (s25525,get4 s25525 0) p25525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h28 h40 h76 h82 h84 h86 h88 h92 h94 h104 h106 h110 h116 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u125 := (R u126 (R u110 (R u94 Z3213 94) 110) 126)
  have u128 := (R u126 (R u110 (R u94 Z3219 94) 110) 126)
  have u122 := (R u126 (R u110 (R u94 Z3222 94) 110) 126)
  have u118 := (R u126 (R u110 (R u94 Z3223 94) 110) 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4372,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z885 u20 20),(R Z5323 u86 86),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2140,(R Z5841 u106 106),Z2140,Z2140⟩,⟨Z3357,(R Z7166 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z200 1),Z4584,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1259,Z5429,Z1259,Z1259⟩,⟨(R u110 Z2378 110),(R (R Z6323 u40 40) u104 104),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3617,(R (R (R Z7473 u40 40) u104 104) u122 122),Z3617,Z3617⟩⟩,⟨⟨(R Z401 u104 104),Z4813,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u94 Z1538 94),(R Z5559 u106 106),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2632 113),(R Z6746 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3826,(R (R Z7846 u116 116) u118 118),Z3826,Z3826⟩⟩,⟨⟨Z671,Z5099,Z671,Z671⟩,⟨Z1834,Z5712,Z1834,Z1834⟩,⟨Z2981,(R Z6943 u116 116),Z2981,Z2981⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4424,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5345 u86 86) u106 106),Z1023,Z1023⟩,⟨Z2219,Z5994,Z2219,Z2219⟩,⟨Z3436,(R Z7252 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z261,Z4644,Z261,Z261⟩,⟨(R u28 Z1292 28),Z5461,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6558 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3661,(R (R (R Z7617 u40 40) u104 104) u122 122),Z3661,Z3661⟩⟩,⟨⟨(R u12 Z471 12),Z4840,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5598,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2706 49),(R Z6791 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3880⟩,⟨⟨(R u110 Z710 110),Z5124,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1892,(R Z5734 u106 106),Z1892,Z1892⟩,⟨Z3071,(R (R (R Z7020 u40 40) u104 104) u118 118),Z3071,Z3071⟩,(R Z4256 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4484,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5371 u86 86),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u12 Z2249 12),(R (R Z6074 u40 40) u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3495,Z7297,Z3495,Z3495⟩⟩,⟨⟨(R Z296 u86 86),Z4712,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1382,Z5510,Z1382,Z1382⟩,⟨(R u49 Z2524 49),(R (R Z6635 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3718,(R Z7761 u118 118),Z3718,Z3718⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4872,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1750,Z5628,Z1750,Z1750⟩,⟨Z2806,(R (R Z6863 u40 40) u104 104),Z2806,Z2806⟩,Z4000⟩,⟨⟨(R u79 Z743 79),Z5146,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u110 Z1955 110),Z5757,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u63 Z3140 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4284 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4532,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5399 u86 86) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2276,(R Z6198 u82 82),Z2276,Z2276⟩,⟨Z3542,(R Z7391 u122 122),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z344 79),(R Z4785 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z5535 u106 106),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2541,Z6715,Z2541,Z2541⟩,⟨Z3764,(R (R Z7798 u40 40) u104 104),Z3764,Z3764⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5078 u86 86),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1798,Z5667,Z1798,Z1798⟩,⟨Z2870,Z6896,Z2870,Z2870⟩,Z4036⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5179,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2084,(R Z5797 u106 106),Z2084,Z2084⟩,⟨(R u63 Z3271 63),(R (R Z7138 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4384,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z889,(R Z5329 u86 86),Z889,Z889⟩,⟨Z2150,(R Z5850 u106 106),Z2150,Z2150⟩,⟨Z3375,(R Z7183 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z221 65),Z4604,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1265,Z5439,Z1265,Z1265⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6410,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3632,Z7592,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z426 1),Z4817,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5569 u106 106),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2636 113),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3832⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z5105,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1848,Z5717,Z1848,Z1848⟩,⟨Z2989,(R Z6970 u122 122),Z2989,Z2989⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4436,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5352 u86 86),Z1046,Z1046⟩,⟨Z2230,Z6006,Z2230,Z2230⟩,⟨Z3455,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z267,(R Z4664 u106 106),Z267,Z267⟩,⟨(R u28 Z1302 28),Z5470,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2477 u46 46),(R (R Z6575 u40 40) u104 104),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3683,Z7736,Z3683,Z3683⟩⟩,⟨⟨Z478,Z4850,Z478,Z478⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5603,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),Z6842,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3885⟩,⟨⟨(R u94 Z714 94),(R Z5131 u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1899,Z5740,Z1899,Z1899⟩,⟨(R u28 Z3087 28),(R Z7026 u122 122),(R u28 Z3087 28),(R u28 Z3087 28)⟩,(R Z4260 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4498,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1150 u24 24),(R Z5379 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2253,(R Z6102 u82 82),Z2253,Z2253⟩,⟨Z3501,(R (R Z7355 u40 40) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z300,(R Z4752 u86 86),Z300,Z300⟩,⟨(R Z1390 u92 92),Z5517,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2528 113),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3733,(R (R Z7768 u118 118) u122 122),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z531 15),(R Z4886 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1759 u106 106),(R Z5636 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u127 Z2834 127),(R (R (R Z6868 u40 40) u104 104) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4008⟩,⟨⟨(R u79 Z748 79),Z5154,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5768 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z3237 63),Z7072,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨Z141,Z4540,Z141,Z141⟩,⟨(R u88 Z1218 88),(R Z5405 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6210 u82 82),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3560,(R Z7421 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R Z374 u24 24),(R Z4790 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1468 u30 30),Z5539,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2545 49),Z6722,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3773,(R (R Z7815 u116 116) u118 118),Z3773,Z3773⟩⟩,⟨⟨(R u15 Z620 15),(R Z5082 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1814,Z5677,Z1814,Z1814⟩,⟨(R (R (R (R Z2906 u104 104) u116 116) u118 118) u128 128),(R Z6904 u82 82),(R (R (R (R Z2906 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2906 u104 104) u116 116) u118 118) u128 128)⟩,Z4044⟩,⟨⟨(R u79 Z786 79),Z5184,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2102,Z5804,Z2102,Z2102⟩,⟨Z3317,Z7146,Z3317,Z3317⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4396 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R Z5335 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2158 u46 46),Z5954,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3393,(R (R Z7199 u82 82) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z232 65),Z4616,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1282,(R Z5447 u106 106),Z1282,Z1282⟩,⟨(R u110 (R Z2396 u106 106) 110),(R (R Z6423 u40 40) u104 104),(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3639,Z7600,Z3639,Z3639⟩⟩,⟨⟨(R u65 Z441 65),Z4822,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5581,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2659,Z6764,Z2659,Z2659⟩,Z3848⟩,⟨⟨Z702,Z5110,Z702,Z702⟩,⟨(R Z1866 u104 104),Z5721,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z3024 63),(R Z7000 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4452,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1071 u86 86),(R Z5363 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2240,(R Z6026 u122 122),Z2240,Z2240⟩,⟨Z3462,(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),Z3462,Z3462⟩⟩,⟨⟨Z272,Z4684,Z272,Z272⟩,⟨(R u94 Z1320 94),Z5478,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6598 u122 122),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3697,(R (R Z7748 u40 40) u104 104),Z3697,Z3697⟩⟩,⟨⟨(R Z506 u76 76),Z4855,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5610 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2757,(R (R Z6849 u40 40) u104 104),Z2757,Z2757⟩,Z3978⟩,⟨⟨(R u15 Z726 15),Z5138,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1920,Z5745,Z1920,Z1920⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7034 u116 116) u118 118),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,(R Z4268 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4506,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1156 88),(R Z5385 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u12 Z2257 12),(R (R Z6142 u40 40) u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3524,Z7365,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z317 15),Z4757,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5523,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u113 Z2532 113),(R Z6666 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3741,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u79 Z556 79),Z4894,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1763 u106 106),Z5653,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2846 127),(R Z6877 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4020⟩,⟨⟨(R u79 Z757 79),Z5159,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2015,(R Z5772 u106 106),Z2015,Z2015⟩,⟨(R u127 Z3257 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4548,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1228 88),(R Z5413 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2318 u46 46),(R (R Z6230 u82 82) u122 122),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3591,Z7448,Z3591,Z3591⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4795 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 Z1479 94),Z5547,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2549 49),(R Z6729 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3795,(R (R (R Z7822 u40 40) u104 104) u122 122),Z3795,Z3795⟩⟩,⟨⟨(R u15 Z634 15),(R Z5086 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1820,(R Z5691 u106 106),Z1820,Z1820⟩,⟨(R u49 Z2927 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4128 u86 86)⟩,⟨⟨Z811,(R Z5313 u86 86),Z811,Z811⟩,⟨Z2109,Z5812,Z2109,Z2109⟩,⟨Z3324,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3324,Z3324⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4408,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z5341 u86 86),Z961,Z961⟩,⟨Z2212,Z5970,Z2212,Z2212⟩,⟨Z3399,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z239 65),Z4634,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,Z5454,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6446 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3647,(R (R Z7612 u40 40) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z450 65),(R Z4831 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5589,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u20 20),Z6783,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3862⟩,⟨⟨(R u110 Z706 110),Z5116,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1871,Z5728,Z1871,Z1871⟩,⟨(R u127 Z3051 127),(R Z7014 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4472,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5367 u86 86),Z1082,Z1082⟩,⟨Z2245,Z6043,Z2245,Z2245⟩,⟨Z3488,(R (R (R Z7290 u82 82) u116 116) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z286,Z4700,Z286,Z286⟩,⟨(R u28 Z1344 28),(R Z5491 u106 106),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u49 Z2514 49),(R Z6622 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3706,(R (R (R Z7753 u40 40) u104 104) u122 122),Z3706,Z3706⟩⟩,⟨⟨(R Z510 u106 106),Z4866,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1733,(R Z5618 u106 106),Z1733,Z1733⟩,⟨Z2776,(R (R Z6856 u40 40) u104 104),Z2776,Z2776⟩,Z3992⟩,⟨⟨(R u15 Z732 15),Z5142,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1930,Z5753,Z1930,Z1930⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R Z7048 u82 82),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,(R Z4276 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4520,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1162 88),(R (R Z5390 u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u12 Z2261 12),(R Z6162 u118 118),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3536,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z335 79),(R Z4761 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5530,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u113 Z2536 113),(R (R Z6706 u116 116) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3760,(R Z7788 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5074 u86 86),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1787,Z5660,Z1787,Z1787⟩,⟨(R u127 Z2852 127),Z6886,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4028⟩,⟨⟨(R u15 Z761 15),Z5163,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2027 u104 104),Z5784,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3261 127),Z7132,(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4316⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4568,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1242,Z5422,Z1242,Z1242⟩,⟨Z2339,Z6299,Z2339,Z2339⟩,⟨Z3613,Z7463,Z3613,Z3613⟩⟩,⟨⟨Z390,Z4801,Z390,Z390⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5554,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2594,(R (R Z6741 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3811,(R (R (R (R Z7830 u40 40) u104 104) u116 116) u118 118),Z3811,Z3811⟩⟩,⟨⟨(R u79 Z657 79),Z5092,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1827,Z5708,Z1827,Z1827⟩,⟨(R u113 Z2953 113),(R (R Z6925 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4136⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5317 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2133 u106 106),(R Z5821 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3335,(R Z7160 u116 116),Z3335,Z3335⟩,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4374,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z886 u20 20),(R Z5324 u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2144,(R Z5843 u106 106),Z2144,Z2144⟩,⟨Z3359,(R (R Z7172 u118 118) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z201 1),Z4592,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1260,Z5432,Z1260,Z1260⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z6338 u116 116),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3618,(R Z7481 u118 118),Z3618,Z3618⟩⟩,⟨⟨Z406,Z4814,Z406,Z406⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5562,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u113 Z2633 113),(R Z6747 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3829,(R (R Z7847 u116 116) u122 122),Z3829,Z3829⟩⟩,⟨⟨Z676,Z5100,Z676,Z676⟩,⟨Z1838,Z5713,Z1838,Z1838⟩,⟨(R Z2986 u62 62),(R Z6944 u118 118),(R Z2986 u62 62),(R Z2986 u62 62)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4426,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R Z5348 u86 86),Z1025,Z1025⟩,⟨Z2223,Z5998,Z2223,Z2223⟩,⟨Z3451,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z262,(R Z4652 u106 106),Z262,Z262⟩,⟨Z1296,Z5462,Z1296,Z1296⟩,⟨Z2454,(R Z6566 u122 122),Z2454,Z2454⟩,⟨Z3670,(R Z7624 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u12 Z472 12),Z4845,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1659,Z5599,Z1659,Z1659⟩,⟨(R u49 Z2707 49),(R (R Z6811 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3881⟩,⟨⟨(R u94 Z711 94),Z5125,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1893,(R Z5735 u106 106),Z1893,Z1893⟩,⟨(R u28 Z3080 28),(R (R (R Z7021 u40 40) u104 104) u122 122),(R u28 Z3080 28),(R u28 Z3080 28)⟩,(R Z4257 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4488 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5373 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2250,(R (R Z6075 u40 40) u104 104),Z2250,Z2250⟩,⟨Z3496,Z7298,Z3496,Z3496⟩⟩,⟨⟨(R Z297 u86 86),Z4716,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1387,Z5511,Z1387,Z1387⟩,⟨(R u113 Z2525 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3719,(R Z7762 u122 122),Z3719,Z3719⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4873,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1751,(R Z5632 u106 106),Z1751,Z1751⟩,⟨(R u63 Z2814 63),(R (R Z6864 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4002⟩,⟨⟨(R u79 Z744 79),Z5148,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1957,Z5758,Z1957,Z1957⟩,⟨(R u63 Z3232 63),Z7063,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4288 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4534,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5400 u86 86) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2285,(R Z6202 u82 82),Z2285,Z2285⟩,⟨Z3543,Z7413,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z346 79),(R Z4787 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,Z5536,Z1447,Z1447⟩,⟨(R u49 Z2542 49),Z6716,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3765,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3765,Z3765⟩⟩,⟨⟨(R u12 Z587 12),(R Z5079 u86 86),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1800,Z5669,Z1800,Z1800⟩,⟨(R Z2881 u24 24),(R Z6899 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z4038⟩,⟨⟨(R u15 Z766 15),Z5180,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2086,(R Z5798 u106 106),Z2086,Z2086⟩,⟨(R u63 Z3272 63),(R Z7142 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4386,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z5331 u86 86),Z917,Z917⟩,⟨Z2151,Z5858,Z2151,Z2151⟩,⟨Z3378,(R Z7189 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z225 65),Z4608,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1267,Z5441,Z1267,Z1267⟩,⟨(R u110 Z2389 110),Z6414,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3633,(R Z7595 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z434 65),(R Z4819 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,(R Z5570 u106 106),Z1553,Z1553⟩,⟨Z2652,(R Z6759 u82 82),Z2652,Z2652⟩,Z3842⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z5106,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1853,(R Z5718 u106 106),Z1853,Z1853⟩,⟨(R Z2990 u62 62),(R (R Z6994 u40 40) u104 104),(R Z2990 u62 62),(R Z2990 u62 62)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4440,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1048,(R Z5354 u86 86),Z1048,Z1048⟩,⟨Z2236,Z6010,Z2236,Z2236⟩,⟨Z3456,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z268,(R Z4668 u106 106),Z268,Z268⟩,⟨(R u28 Z1303 28),Z5471,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R (R Z2478 u40 40) u46 46),Z6578,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3684,(R Z7739 u118 118),Z3684,Z3684⟩⟩,⟨⟨Z484,(R Z4852 u106 106),Z484,Z484⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5604,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z6843,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3886⟩,⟨⟨(R u110 Z715 110),Z5134,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1911,Z5741,Z1911,Z1911⟩,⟨(R u28 Z3089 28),(R Z7028 u116 116),(R u28 Z3089 28),(R u28 Z3089 28)⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4500,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1151 u24 24),(R Z5380 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2254,Z6110,Z2254,Z2254⟩,⟨Z3505,Z7357,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z308 15),Z4753,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1392 u92 92),Z5518,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2529 113),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3735,(R (R Z7769 u40 40) u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z550 79),(R Z4887 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1760 u106 106),Z5643,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 Z2837 127),(R Z6873 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4012⟩,⟨⟨(R u79 Z751 79),Z5155,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,(R Z5769 u106 106),Z1977,Z1977⟩,⟨(R u63 Z3238 63),(R (R Z7075 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4296 u86 86)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4542,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5409 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2293 u76 76),(R Z6214 u82 82),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3581,(R Z7422 u122 122),Z3581,Z3581⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4792 u86 86) u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1470 u30 30),Z5540,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2546 49),Z6723,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3774,(R (R Z7818 u40 40) u104 104),Z3774,Z3774⟩⟩,⟨⟨(R u15 Z621 15),(R Z5083 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1815,Z5678,Z1815,Z1815⟩,⟨Z2912,(R Z6907 u82 82),Z2912,Z2912⟩,(R Z4125 u86 86)⟩,⟨⟨(R u79 Z793 79),Z5187,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2104,Z5805,Z2104,Z2104⟩,⟨Z3318,(R Z7149 u116 116),Z3318,Z3318⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4400,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z948 84),(R Z5336 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2189,Z5958,Z2189,Z2189⟩,⟨Z3394,(R (R Z7200 u82 82) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z233 65),(R Z4624 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1283,Z5449,Z1283,Z1283⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6426,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3641,(R (R Z7605 u40 40) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z446 65),Z4823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5582,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2664,(R (R Z6772 u40 40) u104 104),Z2664,Z2664⟩,Z3849⟩,⟨⟨(R u94 Z703 94),Z5111,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5722,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u63 Z3025 63),(R (R Z7002 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4456,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u86 86),(R Z5364 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2241,Z6030,Z2241,Z2241⟩,⟨Z3464,(R (R Z7284 u82 82) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z275,Z4688,Z275,Z275⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z5482,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨(R u49 Z2509 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3699,(R (R Z7749 u40 40) u104 104),Z3699,Z3699⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4857,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5611,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2769,Z6851,Z2769,Z2769⟩,Z3980⟩,⟨⟨(R u15 Z727 15),Z5139,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1922,Z5747,Z1922,Z1922⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R Z7035 u116 116) u122 122),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4508,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1158 88),(R Z5386 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u12 Z2258 12),(R (R Z6143 u40 40) u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3527,(R (R Z7377 u40 40) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z320 15),Z4758,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5525 u106 106),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u113 Z2533 113),(R Z6670 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3756,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z557 79),Z4899,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,Z5654,Z1765,Z1765⟩,⟨(R u127 Z2847 127),(R (R Z6881 u116 116) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4022 u106 106)⟩,⟨⟨Z758,Z5160,Z758,Z758⟩,⟨Z2022,Z5775,Z2022,Z2022⟩,⟨(R u127 Z3258 127),Z7128,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4306 u86 86)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4560,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5415 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2319 u46 46),Z6235,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3593,(R Z7450 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4796 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 Z1481 94),Z5548,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2550 49),(R Z6731 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3799,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u79 Z645 79),Z5088,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1821,Z5700,Z1821,Z1821⟩,⟨(R u49 Z2930 49),(R (R Z6915 u82 82) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4130⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5314 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2122,Z5814,Z2122,Z2122⟩,⟨Z3325,(R (R (R Z7156 u40 40) u104 104) u118 118),Z3325,Z3325⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4410,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z5342 u86 86),Z969,Z969⟩,⟨Z2214,Z5978,Z2214,Z2214⟩,⟨Z3417,(R Z7222 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z244,Z4636,Z244,Z244⟩,⟨Z1288,Z5455,Z1288,Z1288⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6534,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3649,(R (R Z7613 u40 40) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z452 65),Z4832,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5591 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2672 u20 20),(R (R Z6786 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3866⟩,⟨⟨(R u110 (R u94 Z707 94) 110),Z5118,(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨Z1873,Z5729,Z1873,Z1873⟩,⟨(R u127 Z3057 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4476,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1083,(R Z5368 u86 86),Z1083,Z1083⟩,⟨(R u12 Z2246 12),Z6050,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3489,(R (R (R Z7291 u82 82) u116 116) u122 122),Z3489,Z3489⟩⟩,⟨⟨Z288,Z4702,Z288,Z288⟩,⟨(R u28 Z1349 28),(R Z5492 u106 106),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u49 Z2515 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3708,Z7754,Z3708,Z3708⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4869 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1735,Z5619,Z1735,Z1735⟩,⟨(R Z2777 u62 62),Z6858,(R Z2777 u62 62),(R Z2777 u62 62)⟩,Z3994⟩,⟨⟨(R u15 Z735 15),Z5143,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1931,(R Z5754 u106 106),Z1931,Z1931⟩,⟨(R u63 Z3136 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4278 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4522,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R Z5394 u86 86),Z1167,Z1167⟩,⟨(R u12 Z2262 12),(R Z6174 u82 82),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3538,(R (R (R Z7382 u40 40) u104 104) u122 122),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z340 79),Z4764,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 Z1407 28),Z5532,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u113 Z2537 113),(R (R Z6710 u118 118) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3761,(R Z7789 u118 118),Z3761,Z3761⟩⟩,⟨⟨(R u12 Z580 12),(R Z5075 u86 86),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1788,Z5661,Z1788,Z1788⟩,⟨Z2855,Z6891,Z2855,Z2855⟩,Z4030⟩,⟨⟨(R u15 Z762 15),(R Z5174 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2028 u104 104),Z5786,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R u127 (R Z3263 u125 125) 127) u128 128),(R Z7134 u116 116),(R (R u127 (R Z3263 u125 125) 127) u128 128),(R (R u127 (R Z3263 u125 125) 127) u128 128)⟩,Z4318⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4572,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1247,(R Z5424 u106 106),Z1247,Z1247⟩,⟨(R Z2347 u125 125),Z6314,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3614,(R (R Z7469 u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u88 Z391 88),Z4802,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u94 Z1532 94),Z5555,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2597 49),Z6742,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3813,(R (R (R (R Z7831 u40 40) u104 104) u116 116) u122 122),Z3813,Z3813⟩⟩,⟨⟨(R u79 Z659 79),Z5093,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1828,Z5709,Z1828,Z1828⟩,⟨(R u113 Z2958 113),Z6933,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4140⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5319 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2134 u106 106),Z5835,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3341,(R Z7162 u122 122),Z3341,Z3341⟩,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4376,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R Z5325 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2145,(R Z5847 u106 106),Z2145,Z2145⟩,⟨Z3372,(R Z7173 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z211 1),(R Z4596 u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1262,Z5435,Z1262,Z1262⟩,⟨(R u110 Z2383 110),(R Z6342 u118 118),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3619,(R (R Z7486 u116 116) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z414 1),Z4815,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5566 u106 106),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u113 Z2634 113),(R Z6749 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3830,(R (R Z7848 u118 118) u122 122),Z3830,Z3830⟩⟩,⟨⟨(R Z692 u30 30),Z5103,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1840 u40 40),Z5714,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2987 u62 62),(R Z6945 u122 122),(R Z2987 u62 62),(R Z2987 u62 62)⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4428,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,(R Z5349 u86 86),Z1027,Z1027⟩,⟨Z2224,(R (R Z6002 u40 40) u104 104),Z2224,Z2224⟩,⟨Z3452,(R Z7260 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z263,(R Z4656 u106 106),Z263,Z263⟩,⟨Z1297,Z5464,Z1297,Z1297⟩,⟨(R (R Z2475 u40 40) u46 46),Z6570,(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨Z3680,Z7733,Z3680,Z3680⟩⟩,⟨⟨(R u12 Z474 12),Z4847,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z6839,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3882⟩,⟨⟨(R u110 Z712 110),Z5127,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1894,(R Z5736 u106 106),Z1894,Z1894⟩,⟨Z3085,Z7022,Z3085,Z3085⟩,(R Z4258 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4492,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5376 u86 86),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u12 Z2251 12),(R Z6090 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3498,(R Z7305 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R Z298 u86 86),Z4722,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1388 u92 92),Z5512,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2526 113),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3721,(R (R Z7766 u116 116) u118 118),Z3721,Z3721⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4874,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1754,(R Z5634 u106 106),Z1754,Z1754⟩,⟨(R u63 Z2815 63),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4004⟩,⟨⟨(R u79 Z745 79),(R Z5150 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u110 Z1959 110),Z5759,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u63 Z3233 63),(R Z7067 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4536,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5401 u86 86) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R Z6206 u40 40) u82 82) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3553,Z7414,Z3553,Z3553⟩⟩,⟨⟨Z349,(R Z4788 u86 86),Z349,Z349⟩,⟨Z1464,Z5537,Z1464,Z1464⟩,⟨(R u49 Z2543 49),Z6718,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3767,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3767,Z3767⟩⟩,⟨⟨Z618,(R Z5080 u86 86),Z618,Z618⟩,⟨Z1812,Z5670,Z1812,Z1812⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6900 u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z4040⟩,⟨⟨(R u15 Z767 15),Z5181,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2087,(R Z5799 u106 106),Z2087,Z2087⟩,⟨(R u63 Z3273 63),(R Z7143 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4388,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z939 u20 20),(R (R Z5333 u86 86) u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2152,Z5869,Z2152,Z2152⟩,⟨Z3380,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z226 65),Z4610,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1268,Z5445,Z1268,Z1268⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6418,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3635,Z7597,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z437 65),Z4820,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5578,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2653,(R (R Z6761 u82 82) u116 116),Z2653,Z2653⟩,Z3843⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z5108 u106 106),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1859,Z5719,Z1859,Z1859⟩,⟨(R Z2991 u62 62),Z6995,(R Z2991 u62 62),(R Z2991 u62 62)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4444 u106 106),Z35,Z35⟩,⟨Z1065,(R (R Z5356 u86 86) u106 106),Z1065,Z1065⟩,⟨Z2237,(R Z6018 u116 116),Z2237,Z2237⟩,⟨Z3458,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z269,Z4676,Z269,Z269⟩,⟨(R u28 Z1304 28),Z5476,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R Z2479 u40 40),Z6582,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3686,(R (R Z7741 u40 40) u104 104),Z3686,Z3686⟩⟩,⟨⟨Z491,Z4853,Z491,Z491⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5605,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2750 u118 118) u125 125),(R Z6846 u118 118),(R (R Z2750 u118 118) u125 125),(R (R Z2750 u118 118) u125 125)⟩,Z3895⟩,⟨⟨(R u110 (R u94 Z716 94) 110),Z5135,(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨Z1918,Z5743,Z1918,Z1918⟩,⟨(R u28 Z3091 28),(R Z7029 u118 118),(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R Z4264 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4502,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1153 u24 24),(R (R Z5383 u86 86) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u12 Z2255 12),Z6134,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3517,(R Z7361 u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z309 15),Z4754,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,Z5519,Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R (R (R Z6650 u40 40) u104 104) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3738,(R (R Z7776 u40 40) u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u79 Z551 79),Z4890,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1761,Z5648,Z1761,Z1761⟩,⟨(R u127 Z2840 127),(R Z6875 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4016⟩,⟨⟨(R u79 Z752 79),Z5157,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2001 u40 40),(R Z5770 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3241 63),Z7076,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4298 u86 86)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4544,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5410 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6222 u82 82) u116 116),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3585,Z7444,Z3585,Z3585⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4793 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1471 u30 30),Z5542,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2547 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3793,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u15 Z622 15),(R Z5084 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,(R Z5689 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2920 49),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u79 Z794 79),Z5188,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2107,Z5808,Z2107,Z2107⟩,⟨Z3319,(R (R Z7152 u40 40) u104 104),Z3319,Z3319⟩,(R Z4344 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4402,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z951 84),(R Z5337 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2191,(R Z5962 u82 82),Z2191,Z2191⟩,⟨Z3395,(R (R Z7201 u82 82) u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z237 65),Z4628,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1285,Z5450,Z1285,Z1285⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6438 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3642,Z7607,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z447 65),Z4824,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5584,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2669 u20 20),(R Z6777 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3854⟩,⟨⟨(R u110 Z704 110),Z5112,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5723,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z3037 63),(R Z7007 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4174⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4460,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1074 u86 86),(R Z5365 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2242,(R Z6034 u82 82),Z2242,Z2242⟩,⟨Z3465,(R (R Z7285 u82 82) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z277,Z4694,Z277,Z277⟩,⟨Z1341,Z5483,Z1341,Z1341⟩,⟨(R u49 Z2510 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3703,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3703,Z3703⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4859,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1712,Z5614,Z1712,Z1712⟩,⟨(R Z2774 u62 62),(R Z6853 u116 116),(R Z2774 u62 62),(R Z2774 u62 62)⟩,(R Z3986 u86 86)⟩,⟨⟨(R u15 Z728 15),Z5140,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,Z5748,Z1923,Z1923⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7038 u82 82),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,(R Z4272 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4516,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),(R Z5387 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2259,Z6150,Z2259,Z2259⟩,⟨Z3528,(R (R Z7378 u40 40) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z328 79),Z4759,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 Z1401 28),Z5528,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u113 Z2534 113),(R Z6678 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3758,(R (R (R Z7781 u40 40) u104 104) u122 122),Z3758,Z3758⟩⟩,⟨⟨(R Z562 u76 76),Z4901,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1770,(R Z5656 u106 106),Z1770,Z1770⟩,⟨(R u127 Z2849 127),(R (R Z6882 u116 116) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4024 u106 106)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5161,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z2024 u104 104),Z5777,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3259 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4308 u86 86)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4561 u106 106),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1235,Z5420,Z1235,Z1235⟩,⟨(R u110 Z2326 110),(R (R Z6266 u40 40) u104 104),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3594,(R (R Z7454 u40 40) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u88 Z382 88),(R Z4797 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1499 u125 125),(R Z5552 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u49 Z2551 49),Z6738,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3800,(R (R (R Z7825 u40 40) u104 104) u118 118),Z3800,Z3800⟩⟩,⟨⟨(R u79 Z646 79),Z5090,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1822,Z5703,Z1822,Z1822⟩,⟨(R u49 Z2932 49),(R (R Z6916 u82 82) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4132⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2130 u106 106),(R Z5817 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3326,(R (R (R Z7157 u40 40) u104 104) u122 122),Z3326,Z3326⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5343 u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2217,Z5979,Z2217,Z2217⟩,⟨Z3418,(R (R Z7225 u82 82) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z247,Z4638,Z247,Z247⟩,⟨(R u28 Z1290 28),(R Z5457 u106 106),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6542 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3651,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z459,Z4834,Z459,Z459⟩,⟨Z1606,Z5593,Z1606,Z1606⟩,⟨(R Z2673 u20 20),Z6788,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3868⟩,⟨⟨Z708,(R Z5120 u106 106),Z708,Z708⟩,⟨Z1885,Z5730,Z1885,Z1885⟩,⟨(R u127 Z3062 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4480,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1086,(R Z5369 u86 86),Z1086,Z1086⟩,⟨Z2247,Z6066,Z2247,Z2247⟩,⟨Z3491,(R (R (R Z7292 u82 82) u118 118) u122 122),Z3491,Z3491⟩⟩,⟨⟨(R Z294 u86 86),Z4704,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u28 Z1350 28),Z5504,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u49 Z2518 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3710,(R Z7758 u122 122),Z3710,Z3710⟩⟩,⟨⟨Z512,Z4870,Z512,Z512⟩,⟨Z1736,Z5621,Z1736,Z1736⟩,⟨(R Z2778 u62 62),(R Z6860 u116 116),(R Z2778 u62 62),(R Z2778 u62 62)⟩,Z3996⟩,⟨⟨(R u15 Z741 15),Z5144,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1934,Z5755,Z1934,Z1934⟩,⟨(R u63 Z3137 63),(R (R Z7052 u82 82) u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4280 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4524,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1171,(R Z5395 u86 86),Z1171,Z1171⟩,⟨Z2273,(R Z6182 u82 82),Z2273,Z2273⟩,⟨Z3539,Z7383,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z341 79),Z4765,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5533,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u113 Z2538 113),Z6713,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3762,(R (R Z7794 u116 116) u118 118),Z3762,Z3762⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5076 u86 86),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1789,Z5663,Z1789,Z1789⟩,⟨Z2859,(R (R Z6894 u40 40) u104 104),Z2859,Z2859⟩,Z4032⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z5175 u106 106),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2029,Z5792,Z2029,Z2029⟩,⟨(R u63 Z3269 63),(R Z7135 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4320⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4576,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1256,Z5427,Z1256,Z1256⟩,⟨(R u110 Z2376 110),Z6318,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3615,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u88 Z393 88),(R Z4806 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5556,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u49 Z2598 49),Z6743,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3817,(R (R (R (R Z7832 u40 40) u104 104) u118 118) u122 122),Z3817,Z3817⟩⟩,⟨⟨(R u79 Z660 79),(R Z5095 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1832,(R Z5710 u106 106),Z1832,Z1832⟩,⟨(R (R Z2961 u122 122) u125 125),(R (R Z6939 u40 40) u104 104),(R (R Z2961 u122 122) u125 125),(R (R Z2961 u122 122) u125 125)⟩,Z4142⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5320 u86 86) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2138,(R Z5839 u106 106),Z2138,Z2138⟩,⟨Z3351,(R Z7164 u116 116),Z3351,Z3351⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4378,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z888 u20 20),(R Z5328 u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2146,(R Z5848 u106 106),Z2146,Z2146⟩,⟨Z3373,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z213 1),Z4600,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1264,(R Z5436 u106 106),Z1264,Z1264⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z6346 u122 122),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3620,(R (R Z7590 u40 40) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z415 1),Z4816,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5568 u106 106),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u113 Z2635 113),(R Z6754 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3831,(R (R (R Z7852 u116 116) u118 118) u122 122),Z3831,Z3831⟩⟩,⟨⟨(R Z693 u46 46),Z5104,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1846,Z5715,Z1846,Z1846⟩,⟨(R Z2988 u62 62),(R (R Z6964 u40 40) u104 104),(R Z2988 u62 62),(R Z2988 u62 62)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4432,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R Z5350 u86 86),Z1044,Z1044⟩,⟨Z2229,(R (R Z6003 u40 40) u104 104),Z2229,Z2229⟩,⟨Z3454,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z264,(R Z4660 u106 106),Z264,Z264⟩,⟨Z1298,(R Z5466 u106 106),Z1298,Z1298⟩,⟨(R (R Z2476 u40 40) u46 46),(R (R Z6574 u40 40) u104 104),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3682,(R (R Z7734 u40 40) u104 104),Z3682,Z3682⟩⟩,⟨⟨(R u12 Z475 12),Z4849,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5602,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3884⟩,⟨⟨(R u110 (R u94 Z713 94) 110),Z5129,(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨Z1896,Z5739,Z1896,Z1896⟩,⟨(R u28 Z3086 28),(R Z7025 u118 118),(R u28 Z3086 28),(R u28 Z3086 28)⟩,(R Z4259 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4496,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R Z5378 u86 86),Z1129,Z1129⟩,⟨(R u12 Z2252 12),(R Z6094 u118 118),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3500,(R (R Z7325 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z299 u86 86),Z4724,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1389 u92 92),(R Z5514 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2527 113),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3722,(R (R Z7767 u116 116) u122 122),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z524 15),(R Z4885 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1757,(R Z5635 u106 106),Z1757,Z1757⟩,⟨(R u63 Z2826 63),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4006⟩,⟨⟨(R u79 Z747 79),Z5153,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u110 Z1968 110),Z5766,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u63 Z3234 63),Z7069,(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4292 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4538,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1217 88),(R Z5404 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R (R Z6207 u40 40) u82 82) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3555,(R (R Z7416 u40 40) u104 104),Z3555,Z3555⟩⟩,⟨⟨Z353,(R Z4789 u86 86),Z353,Z353⟩,⟨Z1466,Z5538,Z1466,Z1466⟩,⟨(R u49 Z2544 49),Z6721,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3771,(R (R (R Z7802 u40 40) u104 104) u122 122),Z3771,Z3771⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5081 u86 86) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1813,(R Z5673 u106 106),Z1813,Z1813⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6902 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z4042⟩,⟨⟨(R u15 Z768 15),Z5183,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2099,(R Z5800 u106 106),Z2099,Z2099⟩,⟨(R u63 Z3274 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4392,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R Z5334 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2156,(R (R Z5927 u40 40) u104 104),Z2156,Z2156⟩,⟨Z3392,(R Z7197 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z227 65),Z4612,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1273,Z5446,Z1273,Z1273⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R Z6422 u40 40) u104 104),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3637,(R (R Z7598 u40 40) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z440 65),Z4821,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5579,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2658,(R (R Z6762 u82 82) u118 118),Z2658,Z2658⟩,Z3847⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z5109,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5720,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z3018,(R Z6998 u116 116),Z3018,Z3018⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4448,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1070 u86 86),(R Z5360 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2238,(R Z6022 u118 118),Z2238,Z2238⟩,⟨Z3460,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z270,Z4680,Z270,Z270⟩,⟨Z1308,Z5477,Z1308,Z1308⟩,⟨(R u110 Z2493 110),(R Z6590 u116 116),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3688,Z7742,Z3688,Z3688⟩⟩,⟨⟨Z502,Z4854,Z502,Z502⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5606,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2756,(R Z6847 u122 122),Z2756,Z2756⟩,Z3954⟩,⟨⟨(R u110 (R u94 Z717 94) 110),Z5136,(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨Z1919,Z5744,Z1919,Z1919⟩,⟨Z3092,(R Z7030 u122 122),Z3092,Z3092⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨Z88,Z4504,Z88,Z88⟩,⟨(R Z1154 u24 24),(R Z5384 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2256,Z6138,Z2256,Z2256⟩,⟨Z3519,(R (R Z7363 u40 40) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z314 15),Z4755,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u28 Z1395 28),Z5521,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u113 Z2531 113),(R (R (R Z6651 u40 40) u104 104) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3739,(R (R Z7777 u40 40) u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z555 79),Z4892,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1762 u106 106),Z5650,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2841 127),(R Z6876 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4018⟩,⟨⟨(R u79 Z754 79),(R Z5158 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2002 u40 40),(R Z5771 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3247 63),(R Z7080 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4300 u86 86)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4546,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5412 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2295,(R (R Z6226 u82 82) u118 118),Z2295,Z2295⟩,⟨Z3589,(R (R Z7446 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4794 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1478 94),(R Z5544 u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2548 49),(R Z6728 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3794,(R (R (R Z7821 u40 40) u104 104) u118 118),Z3794,Z3794⟩⟩,⟨⟨(R u15 Z630 15),(R Z5085 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1818,(R Z5690 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2921 49),(R Z6912 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4127 u86 86)⟩,⟨⟨(R Z810 u76 76),Z5190,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2108,Z5809,Z2108,Z2108⟩,⟨Z3320,(R (R Z7153 u40 40) u104 104),Z3320,Z3320⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4404,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),(R Z5338 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2211,Z5967,Z2211,Z2211⟩,⟨Z3397,(R Z7219 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z238 65),Z4632,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1286,Z5451,Z1286,Z1286⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6442 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3644,(R Z7609 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z449 65),Z4827,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5587,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u20 20),Z6780,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3861⟩,⟨⟨(R u94 Z705 94),Z5113,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5725 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u127 Z3050 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4470,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,(R (R Z5366 u86 86) u106 106),Z1075,Z1075⟩,⟨Z2243,Z6042,Z2243,Z2243⟩,⟨Z3467,(R (R Z7286 u82 82) u122 122),Z3467,Z3467⟩⟩,⟨⟨Z284,Z4696,Z284,Z284⟩,⟨(R u28 Z1343 28),(R Z5490 u106 106),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u49 Z2511 49),(R Z6618 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3704,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3704,Z3704⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4865,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1723,Z5615,Z1723,Z1723⟩,⟨(R Z2775 u62 62),(R Z6854 u118 118),(R Z2775 u62 62),(R Z2775 u62 62)⟩,(R Z3988 u86 86)⟩,⟨⟨(R u15 Z731 15),(R Z5141 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1924,Z5750,Z1924,Z1924⟩,⟨(R (R (R Z3122 u92 92) u116 116) u128 128),(R (R (R Z7046 u40 40) u82 82) u104 104),(R (R (R Z3122 u92 92) u116 116) u128 128),(R (R (R Z3122 u92 92) u116 116) u128 128)⟩,(R Z4274 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4518,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1161 88),(R Z5388 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u12 Z2260 12),(R Z6158 u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3531,(R (R (R Z7380 u40 40) u104 104) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z331 79),Z4760,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5529,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u113 Z2535 113),(R (R Z6702 u116 116) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3759,Z7782,Z3759,Z3759⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5073 u86 86),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1786,Z5659,Z1786,Z1786⟩,⟨(R u127 Z2850 127),(R Z6884 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4026⟩,⟨⟨(R u15 Z760 15),Z5162,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2025 u104 104),Z5783,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3260 127),Z7131,(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4314⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4564 u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1239,Z5421,Z1239,Z1239⟩,⟨(R u110 Z2328 110),Z6298,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3595,(R Z7458 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u88 Z385 88),Z4799,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1527 94),Z5553,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R (R (R Z2593 u82 82) u116 116) u118 118) u122 122),Z6739,(R (R (R (R Z2593 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2593 u82 82) u116 116) u118 118) u122 122)⟩,⟨Z3810,(R (R (R Z7826 u40 40) u104 104) u122 122),Z3810,Z3810⟩⟩,⟨⟨(R u79 Z656 79),Z5091,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1826,Z5705,Z1826,Z1826⟩,⟨(R u113 Z2952 113),Z6917,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4134⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5316 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2131 u106 106),(R Z5819 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3327,Z7158,Z3327,Z3327⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4422,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R Z5344 u86 86),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z2218,Z5990,Z2218,Z2218⟩,⟨Z3434,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z251,Z4640,Z251,Z251⟩,⟨(R u28 Z1291 28),Z5460,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6543 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3654,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u12 Z460 12),Z4836,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5594,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2700,(R Z6790 u116 116),Z2700,Z2700⟩,Z3875⟩,⟨⟨(R u94 Z709 94),Z5123,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1886,(R Z5733 u106 106),Z1886,Z1886⟩,⟨(R u127 Z3063 127),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4482,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R Z5370 u86 86),Z1095,Z1095⟩,⟨Z2248,Z6070,Z2248,Z2248⟩,⟨Z3493,Z7294,Z3493,Z3493⟩⟩,⟨⟨Z295,Z4710,Z295,Z295⟩,⟨Z1381,Z5506,Z1381,Z1381⟩,⟨(R u49 Z2522 49),(R (R Z6634 u40 40) u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3716,(R Z7760 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4871,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1737,Z5623,Z1737,Z1737⟩,⟨(R Z2779 u62 62),(R Z6861 u118 118),(R Z2779 u62 62),(R Z2779 u62 62)⟩,Z3998⟩,⟨⟨(R u79 Z742 79),Z5145,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1943,Z5756,Z1943,Z1943⟩,⟨(R u63 Z3139 63),Z7058,(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4528 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,(R (R Z5398 u86 86) u106 106),Z1181,Z1181⟩,⟨Z2274,(R Z6194 u82 82),Z2274,Z2274⟩,⟨Z3540,(R Z7389 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z343 79),Z4766,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5534,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R u113 Z2540 113),(R Z6714 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3763,(R (R Z7797 u40 40) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u28 (R u12 Z582 12) 28),(R Z5077 u86 86),(R u28 (R u12 Z582 12) 28),(R u28 (R u12 Z582 12) 28)⟩,⟨Z1796,(R Z5665 u106 106),Z1796,Z1796⟩,⟨Z2860,Z6895,Z2860,Z2860⟩,Z4034⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z5176 u106 106),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z2083,(R Z5796 u106 106),Z2083,Z2083⟩,⟨(R u63 Z3270 63),(R Z7136 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4322⟩⟩,⟨⟨⟨Z194,Z4580,Z194,Z194⟩,⟨Z1257,Z5428,Z1257,Z1257⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z6322 u40 40) u104 104),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3616,(R (R (R Z7472 u40 40) u104 104) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u88 Z396 88),Z4811,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5557,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u49 Z2610 49),(R Z6745 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3823,(R Z7836 u122 122),Z3823,Z3823⟩⟩,⟨⟨Z669,Z5098,Z669,Z669⟩,⟨Z1833,Z5711,Z1833,Z1833⟩,⟨Z2968,Z6941,Z2968,Z2968⟩,Z4144⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5322 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2139,(R Z5840 u106 106),Z2139,Z2139⟩,⟨Z3352,(R Z7165 u118 118),Z3352,Z3352⟩,Z4370⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25525 ok25525)
