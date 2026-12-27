import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s35150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 97863514914866) (lf 57349)) (node (lf 6912663591) (lf 6863008529720864587792) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874309) (lf 8855337974269622157364) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 14966128720) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 878301993096364056) (lf 945859281747066940) (lf 10403029131)) (node (lf 133602945179827) (lf 7527082313574408159256) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092016033906830) (lf 113258019799104) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 7305757406889440149516) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 837768497676632116) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 9150404801462079504412) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106505241) (lf 860290892316508172) (lf 48934106505241) (lf 48934106505241)) (node (lf 8658067577) (lf 945859281344233492) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 109962102538312) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685050012) (lf 102258876825644) (lf 12685050012) (lf 12685050012)) (node (lf 942187) (lf 105014769811498) (lf 942187) (lf 942187)) (node (lf 3473719) (lf 1098969576328790054) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335435) (lf 3375481) (lf 7748515317645549535288) (lf 1335435)) (node (lf 58827026571307) (lf 7600959357463881646096) (lf 58827026571307) (lf 58827026571307)) (node (lf 113813212455051) (lf 9150566944242804670516) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657395039200723048) (lf 1099000919389798492) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 81000833945388945089052676) (lf 878300893853155356) (lf 107758045757508) (lf 81000833945388945089052676)) (node (lf 64324987412501) (lf 981868287690801176) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 8855365006862502707272) (lf 5436416017) (lf 5436416017)) (node (lf 136905775554745) (lf 909804095912099852) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182836931263069331460) (lf 107214598045750) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136351858458776) (lf 7896107269240841109532) (lf 136351858458776) (lf 136351858458776)) (node (lf 12765696388745191309338) (lf 122607492284436) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3293443) (lf 134148203872276) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 981902379597906006) (lf 270363) (lf 270363)) (node (lf 581699) (lf 927851479636181036) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 891817741928415288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195205) (lf 828755796904312874) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 1098979471933440056) (lf 2617368583)) (node (lf 3020251149) (lf 927820696397660176) (lf 3020251149) (lf 3020251149)) (node (lf 42336231399437) (lf 900819989354315830) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 7231871351402665394188) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 1116999920441557020) (lf 111057654382666) (lf 3154255887)) (node (lf 1499191) (lf 7896134288639582126104) (lf 1499191) (lf 1499191)) (node (lf 16443482323) (lf 9150512914241415659596) (lf 16443482323) (lf 16443482323)) (node (lf 16846250203) (lf 846767993437601812) (lf 16846250203) (lf 16846250203))) (node (node (lf 7896026202252887867526) (lf 927843788759089210) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260044443) (lf 9150548916650155622428) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956382669815962) (lf 134155384815636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 9002776811174164250662) (lf 3227925) (lf 3227925))) (node (node (lf 1826971) (lf 684626312492679184) (lf 1826971) (lf 1826971)) (node (lf 15369576645) (lf 1117010363385823276) (lf 15369576645) (lf 15369576645)) (node (lf 16040911015) (lf 1004423675799896124) (lf 16040911015) (lf 16040911015)) (node (lf 3408207) (lf 990885382684540970) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10268844165) (lf 927831143100301328) (lf 7453376421863937851452) (lf 10268844165)) (node (lf 8781505959233624260750) (lf 810731499300421656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738445) (lf 1116994970491748410) (lf 14832738445) (lf 14832738445)) (node (lf 136905641205941) (lf 6789203536828359393292) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7600842263877932630150) (lf 117660831105068) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 927827290380140572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12617969311018801217558) (lf 9150666042126304673878) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 14093889000144529899582) (lf 97863514603540) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10537361555) (lf 131952334995520) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 900818886352863276) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 105014501244966) (lf 1827035) (lf 1827035)) (node (lf 3227941) (lf 7231970444888118886438) (lf 3227941) (lf 3227941))) (node (node (lf 270353) (lf 927820693310373904) (lf 270353) (lf 270353)) (node (lf 127008023060679) (lf 6863008549512073887796) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056427) (lf 122608834773062) (lf 2056427) (lf 2056427)) (node (lf 3440987) (lf 7748479285549995622450) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155655) (lf 3408241) (lf 1098976173398753330) (lf 155655)) (node (lf 819750800901554310) (lf 7600878292670588829712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101532535098593321028) (lf 7896125296833490157620) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16175194347) (lf 1004423677276291154) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 918823944382414872) (lf 103361073053756) (lf 13624270987)) (node (lf 133603213598867) (lf 7379517368183718068248) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523155985) (lf 119855089664064) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528440295513) (lf 8117414146134136815628) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161207443) (lf 900818892459933748) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 8855274910680699322396) (lf 4362543129) (lf 4362543129)) (node (lf 8120901657) (lf 1004413776973873164) (lf 8120901657) (lf 8120901657)) (node (lf 8658034801) (lf 1098981670956531732) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230797) (lf 963882483530252364) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 1080966172666970156) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1004411580500721714) (lf 1990885) (lf 1990885)) (node (lf 3473723) (lf 1098969576328855590) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 891813886658396216) (lf 7158066364012550996100)) (node (lf 10994736874783114616842) (lf 9150485859658302554128) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 129206509461643) (lf 900819985864589366) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200673872) (lf 828739301008375820) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 81000834017453136398098436) (lf 107212853215260) (lf 107759119564868) (lf 81000834017453136398098436)) (node (lf 4094074901) (lf 7527172385566955733016) (lf 4094074901) (lf 4094074901)) (node (lf 1728595) (lf 8855401035659521736776) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 945832893065330700) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838675991) (lf 963877534855512118) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 900805695703154716) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439131) (lf 122608834625556) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 120953259130900) (lf 3178765) (lf 3178765))) (node (node (lf 221199) (lf 117660831416406) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 109959484866604) (lf 1630403) (lf 1630403)) (node (lf 860261) (lf 1004418177973239864) (lf 860261) (lf 860261)) (node (lf 3162439) (lf 846770194340085802) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1171591) (lf 878287698908119056) (lf 101162049798200) (lf 1171591)) (node (lf 61026049810471) (lf 9150566924451595370512) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132727140365) (lf 9150548930943806783542) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846315731) (lf 7748380185467472363532) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239495) (lf 98966985670700) (lf 120952453791824) (lf 3154239495)) (node (lf 93696104730989123407757334) (lf 9150548914451132366872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14765670596) (lf 963882478765523020) (lf 14765670596) (lf 14765670596)) (node (lf 68727732084829) (lf 1098969576328445972) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 48932092846101) (lf 1116999922454822970) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150619963546) (lf 9150666010240467468316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869853) (lf 1004400584578973734) (lf 6241869853) (lf 6241869853)) (node (lf 3375385) (lf 7748434242956652068902) (lf 3375385) (lf 3375385))) (node (node (lf 1564815) (lf 9150269686876188377104) (lf 1564815) (lf 1564815)) (node (lf 8412634141899923931268) (lf 119855089664044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720617126) (lf 1004413780731969604) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211601) (lf 93465468403754) (lf 3211601) (lf 3211601)))) (node (node (node (lf 83572548485252) (lf 981891930814890000) (lf 8117459208518689669180) (lf 83572548485252)) (node (lf 16107552912) (lf 900803493190008856) (lf 16107552912) (lf 16107552912)) (node (lf 61028331806795) (lf 1080973869248479296) (lf 61028331806795) (lf 61028331806795)) (node (lf 2023543) (lf 7748434228663000907788) (lf 2023543) (lf 2023543))) (node (node (lf 10035389081661512728588) (lf 10939760684) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1515577) (lf 1116978477548273692) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1117024657305698416) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105567) (lf 891813885987192852) (lf 2105567) (lf 2105567))) (node (node (lf 12550627475) (lf 10939760704) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 981883680853491756) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657805401) (lf 105014501376038) (lf 8657805401) (lf 8657805401)) (node (lf 3424553) (lf 8117414160427787976742) (lf 3424553) (lf 3424553))) (node (node (lf 10805780625) (lf 79173159059472) (lf 10805780625) (lf 10805780625)) (node (lf 7896134315035445444742) (lf 837768495059386420) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943787) (lf 111063492853834) (lf 16040943787) (lf 16040943787)) (node (lf 3375457) (lf 9002857882564526833714) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 846777890384609336) (lf 1204357)) (node (lf 466983) (lf 900799095143661584) (lf 466983) (lf 466983)) (node (lf 50033081294923) (lf 7896134304032744914996) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 120959097602136) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 963877532842246168) (lf 1098981670956892220) (lf 7453250302387237781643)) (node (lf 8929061900174174208146) (lf 9150404799263056248856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7583965263) (lf 7600977402648716738632) (lf 7583965263) (lf 7583965263)) (node (lf 66528305946681) (lf 7453367388276404027404) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 945853788618670227) (lf 927848737702264884) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101717107974297) (lf 918820090991345692) (lf 101717107974297) (lf 101717107974297)) (node (lf 51133398278219) (lf 122604942458892) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969217) (lf 107759119400980) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719763613) (lf 963883583041880142) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 112155286831148) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 105015306551346) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 7231925411090868355114) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 909828285704781880) (lf 4630618117)) (node (lf 129204361715851) (lf 8043699229632225706000) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634004080183119200394) (lf 1116992771199598646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255348851) (lf 76971182817292) (lf 8255348851) (lf 8255348851))) (node (node (lf 112710479126669) (lf 918841536836894748) (lf 108857557385286) (lf 112710479126669)) (node (lf 103916265447603) (lf 8855337958876459368472) (lf 103916265447603) (lf 103916265447603)) (node (lf 12470512453668770955282) (lf 9150566955237920948296) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2056315) (lf 945832894541742092) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 1116999922186387510) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648923) (lf 8855355975473992138780) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 14965932052) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293453) (lf 6789167522324991524902) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 119857707188314) (lf 1319067) (lf 1319067)) (node (lf 11953940561512800755778) (lf 1080976068271767596) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 2007269) (lf 122607895380024) (lf 2007269) (lf 2007269)) (node (lf 3293511) (lf 7305793452179133595690) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 878301992559493136) (lf 1098979471933636664) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 702645107706527768) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980293) (lf 1080966172667019322) (lf 13758980293) (lf 13758980293)) (node (lf 68727597867061) (lf 6936741460621285212172) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956871) (lf 10939269164) (lf 1098999263142838352) (lf 9731956871)) (node (lf 101717107859607) (lf 9150666008041444212760) (lf 101717107859607) (lf 101717107859607)) (node (lf 16376365252) (lf 1080976069077368908) (lf 16376365252) (lf 16376365252)) (node (lf 114852675792889672658288700) (lf 93464394285076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330573028833030774804) (lf 109964249595968) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 35738222026797) (lf 95661806960684) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241755165) (lf 1004406082137194534) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 7305739406784581795878) (lf 3391773) (lf 3391773))) (node (node (lf 2214830105) (lf 7379400270195359711248) (lf 2214830105) (lf 2214830105)) (node (lf 47833655336967) (lf 6715425586424339398702) (lf 47833655336967) (lf 47833655336967)) (node (lf 8121098345) (lf 1004423676336767044) (lf 8121098345) (lf 8121098345)) (node (lf 3293523) (lf 7231952437086679138354) (lf 3293523) (lf 3293523)))) (node (node (node (lf 109961364504710) (lf 89619862355984) (lf 909830484728037436) (lf 109961364504710)) (node (lf 32439284424723) (lf 981868287690637336) (lf 32439284424723) (lf 32439284424723)) (node (lf 43435743043599) (lf 963882476215304256) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986667575) (lf 7231952416195958210572) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956877) (lf 900815593925050414) (lf 9731956877) (lf 9731956877)) (node (lf 4362543159) (lf 7379508363183486566428) (lf 4362543159) (lf 4362543159)) (node (lf 999917328870719638) (lf 14966128703) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056415) (lf 101160975794196) (lf 2056415) (lf 2056415))) (node (node (lf 14698373275) (lf 927851487487967304) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 837769590141796396) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585337443753328720) (lf 860290894329774122) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3359023) (lf 882796792335859750) (lf 3359023) (lf 3359023))) (node (node (lf 1466531) (lf 7379508356586416799760) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 963869282075672628) (lf 1646665) (lf 1646665)) (node (lf 16175161549) (lf 1004423676739420234) (lf 16175161549) (lf 16175161549)) (node (lf 3490145) (lf 882803390479368242) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 9002857885863061717048) (lf 1204359)) (node (lf 162734700691494) (lf 981863889644290064) (lf 162734700691494) (lf 162734700691494)) (node (lf 99740291179273090748661770) (lf 8043744285419708792884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040714415) (lf 134153237332056) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143965709) (lf 1116999920173121560) (lf 909834882237677636) (lf 42333143965709)) (node (lf 31339638579221) (lf 900803493190172696) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418185) (lf 9150503904843137646664) (lf 62127843418185) (lf 62127843418185)) (node (lf 113643749955258445950812216) (lf 8117450174931155845132) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182728842672787832836) (lf 1116999922052169780) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717040857240) (lf 1116978477548437532) (lf 101717040857240) (lf 101717040857240)) (node (lf 67626072694859) (lf 1099000914021089292) (lf 67626072694859) (lf 67626072694859)) (node (lf 3162371) (lf 1098989367538040852) (lf 3162371) (lf 3162371))) (node (node (lf 990895282853224602) (lf 1117005968225271886) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 11806492703664705601568) (lf 131948912050220) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925315) (lf 1098983324385181746) (lf 1925315) (lf 1925315)) (node (lf 3506497) (lf 7231952432688632627242) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155205) (lf 3539325) (lf 945857082321141816) (lf 1155205)) (node (lf 1053937981793255562) (lf 7896134284241535614992) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388921925) (lf 7896107283534492270646) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255332403) (lf 6272640659568023879692) (lf 8255332403) (lf 8255332403))) (node (node (lf 918820095555379338) (lf 981874339434151964) (lf 990900776652734534) (lf 918820095555379338)) (node (lf 103366442524850) (lf 7896125281440327368728) (lf 103366442524850) (lf 103366442524850)) (node (lf 16309248211) (lf 1117002667073142856) (lf 16309248211) (lf 16309248211)) (node (lf 8255332443) (lf 1098955282677825548) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642899) (lf 107214866481210) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 8043708243428550230044) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675210) (lf 122610311200788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457297) (lf 765703201487142950) (lf 3457297) (lf 3457297))) (node (node (lf 1826977) (lf 136350381604984) (lf 1826977) (lf 1826977)) (node (lf 11953940561512599404548) (lf 1080977167783411756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 1004413780195098684) (lf 7047274567) (lf 7047274567)) (node (lf 3195211) (lf 891806191687614506) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 107212047908880) (lf 7748515319844572790844) (lf 13356032135)) (node (lf 11745419407) (lf 8043483061248158040088) (lf 11745419407) (lf 11745419407)) (node (lf 13758980237) (lf 918836586887086138) (lf 13758980237) (lf 13758980237)) (node (lf 16712114419) (lf 7748398199865981878284) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706443) (lf 112161125400620) (lf 120953259130968) (lf 13892706443)) (node (lf 135801968418983) (lf 819740897712635932) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587159) (lf 9150666037728258162766) (lf 48934106587159) (lf 48934106587159)) (node (lf 1056879) (lf 891810587452260372) (lf 1056879) (lf 1056879))) (node (node (lf 1269787) (lf 113262784528448) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 95665833492524) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853149) (lf 105014501179430) (lf 14832853149) (lf 14832853149)) (node (lf 3408159) (lf 828753596807315494) (lf 3408159) (lf 3408159))) (node (node (lf 2214797329) (lf 819734300642869264) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821732469624815622) (lf 95665833639982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 1004413780866187334) (lf 1925227) (lf 1925227)) (node (lf 3277145) (lf 828760193877082162) (lf 3277145) (lf 3277145)))) (node (node (node (lf 5033271307) (lf 107212584615960) (lf 103359999246396) (lf 5033271307)) (node (lf 11289920815357093109778) (lf 783709902341521432) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1071978770998051014) (lf 963883575726948416) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130743) (lf 8117396131735627300876) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 1080971124630487086) (lf 10805715085) (lf 10805715085)) (node (lf 8120639543) (lf 9150395794262824747036) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 1004393985764278284) (lf 5973401673) (lf 5973401673)) (node (lf 2023615) (lf 882808885621522452) (lf 2023615) (lf 2023615))) (node (node (lf 18143888187405) (lf 981894683016511560) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685099188) (lf 927841584031383596) (lf 12685099188) (lf 12685099188)) (node (lf 1585337443484827680) (lf 105014769614890) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3162419) (lf 891803992664358950) (lf 3162419) (lf 3162419))) (node (node (lf 1315106070263595012) (lf 8043591143241168617488) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 48933703852103) (lf 98964368523316) (lf 48933703852103) (lf 48933703852103)) (node (lf 131957100675276) (lf 12818514000) (lf 131957100675276) (lf 131957100675276)) (node (lf 3195235) (lf 97863514849330) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90117) (lf 3260777) (lf 1098976173398622258) (lf 90117)) (node (lf 56628540137479) (lf 819734301314039824) (lf 56628540137479) (lf 56628540137479)) (node (lf 57730333745221) (lf 9150485879449511854132) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584211023) (lf 134155384815696) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 107212584779800) (lf 8117513251714218213436) (lf 11476770955)) (node (lf 102816485367955) (lf 7896017195049270280216) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523156041) (lf 1117010363385823296) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577650871) (lf 846753701128798220) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 878304193998700596) (lf 5570207763) (lf 5570207763)) (node (lf 3825639449) (lf 837755296893321244) (lf 3825639449) (lf 3825639449)) (node (lf 66526426882073) (lf 1004406080392364044) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658067569) (lf 103359999082516) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280084) (lf 109964250021960) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564735) (lf 900822184887795756) (lf 1564735) (lf 1564735)) (node (lf 13060808272824844976194) (lf 122606955855914) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3506487) (lf 945847188192903206) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597579) (lf 3424633) (lf 882806687940509752) (lf 1597579)) (node (lf 32438613270539) (lf 7896107262643771342864) (lf 32438613270539) (lf 32438613270539)) (node (lf 129207314784459) (lf 981883683135504436) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657386792662138960) (lf 134155384815720) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 81000834017446539126980612) (lf 819744752848519196) (lf 990899676335702084) (lf 81000834017446539126980612)) (node (lf 4094107701) (lf 1080947480969347096) (lf 4094107701) (lf 4094107701)) (node (lf 62127843385361) (lf 9150512912042392404040) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303956283577) (lf 909804096448970764) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237015) (lf 900819991971561526) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8043681221830785957916) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 122607894986772) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3318163) (lf 120952453791764) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 1080981571400237142) (lf 270359) (lf 270359)) (node (lf 614467) (lf 963880277192015916) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1004411580903374904) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 9002839863767970807850) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 945857082723811384) (lf 4764852231)) (node (lf 33538124898317) (lf 8043744265628499492880) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458688525) (lf 8043699250522946633782) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662515) (lf 7305658327697637818380) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 89620667662364) (lf 1098989367538155594) (lf 5301739535)) (node (lf 31339772796967) (lf 8855364980474223640600) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443400389) (lf 927853681746493516) (lf 16443400389) (lf 16443400389)) (node (lf 16846250171) (lf 882796790993436692) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253401) (lf 963877535123947578) (lf 1253401) (lf 1253401)) (node (lf 7010609527555859234970) (lf 8855419025868775440412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 860280998456541222) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 6789203551122010554406) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 7379382255796850196496) (lf 1237135) (lf 1237135)) (node (lf 13490495621) (lf 117656066375724) (lf 13490495621) (lf 13490495621)) (node (lf 16577781959) (lf 105015977771068) (lf 16577781959) (lf 16577781959)) (node (lf 3440975) (lf 93465468338218) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13490069637) (lf 927848735286345744) (lf 891816085681651772) (lf 13490069637)) (node (lf 16174669969) (lf 819738698689380376) (lf 16174669969) (lf 16174669969)) (node (lf 990904631520952460) (lf 918844280247222336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712114357) (lf 6936777489418304241676) (lf 16712114357) (lf 16712114357))) (node (node (lf 1187857) (lf 119857706909740) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 963856087935975452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713788950) (lf 1117010363654537302) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2105595) (lf 1098976173398310932) (lf 2105595) (lf 2105595))) (node (node (lf 10537361547) (lf 131954482479168) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977645) (lf 918833285130780716) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827031) (lf 122606687289382) (lf 1827031) (lf 1827031)) (node (lf 3260709) (lf 846767994779959334) (lf 3260709) (lf 3260709))) (node (node (lf 532513) (lf 963849490866208784) (lf 532513) (lf 532513)) (node (lf 118210990497927) (lf 819754092523339828) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925323) (lf 1004423676470984774) (lf 1925323) (lf 1925323)) (node (lf 3490139) (lf 846774592386596914) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 9518817189505810874372) (lf 3441009) (lf 7231970454783723536440) (lf 9518817189505810874372)) (node (lf 1035927981531652258) (lf 9150404794865009737744) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490512069) (lf 8043699249423435006004) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 122609640210514) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 918841536568459288) (lf 1098981670956761148) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 7527091320773662916632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465225) (lf 1117024657037197376) (lf 5436465225) (lf 5436465225)) (node (lf 70926621122649) (lf 846753702739410956) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12013756563) (lf 900827139937992756) (lf 12013756563) (lf 12013756563)) (node (lf 8120705081) (lf 9150422815860589019164) (lf 8120705081) (lf 8120705081)) (node (lf 66526426767385) (lf 122604942393356) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056889) (lf 891820483057057812) (lf 1056889) (lf 1056889))) (node (node (lf 121508719730843) (lf 981896882039767116) (lf 121508719730843) (lf 121508719730843)) (node (lf 516143) (lf 1116994970222805036) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1004413779524010034) (lf 1876163) (lf 1876163)) (node (lf 3506491) (lf 990883184466690086) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3539321) (lf 891813887195267128) (lf 1089541)) (node (lf 10994736881380184383498) (lf 900799098633388048) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 129207314768011) (lf 918834384642506806) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974511) (lf 846753699786293260) (lf 1974511) (lf 1974511))) (node (node (lf 112709673787531) (lf 900809546141335580) (lf 1098986069003272260) (lf 112709673787531)) (node (lf 7852236853) (lf 7600959361861928157208) (lf 7852236853) (lf 7852236853)) (node (lf 63228026216531) (lf 9150548940839411433544) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905708437688) (lf 76971720179724) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3691175955) (lf 981884785264377910) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 7600977378459460927516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 111063492804628) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195149) (lf 1098999263142838292) (lf 3195149) (lf 3195149))) (node (node (lf 188431) (lf 1080983770423492698) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 927853678659469356) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 105015709204536) (lf 7852564549) (lf 7852564549)) (node (lf 3211591) (lf 8117414162626811232298) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1237127) (lf 89619861700624) (lf 1098979471933505592) (lf 1237127)) (node (lf 11142112669538808283150) (lf 981863891926204432) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132458639373) (lf 900822184887844922) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315699) (lf 747674509863337996) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 107214463729708) (lf 6980042832) (lf 5301723143)) (node (lf 101717107957927) (lf 963853891463200792) (lf 101717107957927) (lf 101717107957927)) (node (lf 16376365266) (lf 8855419052257054507084) (lf 16376365266) (lf 16376365266)) (node (lf 68727329235005) (lf 801734195516096532) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84628054252200188107210772) (lf 102265521143866) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227823600260169882) (lf 1080949680798302236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 860288695038050342) (lf 68725718605901) (lf 68725718605901)) (node (lf 3408153) (lf 9002812839971183280166) (lf 3408153) (lf 3408153))) (node (node (lf 1826959) (lf 702640709660016656) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 1117024657037197356) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 122608700489796) (lf 8121032807) (lf 8121032807)) (node (lf 3244369) (lf 1098971775352111146) (lf 3244369) (lf 3244369)))) (node (node (node (lf 900803498022584452) (lf 1080971122617221136) (lf 891816087292264508) (lf 900803498022584452)) (node (lf 1966224) (lf 918817891967926296) (lf 1966224) (lf 1966224)) (node (lf 44535523139599) (lf 1117002666804314176) (lf 44535523139599) (lf 44535523139599)) (node (lf 8121147507) (lf 801717706465624076) (lf 8121147507) (lf 8121147507))) (node (node (lf 1225023081257508878) (lf 837765199141748782) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 35737953558581) (lf 85770228826140) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 122606687084582) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105535) (lf 909828284765110292) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 8322048064) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311917) (lf 1080962874132037676) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241853473) (lf 122606687420454) (lf 6241853473) (lf 6241853473)) (node (lf 3457321) (lf 846767996390572070) (lf 3457321) (lf 3457321))) (node (node (lf 88521156264080) (lf 6715398548333900709904) (lf 88521156264080) (lf 88521156264080)) (node (lf 8486430125394151096454) (lf 900818886352961588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 122609103142986) (lf 16846250187) (lf 16846250187)) (node (lf 3408225) (lf 7305793456577180106802) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 846777890921480248) (lf 1335429)) (node (lf 860199) (lf 918813493921579024) (lf 860199) (lf 860199)) (node (lf 58829979639883) (lf 8043708256622689763380) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 122610311200856) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 981891931351760920) (lf 891820483728162884) (lf 1155085)) (node (lf 8929061901273685835922) (lf 837753097870065688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465169) (lf 7896125307828606435400) (lf 5436465169) (lf 5436465169)) (node (lf 70926621024345) (lf 882782498147827724) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 15944596496403) (lf 963877534721294388) (lf 15944596496403) (lf 15944596496403)) (node (lf 136901614297269) (lf 963856087936139292) (lf 136901614297269) (lf 136901614297269)) (node (lf 67626206978131) (lf 1004423672578670604) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056833) (lf 1098986069003108372) (lf 1056833) (lf 1056833))) (node (node (lf 121508719730829) (lf 981897979403911246) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806208975238779568160) (lf 113254932676652) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 122607492595762) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 7748434245155675324458) (lf 3408193) (lf 3408193)))) (node (node (node (lf 172037) (lf 3391869) (lf 8117477220718175928376) (lf 172037)) (node (lf 129205167022219) (lf 8855355968876922372112) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634058123378647646346) (lf 100063880151094) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 945832893064839180) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479093893) (lf 927831143905607708) (lf 108858631127110) (lf 112710479093893)) (node (lf 134702591025331) (lf 9150485864056349065240) (lf 134702591025331) (lf 134702591025331)) (node (lf 14698602707) (lf 981894678251782216) (lf 14698602707) (lf 14698602707)) (node (lf 8389615731) (lf 990868890010189836) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282175639) (lf 100066497888310) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393267) (lf 9150503880653881835548) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 122609640030228) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 6936741474914936373286) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 119859854671962) (lf 1319063) (lf 1319063)) (node (lf 11953832472922519257092) (lf 1117004865827602476) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876165) (lf 1099000916973879352) (lf 1876165) (lf 1876165)) (node (lf 3457353) (lf 882798990822244394) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355835527) (lf 837759150552727568) (lf 7305793462074738245692) (lf 13355835527)) (node (lf 11745452199) (lf 702645109048705048) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 1116994970222854202) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724918087124272316468) (lf 7231889365801174908940) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745239183) (lf 13086752812) (lf 134148204068944) (lf 11745239183)) (node (lf 135802102669479) (lf 1116976278794076184) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1117004866096398412) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227422780) (lf 1098971775351734292) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12416393367) (lf 112161125400640) (lf 12416393367) (lf 12416393367)) (node (lf 35738222026781) (lf 900815587817930796) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369885) (lf 1004410480183771174) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 7453313359374526644262) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 7526974222785304559632) (lf 2214830097) (lf 2214830097)) (node (lf 56630687948871) (lf 9150395804158429397038) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584161865) (lf 107764958167108) (lf 7584161865) (lf 7584161865)) (node (lf 3359063) (lf 7305739413381651562546) (lf 3359063) (lf 3359063)))) (node (node (node (lf 109961364504708) (lf 107212048400400) (lf 8117477222917199183932) (lf 109961364504708)) (node (lf 63225878470707) (lf 1080947480969183256) (lf 63225878470707) (lf 63225878470707)) (node (lf 12322920481182758551566) (lf 981896874993221696) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16712130803) (lf 7453313345080875483148) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187983) (lf 900827139535339566) (lf 1187983) (lf 1187983)) (node (lf 35737953558553) (lf 7527082315773431414812) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951382) (lf 134155384815679) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056383) (lf 990893079265738772) (lf 2056383) (lf 2056383))) (node (node (lf 8043618171440365453450) (lf 963880282359513160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 100059853537324) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585317652275527712) (lf 1004410480452206634) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3408175) (lf 8117450189224807006246) (lf 3408175) (lf 3408175))) (node (node (lf 434221) (lf 7527082309176361648144) (lf 434221) (lf 434221)) (node (lf 44535120453701) (lf 981883680853590068) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175112397) (lf 122609103339594) (lf 16175112397) (lf 16175112397)) (node (lf 3514795) (lf 7453376416366379712562) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 7305793459875714990136) (lf 1335431)) (node (lf 1400875) (lf 1116971880478670864) (lf 1400875) (lf 1400875)) (node (lf 99740291233316286277107722) (lf 9150548929844295155764) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8855513644349823500462) (lf 134155384815704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42334217707533) (lf 107212585271320) (lf 909834882774548548) (lf 42334217707533)) (node (lf 4094074931) (lf 918817891968090136) (lf 4094074931) (lf 4094074931)) (node (lf 7583965261) (lf 918844283468480584) (lf 7583965261) (lf 7583965261)) (node (lf 113643491687329514818043960) (lf 882782499758440460) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10182836931263069331474) (lf 107214464319540) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 136351858475188) (lf 85770228989980) (lf 136351858475188) (lf 136351858475188)) (node (lf 50033349713947) (lf 105014500835348) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 5906235412) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 1117005970372755534) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806492703664705568800) (lf 136347495432236) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925283) (lf 1099000916571226162) (lf 1925283) (lf 1925283)) (node (lf 3522881) (lf 7453313361573549899818) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1613957) (lf 3359103) (lf 101160975990840) (lf 1613957)) (node (lf 1053944578863022218) (lf 8043708236831480463376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132727140427) (lf 8043681236124437119030) (lf 51132727140427) (lf 51132727140427)) (node (lf 7718199347) (lf 6567788564747913576460) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095354028164) (lf 981891931620196380) (lf 1098987168515031110) (lf 918820095354028164)) (node (lf 134152768102578) (lf 8043699234030272217112) (lf 134152768102578) (lf 134152768102578)) (node (lf 14698569875) (lf 7896134317226884448332) (lf 14698569875) (lf 14698569875)) (node (lf 8255135803) (lf 765703198936973332) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 900822190994817082) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 8855364982673246896156) (lf 102816351084699) (lf 102816351084699)) (node (lf 8191345281055680184474) (lf 12818645012) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490065) (lf 7748398214159633039398) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 136352529088632) (lf 1269911) (lf 1269911)) (node (lf 13758963909) (lf 1117005965339246636) (lf 13758963909) (lf 13758963909)) (node (lf 7047274535) (lf 105015977639996) (lf 7047274535) (lf 7047274535)) (node (lf 3293515) (lf 8117477213021594533930) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10268844167) (lf 900809545336029200) (lf 882808886963765308) (lf 10268844167)) (node (lf 16040452263) (lf 9150287705672744402968) (lf 16040452263) (lf 16040452263)) (node (lf 14832738501) (lf 927843786141843514) (lf 14832738501) (lf 14832738501)) (node (lf 136905641320629) (lf 765688908372852748) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222791) (lf 113260637044780) (lf 134148204068952) (lf 11745222791)) (node (lf 135801968418967) (lf 85766202294300) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 1080977168588996686) (lf 65426915254343) (lf 65426915254343)) (node (lf 1007735) (lf 97861903990804) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 117660831105088) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860085) (lf 819754091852234796) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733389981) (lf 122606687223846) (lf 121510733389981) (lf 121510733389981)) (node (lf 3490079) (lf 8117396146029278461990) (lf 3490079) (lf 3490079))) (node (node (lf 4362346521) (lf 79169132527632) (lf 4362346521) (lf 4362346521)) (node (lf 118211393167559) (lf 7527172397661583638574) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 122608834707526) (lf 8255266891) (lf 8255266891)) (node (lf 3293529) (lf 828760194950823986) (lf 3293529) (lf 3293529)))) (node (node (node (lf 2885804043) (lf 783715955561054232) (lf 990895278289190972) (lf 2885804043)) (node (lf 11289920815357227327506) (lf 9150368770466037219352) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 999912930287337614) (lf 981897974504865856) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880279) (lf 828739304229896204) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319057) (lf 1116999921649516590) (lf 1319057) (lf 1319057)) (node (lf 66524279136281) (lf 810733703155580956) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901719) (lf 1004396184787566604) (lf 8120901719) (lf 8120901719)) (node (lf 1958111) (lf 891816085010481172) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 1080973874818842696) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916332548252) (lf 1080963973643681836) (lf 103916332548252) (lf 103916332548252)) (node (lf 843877) (lf 105014769680426) (lf 843877) (lf 843877)) (node (lf 3309875) (lf 91265371340838) (lf 3309875) (lf 3309875))) (node (node (lf 1368103) (lf 8855247882485865283600) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 7527172400960118521908) (lf 57729796874311) (lf 57729796874311)) (node (lf 16108044492) (lf 14965997648) (lf 16108044492) (lf 16108044492)) (node (lf 3309923) (lf 1098976173398556722) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 990889781536456754) (lf 155653)) (node (lf 100617059360903) (lf 7379517363785671557136) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333810761) (lf 900818889842688052) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584210991) (lf 115461539430482) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 900809545872900120) (lf 945859282820808764) (lf 13624254603)) (node (lf 133603213615283) (lf 9150395792063801491480) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465229) (lf 117656066375744) (lf 5436465229) (lf 5436465229)) (node (lf 9150697582724241866934) (lf 7748479264659274694668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 98966985769012) (lf 5570453523) (lf 5570453523)) (node (lf 8120639541) (lf 7379535384781250838556) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 1004410478438940684) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 990895278289027092) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280076) (lf 927853684363739212) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 918836583665713196) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 1004403883919212594) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 990883183661350950) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3449251) (lf 8117450199120411656248) (lf 1335443)) (node (lf 58827831877675) (lf 8043681215233716191248) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410282221707) (lf 9150666023434607001652) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200723024) (lf 747674506507747340) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 81000834017453136398098442) (lf 837759151358033948) (lf 107759119499332) (lf 81000834017453136398098442)) (node (lf 3825639445) (lf 1116976278525181976) (lf 3825639445) (lf 3825639445)) (node (lf 7583965201) (lf 927851482723237960) (lf 7583965201) (lf 7583965201)) (node (lf 140754200477940) (lf 8117477196528920117260) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1677910035) (lf 900827140072210486) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487979) (lf 8855337961075482624028) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 122608163454996) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326211) (lf 6980042772) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 1117010366271782998) (lf 270351) (lf 270351)) (node (lf 680003) (lf 1080973869248479276) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 909832140437930040) (lf 7852597349) (lf 7852597349)) (node (lf 3293509) (lf 7231970447087142141994) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764917767) (lf 878285499884830736) (lf 945857083797553208) (lf 4764917767)) (node (lf 4094009357) (lf 9150548910053085855760) (lf 4094009357) (lf 4094009357)) (node (lf 51132727140421) (lf 9150503894947532996662) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577880275) (lf 7453232280287582666764) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239499) (lf 107212853706780) (lf 990902975675990090) (lf 3154239499)) (node (lf 65424633258023) (lf 9150512885654113337368) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443482309) (lf 8043744298613848326220) (lf 16443482309) (lf 16443482309)) (node (lf 16846119099) (lf 91264834125844) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945346069) (lf 981886984287633466) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150620029098) (lf 9150566931048665137180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869901) (lf 1004396186532397094) (lf 6241869901) (lf 6241869901)) (node (lf 3293461) (lf 6936777503711955402790) (lf 3293461) (lf 3293461))) (node (node (lf 1564823) (lf 7526956208386795044880) (lf 1564823) (lf 1564823)) (node (lf 15369609413) (lf 1080983764853276716) (lf 15369609413) (lf 15369609413)) (node (lf 16577781927) (lf 122608163815484) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 1098971775352045610) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13490135173) (lf 963877532305375248) (lf 7748524327043827548220) (lf 13490135173)) (node (lf 1425552) (lf 837753097467297816) (lf 1425552) (lf 1425552)) (node (lf 1695823) (lf 927851479636181056) (lf 1695823) (lf 1695823)) (node (lf 16443547829) (lf 7305712370893166362636) (lf 16443547829) (lf 16443547829))) (node (node (lf 1224996691971784716) (lf 136350381572140) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651826838) (lf 981870486713892892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713690646) (lf 1080983765658763354) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2105591) (lf 846777889042399252) (lf 2105591) (lf 2105591))) (node (node (lf 12550643867) (lf 136350381572160) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 927840484519739436) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 990896932522786854) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 7748479278952925855782) (lf 3309861) (lf 3309861))) (node (node (lf 10805813401) (lf 1080943082922672144) (lf 10805813401) (lf 10805813401)) (node (lf 127008023109831) (lf 837768491032854580) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925291) (lf 122608834904134) (lf 1925291) (lf 1925291)) (node (lf 3539291) (lf 8117414167024857743410) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 7305757431078695960632) (lf 1106053)) (node (lf 1035923583015338118) (lf 837748699823554576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490503876) (lf 9150503893848021368884) (lf 13490503876) (lf 13490503876)) (node (lf 16175194319) (lf 1098993770618060882) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 927848735823216664) (lf 990895279094595644) (lf 13624369291)) (node (lf 8929061901273753084066) (lf 7896026202248525037592) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843434569) (lf 131949717749824) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528306077785) (lf 9002857861673805905932) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161240211) (lf 918841538447507508) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 837755300919853084) (lf 66524816023577) (lf 66524816023577)) (node (lf 12691900403601495359512) (lf 1004418175020449804) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8658034753) (lf 945863679390810132) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914654638221) (lf 1117004870861127756) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 102262903357484) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 122607492530226) (lf 1876131) (lf 1876131)) (node (lf 3522875) (lf 1098969576328986662) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 891813888269008952) (lf 1409392645)) (node (lf 10994736881380318601226) (lf 7600977371862391160848) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 8634058124478226456770) (lf 927841584031465526) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105585) (lf 882782497342128140) (lf 2105585) (lf 2105585))) (node (node (lf 112710479093899) (lf 900827138327379996) (lf 990899677141106756) (lf 112710479093899)) (node (lf 64325524299797) (lf 7896107267041817853976) (lf 64325524299797) (lf 64325524299797)) (node (lf 12470404365078690807826) (lf 963880279742267464) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140754200477880) (lf 990868890010124300) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5838921751) (lf 1080971125167358006) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 7896125283639350624284) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 122609103093780) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 134148204068884) (lf 3244301) (lf 3244301))) (node (node (lf 516119) (lf 1117012565295038554) (lf 516119) (lf 516119)) (node (lf 1728707) (lf 963882476215304236) (lf 1728707) (lf 1728707)) (node (lf 958565) (lf 122607895248952) (lf 958565) (lf 958565)) (node (lf 3227975) (lf 846770195413827626) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 783715955024183312) (lf 990893080071340088) (lf 1368199)) (node (lf 11142328850567594852390) (lf 9150666003643397701648) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12249052440094493458444) (lf 918836583665762362) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16309182643) (lf 747674510937079820) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 100066497314860) (lf 134148203937872) (lf 5301985295)) (node (lf 101717107957911) (lf 9150566928849641881624) (lf 101717107957911) (lf 101717107957911)) (node (lf 16376283332) (lf 9150566957436944203852) (lf 16376283332) (lf 16376283332)) (node (lf 14020102025499227619420) (lf 828755793682972692) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10330573028832560988180) (lf 107214866972730) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548349) (lf 1116978477817331740) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 1004403883113906214) (lf 68725718605853) (lf 68725718605853)) (node (lf 3424537) (lf 6936804525309719674918) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627507527822) (lf 6862891436130552741904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834058006599) (lf 131949717749804) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274569) (lf 1004418178778546244) (lf 7047274569) (lf 7047274569)) (node (lf 3162451) (lf 990885383489945642) (lf 3162451) (lf 3162451)))) (node (node (node (lf 109960827551876) (lf 1116982327450206224) (lf 909830484191166524) (lf 109960827551876)) (node (lf 1466419) (lf 927825091356885016) (lf 1466419) (lf 1466419)) (node (lf 61028331806791) (lf 109959484866624) (lf 61028331806791) (lf 61028331806791)) (node (lf 8121147479) (lf 9002812825677532119052) (lf 8121147479) (lf 8121147479))) (node (node (lf 1225023081257508876) (lf 95668450885678) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 3825655861) (lf 6862999529118679597084) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 122607492390962) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056439) (lf 101160438923284) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 13087244352) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 1116991671687872556) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657772625) (lf 1098983323579875366) (lf 8657772625) (lf 8657772625)) (node (lf 3162411) (lf 9002857875967457067046) (lf 3162411) (lf 3162411))) (node (node (lf 1368227) (lf 783705504295010320) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 918833285130879028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250155) (lf 111063492919370) (lf 16846250155) (lf 16846250155)) (node (lf 3440993) (lf 7748515314347014651954) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 8117414170323392626744) (lf 1597573)) (node (lf 7046897703) (lf 927820693310537744) (lf 7046897703) (lf 7046897703)) (node (lf 58829979607051) (lf 8855364995867386429492) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040911055) (lf 12818645080) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957888523) (lf 1080971123154092056) (lf 891820484265033796) (lf 24740957888523)) (node (lf 1482805) (lf 7896044216647034552344) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 8043699260418551283784) (lf 62127843434513) (lf 62127843434513)) (node (lf 66527500640313) (lf 7748515293456293724172) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 29139004497941) (lf 981891933230809140) (lf 29139004497941) (lf 29139004497941)) (node (lf 136901614297241) (lf 981870486714056732) (lf 136901614297241) (lf 136901614297241)) (node (lf 67626206978123) (lf 105012756545548) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018097) (lf 108857557303316) (lf 17249018097) (lf 17249018097))) (node (node (lf 846764701413228684) (lf 981897981551394894) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11806492703664705601592) (lf 117653516058668) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892515) (lf 1004423675128807474) (lf 1892515) (lf 1892515)) (node (lf 3440961) (lf 9002812842170206535722) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 909828286778523704) (lf 4630683653)) (node (lf 837765199679471754) (lf 9150503874056812068880) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634058124478159274122) (lf 7527172402059630149686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 76971719688204) (lf 7852679219) (lf 7852679219))) (node (node (lf 702640716170477700) (lf 927848736091652124) (lf 108858631192646) (lf 702640716170477700)) (node (lf 134702859460787) (lf 900803496679899160) (lf 134702859460787) (lf 134702859460787)) (node (lf 16309215443) (lf 9150666034429723279432) (lf 16309215443) (lf 16309215443)) (node (lf 8389615707) (lf 76972793987084) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429659287) (lf 107214598537270) (lf 14429659287) (lf 14429659287)) (node (lf 103916399583387) (lf 918820094212669468) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855771) (lf 12818513940) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375377) (lf 7305676356389798494246) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 1117024662070427760) (lf 1319055) (lf 1319055)) (node (lf 97926681079912863791333380) (lf 112158508154924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1004410481660166204) (lf 16443547845) (lf 16443547845)) (node (lf 3490121) (lf 882798991359115306) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11208417415) (lf 89619861864464) (lf 7453367414664683094076) (lf 11208417415)) (node (lf 11745452175) (lf 7526974227183351070744) (lf 11745452175) (lf 11745452175)) (node (lf 14832738507) (lf 102262903406650) (lf 14832738507) (lf 14832738507)) (node (lf 13724936101522781798452) (lf 7305676342096147333132) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892722831) (lf 109962102112300) (lf 990907372917162066) (lf 13892722831)) (node (lf 135802102669463) (lf 783712100156801052) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 8855401038958056620110) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025498824769596) (lf 828760191729549332) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12416458905) (lf 112163272884288) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311931) (lf 918829986595848236) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718491165) (lf 1004411579695415334) (lf 68725718491165) (lf 68725718491165)) (node (lf 3522845) (lf 828753596270444582) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 7895909104260166680592) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768226848834) (lf 819750793988456494) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121032777) (lf 122608700686404) (lf 8121032777) (lf 8121032777)) (node (lf 3424599) (lf 828760193340211250) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 878287699444989976) (lf 909830485801779260) (lf 1138699)) (node (lf 11289920815357227335731) (lf 1116976278525018136) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 12322920481182758518798) (lf 1117004865827602496) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16712130791) (lf 828739302619283468) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 927837191689322542) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023607) (lf 7896017197248293535772) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553853078) (lf 122604941901836) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023663) (lf 101162049536020) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 963880284506996808) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 900819985864507436) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585337443753328672) (lf 1004411579963850794) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3457327) (lf 882796793409601574) (lf 3457327) (lf 3457327))) (node (node (lf 368645) (lf 7600869285471334072336) (lf 368645) (lf 368645)) (node (lf 48933166964805) (lf 1080962874132135988) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957100675276) (lf 1099000918181838922) (lf 131957100675276) (lf 131957100675276)) (node (lf 3539297) (lf 7748524321546269409330) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597575) (lf 3342709) (lf 7453367412465659838520) (lf 1597575)) (node (lf 32438747504683) (lf 79173159223312) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 963869284625989684) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 120959097700444) (lf 1974385) (lf 1974385))) (node (node (lf 42334217805837) (lf 89620667007004) (lf 8117477227315245695044) (lf 42334217805837)) (node (lf 3557187605) (lf 927825091357048856) (lf 3557187605) (lf 3557187605)) (node (lf 5436448785) (lf 7896134315027861192776) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445145505848) (lf 891789697939456012) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182836929063844724740) (lf 837769597188259894) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1116994424628740248) (lf 7527172387765978988572) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12765696388745191374922) (lf 122606686879764) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3219847) (lf 120952453726228) (lf 3219847) (lf 3219847))) (node (node (lf 990895282651873420) (lf 113260637421646) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1597507) (lf 8322023468) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 860290895269298232) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 828755795293700138) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 990893079265935416) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 8855364976076177129488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 8855337975369133785142) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577896691) (lf 6789149493632830849036) (lf 16577896691) (lf 16577896691))) (node (node (lf 918820095555379332) (lf 1080953531236483100) (lf 111056580640842) (lf 918820095555379332)) (node (lf 134153036538034) (lf 9150503878454858579992) (lf 134153036538034) (lf 134153036538034)) (node (lf 8929206034056095482002) (lf 8043708269816829296716) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 801731996492808212) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 900827140340645946) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 927827293467426844) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 14966128660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522833) (lf 765703202024013862) (lf 3522833) (lf 3522833))) (node (node (lf 1269903) (lf 6641512492847125954576) (lf 1269903) (lf 1269903)) (node (lf 125907840344261) (lf 113258019799084) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 122608163684412) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 909820590197129258) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13490069639) (lf 900827137522073616) (lf 8117450201319434911804) (lf 13490069639)) (node (lf 16040452239) (lf 702645113075236888) (lf 16040452239) (lf 16040452239)) (node (lf 121509793800333) (lf 9150548933142830039098) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662517) (lf 8117333081340843999244) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892706439) (lf 113262784528428) (lf 13892706439) (lf 13892706439)) (node (lf 135801968320663) (lf 900805692213264412) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 9150566962934502342742) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007679) (lf 945853783786012692) (lf 1007679) (lf 1007679))) (node (node (lf 6107144219) (lf 119857706909760) (lf 6107144219) (lf 6107144219)) (node (lf 33539064438813) (lf 837768490630152236) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832738461) (lf 945860936248999974) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 828753597881057318) (lf 3522847) (lf 3522847))) (node (node (lf 270361) (lf 900799095143497744) (lf 270361) (lf 270361)) (node (lf 127007486189767) (lf 7896107279136445759534) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181262891) (lf 1004418178912763974) (lf 7181262891) (lf 7181262891)) (node (lf 3359067) (lf 9002839868166017318962) (lf 3359067) (lf 3359067)))) (node (node (node (lf 5033517067) (lf 878297595049787416) (lf 103361072988220) (lf 5033517067)) (node (lf 102816619602099) (lf 6715425574329711493144) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770998050958) (lf 1080977167783411776) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880247) (lf 9002839847275296391180) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 95668451377198) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 819740898383806492) (lf 4362543157) (lf 4362543157)) (node (lf 5973401625) (lf 1004400582834143244) (lf 5973401625) (lf 5973401625)) (node (lf 1958079) (lf 909830483788398612) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 1117002669690388552) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685099164) (lf 1116992771199516716) (lf 12685099164) (lf 12685099164)) (node (lf 876645) (lf 122606955724842) (lf 876645) (lf 876645)) (node (lf 3359031) (lf 990883183661285414) (lf 3359031) (lf 3359031))) (node (node (lf 3691372583) (lf 9150395787665754980368) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745223) (lf 7600959377255090946100) (lf 57730333745223) (lf 57730333745223)) (node (lf 15705342156) (lf 122610311200848) (lf 15705342156) (lf 15705342156)) (node (lf 3342691) (lf 945853785262669874) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 9003001997752602951730) (lf 90119)) (node (lf 127005875364007) (lf 7527091316375616405520) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593321030) (lf 7600977391653600460852) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7449731119) (lf 122609640079442) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 900827138058944536) (lf 990895278289256508) (lf 11476787339)) (node (lf 102816619585683) (lf 819738699360550936) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434573) (lf 1117012562409111616) (lf 62127843434573) (lf 62127843434573)) (node (lf 2039929) (lf 846753701665669132) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 107214463828020) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 7527109337371195686940) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973286937) (lf 1004411577950584844) (lf 5973286937) (lf 5973286937)) (node (lf 8658067521) (lf 103361072824340) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386186381) (lf 927853686511222860) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 927843783054671916) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 1004410480989077554) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 91266445148198) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3473785) (lf 882806689014251576) (lf 1597587)) (node (lf 10994520702001000833034) (lf 8855337954478412857360) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 120410416439435) (lf 1116991671956865076) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323209296) (lf 801717702841499660) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 81000834017453136196747268) (lf 89620667170844) (lf 945863679793578052) (lf 81000834017453136196747268)) (node (lf 7852204085) (lf 83571205734424) (lf 7852204085) (lf 7852204085)) (node (lf 101553901283135817486237712) (lf 8043744296414825070664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1153058410315284664) (lf 909804097522712588) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3691192343) (lf 927841589735833654) (lf 3691192343) (lf 3691192343)) (node (lf 33539064422427) (lf 9150485866255372320796) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003542139091) (lf 122608700391444) (lf 138003542139091) (lf 138003542139091)) (node (lf 3482023) (lf 134148203937812) (lf 3482023) (lf 3482023))) (node (node (lf 221207) (lf 1117010368419266646) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 1117002666804314156) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 105015709139000) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 846770193803214890) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 734172510832263184) (lf 990893079266000952) (lf 4765048839)) (node (lf 1433647) (lf 963849493416689680) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 8855364996966898057270) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880243) (lf 747674509326467084) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 95668450738220) (lf 115454627168336) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 8043744270026546003992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134155184259268) (lf 9150548943038434689100) (lf 134155184259268) (lf 134155184259268)) (node (lf 1130536563082215610) (lf 91266444738580) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 48930482233365) (lf 1116994973108994106) (lf 48930482233365) (lf 48930482233365)) (node (lf 9224227824150620029082) (lf 981870488995971100) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369947) (lf 860285396503117862) (lf 8389369947) (lf 8389369947)) (node (lf 3326229) (lf 7305712385186817523750) (lf 3326229) (lf 3326229))) (node (node (lf 1826967) (lf 7895891089861657165840) (lf 1826967) (lf 1826967)) (node (lf 13758931077) (lf 1117012562409111596) (lf 13758931077) (lf 13758931077)) (node (lf 15503777959) (lf 1004411581708681284) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 945849387216158762) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13490135185) (lf 981874338628845584) (lf 891816086218522684) (lf 13490135185)) (node (lf 1966254) (lf 83567179038744) (lf 1966254) (lf 1966254)) (node (lf 44535523139655) (lf 963880277192015936) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117027414004498612) (lf 801717704855011340) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1225023080250851340) (lf 136352529055788) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653868811560468630) (lf 1080949679992438812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 1117012562677792858) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 882806686598234132) (lf 2105583) (lf 2105583))) (node (node (lf 14698127515) (lf 136352529055808) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 963869282075574316) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241853521) (lf 1004423674323501094) (lf 6241853521) (lf 6241853521)) (node (lf 3326245) (lf 846767995316830246) (lf 3326245) (lf 3326245))) (node (node (lf 10805813393) (lf 1116971880478507024) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489772093634) (lf 7379535397975390371892) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 1099000917913403462) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 846774593460338738) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 7453331383668640809016) (lf 1138821)) (node (lf 1035927981061849222) (lf 837748703850086416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 918833288352202804) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 1099000918718709842) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 963859940656201752) (lf 9003002003250161090620) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 8855256894083166552088) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523123217) (lf 136347764326464) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528306077753) (lf 7305793435686459179020) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 927840490224205876) (lf 14161436819) (lf 14161436819)) (node (lf 8120639513) (lf 900805692213428252) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 105012756414476) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 107758045659156) (lf 1056881) (lf 1056881))) (node (node (lf 121506840682637) (lf 112163273277516) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 109955995140140) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 1004418177570586674) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 6789203553321033809962) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106501) (lf 3219847) (lf 909828285167910968) (lf 106501)) (node (lf 102816082649227) (lf 7896125277042280857616) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043708269824413548682) (lf 1080963973643763766) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990771) (lf 891789696731086860) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720901) (lf 918823944650850332) (lf 1098986069003403332) (lf 86321394720901)) (node (lf 7852171285) (lf 8043681219631762702360) (lf 7852171285) (lf 7852171285)) (node (lf 12470512451469747699730) (lf 8855419050058031251528) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140754200461496) (lf 76972793921548) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10268893331) (lf 1116992774085738550) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648939) (lf 8043699236229295472668) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139035) (lf 12818448404) (lf 138003542139035) (lf 138003542139035)) (node (lf 3260685) (lf 6567806593440074252326) (lf 3260685) (lf 3260685))) (node (node (lf 10551816850932691550222) (lf 1117012567442522202) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1613893) (lf 981896874993221676) (lf 1613893) (lf 1613893)) (node (lf 827461) (lf 105015709335608) (lf 827461) (lf 827461)) (node (lf 3260743) (lf 9002857878166480322602) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 878297594512916496) (lf 9003002001051137835064) (lf 1630343)) (node (lf 11142328850567594852366) (lf 1116971880747565072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793849541) (lf 927843783054721082) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 9002758782482003574796) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 102265520603180) (lf 120953259130960) (lf 9731956875)) (node (lf 135802102669491) (lf 981868289972715544) (lf 135802102669491) (lf 135802102669491)) (node (lf 134155184259268) (lf 981896877275037772) (lf 134155184259268) (lf 134155184259268)) (node (lf 14020102025499227619388) (lf 846770192460890132) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10330573028833030774806) (lf 109962102112320) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 35738222026805) (lf 837765192095219756) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389369933) (lf 860290894061338662) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 7231952430489609371686) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 702640711002193936) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 136347764326444) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 122608700555332) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277139) (lf 6936804531906789441586) (lf 3277139) (lf 3277139)))) (node (node (node (lf 109961364422788) (lf 1116999919636250640) (lf 7748542341442337062972) (lf 109961364422788)) (node (lf 32439284441139) (lf 963853888912719896) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556295) (lf 927853678659469376) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147447) (lf 6936804511016068513804) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956877) (lf 107214061174830) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 810733699129049116) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553951430) (lf 122608700391487) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056431) (lf 945857082320945172) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 918844288233209928) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 98964368425004) (lf 33538661785629) (lf 33538661785629)) (node (lf 5973352481) (lf 1099000915765919782) (lf 5973352481) (lf 5973352481)) (node (lf 3309867) (lf 882796791798988838) (lf 3309867) (lf 3309867))) (node (node (lf 1400995) (lf 810727102059282448) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 927840484519837748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 122609103208522) (lf 15772246187) (lf 15772246187)) (node (lf 3473761) (lf 882803389405626418) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 846777891995222072) (lf 1138823)) (node (lf 860217) (lf 963849490866372624) (lf 860217) (lf 860217)) (node (lf 99739700883462732043010058) (lf 9150512901047276126260) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 14966128728) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957921293) (lf 1116982327987077144) (lf 891820485338775620) (lf 24740957921293)) (node (lf 3825639475) (lf 9150422813661565763608) (lf 3825639475) (lf 3825639475)) (node (lf 5436448841) (lf 8855355999663247949896) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445950943320) (lf 882782498684698636) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 83417800140907063963435012) (lf 1116991674574110772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136901614280857) (lf 1080949679992602652) (lf 136901614280857) (lf 136901614280857)) (node (lf 51133398212635) (lf 122604942589964) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249009904) (lf 1098987168514752532) (lf 17249009904) (lf 17249009904))) (node (node (lf 990879889489084556) (lf 1080977173353726030) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96718788228421268288241696) (lf 119852807749676) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 122607492726834) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 6936804527508742930474) (lf 3473729) (lf 3473729)))) (node (node (node (lf 565253) (lf 3506557) (lf 9002920936257845018680) (lf 565253)) (node (lf 1053944579064422562) (lf 918813497142902800) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1679437) (lf 7600959378354602573878) (lf 1679437) (lf 1679437)) (node (lf 7986896979) (lf 1098955282677137420) (lf 7986896979) (lf 7986896979))) (node (node (lf 918813498284261508) (lf 963877533110681628) (lf 1098987168514900038) (lf 918813498284261508)) (node (lf 134702859493557) (lf 7600977376260437671960) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 1080973870054113352) (lf 14430134419) (lf 14430134419)) (node (lf 8389615675) (lf 990868890815528972) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 102265520652346) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 7896134290838605381660) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407790235) (lf 14965997588) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408145) (lf 7453250308979743342630) (lf 3408145) (lf 3408145))) (node (node (lf 1564833) (lf 131954482577520) (lf 1564833) (lf 1564833)) (node (lf 11953940559313576148996) (lf 963883575726948396) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 1004411581171810364) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 882798992432857130) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 79169334018064) (lf 882808886426894396) (lf 13355901063)) (node (lf 16040452267) (lf 7895909108658213191704) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849485) (lf 900822188377571386) (lf 121509793849485) (lf 121509793849485)) (node (lf 13724936103172250566708) (lf 765688907835981836) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11745222795) (lf 109964249595948) (lf 1098993765584666706) (lf 11745222795)) (node (lf 100617327796375) (lf 810733698323677212) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254355) (lf 9150548944137946316878) (lf 65426915254355) (lf 65426915254355)) (node (lf 1056887) (lf 846774590507466772) (lf 1056887) (lf 1056887))) (node (node (lf 101165808427158) (lf 113260637044800) (lf 101165808427158) (lf 101165808427158)) (node (lf 33539064504365) (lf 1116988373152940076) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853197) (lf 1004413778718703654) (lf 14832853197) (lf 14832853197)) (node (lf 3359007) (lf 7748461264554416341030) (lf 3359007) (lf 3359007))) (node (node (lf 270365) (lf 702640715028725776) (lf 270365) (lf 270365)) (node (lf 98531217785703672605851654) (lf 1116988373153087534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820872) (lf 1099000917779185732) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490135) (lf 7748461271151486107698) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2885787659) (lf 89620398571544) (lf 945859281344397372) (lf 2885787659)) (node (lf 11289920813158069854226) (lf 83571205570584) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 113813078204559) (lf 112158508154944) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130775) (lf 828739303156154380) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 981880387217866798) (lf 1187981) (lf 1187981)) (node (lf 3825655833) (lf 8043591149838238384156) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 860278797688422412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023647) (lf 1098979471933243412) (lf 2023647) (lf 2023647))) (node (node (lf 33537051025429) (lf 981894680869027912) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399665309) (lf 918834384642424876) (lf 103916399665309) (lf 103916399665309)) (node (lf 1585337443753263136) (lf 1004413778987139114) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3506479) (lf 9002893904764476096550) (lf 3506479) (lf 3506479))) (node (node (lf 827437) (lf 7896017190651223769104) (lf 827437) (lf 827437)) (node (lf 57729259987013) (lf 1116991671687970868) (lf 57729259987013) (lf 57729259987013)) (node (lf 16108044516) (lf 122609640030288) (lf 16108044516) (lf 16108044516)) (node (lf 3162467) (lf 891810589734125618) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 882806687403638840) (lf 1204363)) (node (lf 25841543503883) (lf 7527172381168909221904) (lf 25841543503883) (lf 25841543503883)) (node (lf 129206509478091) (lf 8855419039062914973748) (lf 129206509478091) (lf 129206509478091)) (node (lf 70926084153425) (lf 122610311299164) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 80999653353768227677749252) (lf 783715955829489692) (lf 909834883848290372) (lf 80999653353768227677749252)) (node (lf 7852171315) (lf 963853888912883736) (lf 7852171315) (lf 7852171315)) (node (lf 7583965257) (lf 8043708267617806041160) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955257345633878072) (lf 891789699013197836) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10182836931262867980292) (lf 100066497396790) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136351858475160) (lf 7600959364060951412764) (lf 136351858475160) (lf 136351858475160)) (node (lf 12765696388745191374874) (lf 122606955347988) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3285391) (lf 6979977236) (lf 3285391) (lf 3285391))) (node (node (lf 990895282853224588) (lf 113262784905294) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 565315) (lf 918844280247222316) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1004410481391730744) (lf 1990819) (lf 1990819)) (node (lf 3178821) (lf 828755795830571050) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3408255) (lf 101162049732664) (lf 1105927)) (node (lf 4094009387) (lf 9150512881256066826256) (lf 4094009387) (lf 4094009387)) (node (lf 51132458688581) (lf 9150485880549023481910) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846332147) (lf 6936723446222775697420) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 1080971123422527516) (lf 990902974870585418) (lf 1171471)) (node (lf 134153036562613) (lf 918817895189413912) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832787653) (lf 8855365009061525962828) (lf 14832787653) (lf 14832787653)) (node (lf 16846315707) (lf 828753594659684372) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 918841538850160698) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 8043744272225569259548) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029609626) (lf 134153237331988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 765703203097755686) (lf 3178773) (lf 3178773))) (node (node (lf 1564827) (lf 6715299469142098378768) (lf 1564827) (lf 1564827)) (node (lf 112713432342661) (lf 1080981565829988396) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 990896933999181884) (lf 16040911047) (lf 16040911047)) (node (lf 3359055) (lf 93464394596394) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13490135175) (lf 918823943845543952) (lf 882808888037507132) (lf 13490135175)) (node (lf 131403384971407) (lf 783709901133545496) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758931085) (lf 9150566947541339553850) (lf 13758931085) (lf 13758931085)) (node (lf 16712114405) (lf 765688909446594572) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892968591) (lf 117658683621420) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 918820090991181852) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419557713788998) (lf 981902374833176662) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974959) (lf 97862440861716) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 119859854393408) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 98960341893164) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510666272924) (lf 1004418176765280294) (lf 121510666272924) (lf 121510666272924)) (node (lf 3178789) (lf 9002839861568947552294) (lf 3178789) (lf 3178789))) (node (node (lf 4362346513) (lf 918813493921415184) (lf 4362346513) (lf 4362346513)) (node (lf 113812943986823) (lf 900815591307804718) (lf 113812943986823) (lf 113812943986823)) (node (lf 1958123) (lf 108864469663814) (lf 1958123) (lf 1958123)) (node (lf 3391835) (lf 846774591849726002) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597722763) (lf 878300893584719896) (lf 1098981670956695612) (lf 9597722763)) (node (lf 100617462112403) (lf 810731500105793560) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998018190) (lf 1117005965339246656) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781975) (lf 7231970430594467725324) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 107214061666350) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542169) (lf 7527091322972686172188) (lf 35737953542169) (lf 35737953542169)) (node (lf 66526426882121) (lf 1004403881369075724) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445859000902036996286) (lf 103359462211604) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569877) (lf 1117002671837872200) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916332548252) (lf 100063880069164) (lf 103916332548252) (lf 103916332548252)) (node (lf 942183) (lf 1004423674591936554) (lf 942183) (lf 942183)) (node (lf 3424567) (lf 91266445082662) (lf 3424567) (lf 3424567))) (node (node (lf 3691307015) (lf 810727106085814288) (lf 3691307015) (lf 3691307015)) (node (lf 48933703852101) (lf 7896107282434980642868) (lf 48933703852101) (lf 48933703852101)) (node (lf 16107995340) (lf 12818645072) (lf 16107995340) (lf 16107995340)) (node (lf 3178857) (lf 990889780731117618) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p35150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ba278c56309e147d630690f48a8315842a0453d8ac214f229dc5610a7514fe2b0853ea1cf0eac87351d5875247528e8c31523a1465e0f79196a253158c894419f83e2067a89bc38f226d47ce3f48576a3e3052c8f7c7ed0e9b20943a6420d8b8e08323acc759035d47b627e8c1aa3d746141db51e98b22199a3b4c8250ed146d609a91b48faf1fcc3eb477f904a1dfa8f3c0510399477e8ef8652a3cb05940ca51e3806a478632983b723bf1e9440d51dd820246aa8edc255010e08e28ecc7451035475e2e286a6a3ab01642e383ee81b7036c06b8028876f0e7c1db51d38b2600748af51d1871e19e409982e2a39f1c4c2ba516589364592544d1cf06122a228e7ca9905ee30a28dbc135236d47360ea835302b6060a8e5c16f019e07323aac79d0ea946be0f191aea393182c30485a0a38f0e3c09982dea38b1fb4411c8251045470e18782f906162a1a8e0c30f0616220a8dfc253046d46f63bc879ea3570e7c01a811d230a0eda548d1ab152146ee1d683a7099946b68d691b996322c2c1a88ae8a36f158c33f83e109e946d62b190f7234219fc27a51b3954a2a5c1a88a74a363259c1848898a35f1c4c2ba915121e146b68ce8b9b06a62e2a1a3c38d068d46ae18482f718612a4654882f1154946a600a801d00d1469e8cf91a0a34b006403451a3852600a4117816d06914686026820ea33f17142e086fea33b0d741b48c5295132a241788a98a3370b94099813b00dd0d261c68348a33305940cd51978bde023c11d422780ee089a8cac6170c261682286c4d50a19464e50f8b1d012e2e7a84ec449088e10f484e51918dda1b8c3564ccb9996151c668518f8e061b428c6c13509e544161d185dd220a462e03e822a8f4b1f9c3d25189a24604723a2c7e70e89461e2d88666a30b1e9c3a3c78f0e8d460e2c785910d8d46062c385890d8d43de2e390f6a2ff1bcc37786ed040e0b9c0e182608e4f1c3c302872687331c141c281e306d60e628bec707072d45ee38784a50aed45e6883875ea2ef18d4080811d04ee45d63bc873ea2e70ea42b2856307dd45c6130808901be10c28b7c07d04511de64168778a2db043c25e42c787120b1a8a6c385229945ae1d4805301be0fba106c1ed00b2096c106442f810a10ba8b4c16702c610ba8b3c5630bfe00a40b081cca2cb12942488a2ca2c71e443b8c83d0ee145863f5910b906a1d4205ed10b0f7d02e605c800f0179457e0f6820ca1ef07b487b515d835203a28adc15d0a4111f62b280df08f945660428432a2af178c2fc515583c645348a9c57722a31e643f8c7f30fe1453e1c482f1229b078c1cd51498d76057c1955141871a1b0c30486fea27f15841c686c50dfd067e326810f051d06760ce81b1033d44ee1508101023d44ce2de804707b11c6e38d90488e47119c81d46af81c609a2355c6af0dca1aaa38fc7d3107a1d2238dd13b0b620ebc268871f0e4640c40428e772076111c38d47238e4644c621c903a8e471c7c8988e7701063e7c2d8904b001e168c89a83b10f4a1c8c3b28ef1006a11848a39013032603dc05e513188821c6a3b6c32306f91c6e2d185b120961c7c2d99023226a0ec43d287230eca450400b91332062453c3cf871b0eda01d400b858d0b0a09042ee8213045244c47ac5133811e3e7c120914887630e7c1d85131848e083238fc5b1209644c438f913aa2630abc778471f8e3e1d9439187a5006e0e7c2d19133076d1c7e38f8437006e44fc2d181f922623e7c1208e770e8700e407b80b68e3f00dc1cf913f0b62412c38f80391cee3bc489787a50e461d948958241229d1c7e01b913f0b62412c2d1858d0b1600a41dc87a30f4a1c7c39187430eca45348a7d1311f3d453601b914901fa090473b80f71de202d4157914b82ea047a8a4d12b1de1451e155823f03f10ee61cf83b8a28b050c08e514383ca055a8a0c5b3006e408a07ac18d01ea02d289fc04d227b084c7ac513b8b66408a898c58d0b0a084c89851398e3e206432a51378d0604fc1715135a26641223dbc7b7105a1e7a899c401207544c67ac8253041944be2d58035077144b6081811ea25716b415781f8a2531a0c09f84f2a24f075c0d785750eae20f43f45125823e448e3b19121900a1d0a88fc7b7105a1ca288ec03d0791446e094866d029e1a7488cc74f0fe620a2039c389024e19bc164869d0efa20f4410407180e600340385117875617bc0478430a22b1b0c1a251138106094c11c511189da1a1223ec61908f9443e2b28619090144362b2847c8f631f9c3d8510b907a201a884c82d0f6d1ea638d87a8a20f20b43b647ab8f561ee2400c13503991f3e38f87ce8e3b1c7440047ab8e3a1eaa882c4190ede1eee39187baa20715dc07691018fde1ce64078738a1ff079c05781968bff04e409e80288bf717fc2c385faa1fb04ec09b8028a1f704c40978028a1f3030407550f780b2083a87ac561083a11f2879c785107a20c2878c38507311c9e3f78727101a1892877c09701c943b617e830505da30c2875c1b30376066a812d0eb204a110481950eb8886112c80e50e9957a13f466350e782c6059c21950e5880a417a871d0e521ce438a86ed0dd05460a5c7ef50e7854e0a5c7f450e585464392871d0e321cb0aac14d8fdca1c73f3c14f9018a1c3129450f50df893a289a86ecfd5053640421d9c39f0765) (ReplayFast.packedGroup 6 0x2002947c707251b43c4945c6d3251320643c95287843a0cb2942d1f5083a037406c853b097600a2941c7d509c91cae38e872aa503078c912527fa42a189293ec1e10a0e49ee2bc91ef029d49e60598196a4ef1d9c3d35275a20215e2939c3970e9e053a938d0fd05c949be0668474a4db1b142a0526b89661502934c12d09c9499e2529224a4cb04cc171526381824986878922901d10a2635f816905120d2a92fc1710a7d49763aa8838a4b7057c35d832ca2cf0d346138bf703c6459c1c09227244a1e642a1854f0a8e1cec6068c2102ce496c4fe83790d8a14fc20e916f182d496e1c08c27069a2fdc0f19167244a151c61081670a9e30342a192578162494e0f38196a2cf309c8b39253181a495c4fe8493182e496c2a38c2123ea037c132525ba4ae27f42498c170942300c9298c0d069a2fdc0f192270f2620643cc87b50702309c382851d08fa099228ec40f083a308435a851d0da212a4327855d0776131a92cc15f0a41495e9298c0d07020de40b280b103ce49562ae8196a4a7309c1a68497093a153c60189fd243348648f65251883a3082927c40f083a45c4610524d82660b92925c04d22bd4926382854f238545768ae8184a48f48a487852458252053a921c70721e149060b3853ea47f171c1f6523d82ca0de291dc15d0a9a48e635a8520a46f1ed441b51ed80ce2a12311c5d30c45459e2fd8c25069a309c381838117ee078c8788797101a459c91285430a8e30840b391eca43b07940cb51ed984e1c0c1bc86c50c4a14fc301921ca2cf0d345fb8c25184e1c0c0f190f10f2a1d3448c8917093e12942488c0313fa305c0f3856501aa019c02e8063150a0c241bc8267071a059423e81cd0842048c8b391ed029d48d62108090a467107423e523182e21b1429f522f87b611fc314c6f509e9188e31486d90c4548b60ea922b8e2243c2914c73b0f31489e38990f0a2c345840c252258e26454c878522381aa47d2910d2150c4d487e4068626a43b107460b521b830a45842bb5219890a126c60b8c2501aa183423f8bf707b647b48d748138f36204a90bc0470e321e7a90ad20b0af11d3e3a78798a387470c2bb5213a3ee01b2908c6b70da5483e3018626a41b15dc905c7f110211cf639e80eaa4131efc39a520782b20732902c60704a1480e3e787a2a4031ad428f51ff90321faa8fec6b50da545f630691f522fa44328fdc167184147e6043808f2219440e0f0849d0136440a8fbc049009607328e5c1670162065a8e1c7eb10321b4a8e0c7210eb546fe0d787fa8e7b1cf440951b58c1a11fa8d8c01700d1469e2d591e0a34702b4014519b87b613d28becc21081e45c635a915aa2df030c07551558e0a453e2a98574a28f086c196513b821e1934148512b83e2468a88dc1ed2369444e1c7919aa20b07b48d350ef875645c2548c503223501ce17d807290870e148aa484183a643ba41fc561239520f603e9104907747048d8483583da46fa419d1c3152120be1c2917c905b17748b74825806644aa40fc5ad228d203e389914e81eb00e407a47f3806a44ea3f3c6750d491f8e0f7911287370e141cd424f8716093a1eac3a107a90f661d083d885930e24164425187160942125c38b049510661d18418849b0e2c1264397870a0e5a1cac38507290e4e1c28392876b0e7c1da479d806a0eca257c3a5095d0f5e1d083d6895b0e9425647578f3a1d5a3cdc79d0f351e363ce878c8e7b1e7439e41af8fe606ba3a9c7f30ea51f1e3f987c68f6b1fcc3f1473b8fe61cea3c7c7f30f691d3e3f9874e80171e3c00547678f1e1d9a399c78f0e651c863f387208fb71f9c3ed47318fce1cc23e8c7e70fa12036407880c8f8b203c3e247b3901e1eca3bac80f0ee91dae407876a8fab20943ea4819906a20ca3efc8350fbd1ef641a87bc8f0f20d43c347f9907a1fe2392c83d0e491f7641e87dc8fa720f43e947bf907a1efa3c2c83d0f091df641e877c900b201440c47d9900a1f623e5c81f0f951cb640f872c8f9320bc3e447f7905a1fda38cc82d0e311f3641687cc8dc3210c37047fd907e1b823fdc8410dc11fe641d86e08b071fe42c147f78fee160a3aec7fd0b051d6e3fd8582835f1d6c0d747578eba06ba392c757035d002e392800a8e431c8400547198e32002a3a8c1d70aee1fac41a875102b6060c41986b70da21fa441e878505420cae1c3832a865b0e1c19644178746105a20dc3a3083512c61d284b0a3b707bc8ed51cf83c6473a8d0c1ed234146362b1918ca2f707848bd514d8e2645328c5c5dd231545a61d59168885f0eac217516d8c9a45b28acc3ab22b144be1cf912ea2930e1c8a45133874244ca88ec3a7223944561c6911484c30e4413044818aca120211ac1ef046908e60f78238846f07bc11b43c9874e0f2229cc5610a7110d61d58434885b0eac216447b8aca11ea23cc56508f111fe2b2847e85c30e3c17042e5871e0b92173c38f05cd0d2e1c6834a868b0e341a24343871a0d0a107c1ed041d082e0f6820a847707bc11d428b83e20a2a147c1f1051d12f61d684bc841307b410443ed87520fb227bc56309ed13d62b184f489e7158c27942df871e0b7a171c38f05c50a4e0f88292851b07c4146429183e20a4211ec1ef04790fbe1d483ee87d70ea41f543e787520f9a1f4c3a907d110c61d5843088670eac21944ef8ac6)) (q (ReplayFast.packedGroup 6 0x3bb41579040a68f3ad40bd8f24a3f7151c35a870503ae4a641b991faa68b02c40f3819aa68705c4362853ca563077425092b081a3033c0688028a683058c0b0933f80c2016c014533d90824cee914839a8657056c35b832aa6731a0417353378e0a151c2bb53358a8a104424290bea53b0784249929ca66707842508578a6630dd410e9294a65f154c0c244e3825219b4271532d8c9e0af2995c5af076d4ca62a38ccca64f142427e8ce2a64b43f4014827f05c5336666c849f0922328a991c49f09162cea990c49116492ab6282850909f613bc5565161a2c215d28e1c1d70aa6470a988c2fb024e19bc164530da61a4c4298fd31d17921524575531d8a8e154c572531ba32e07bc2a0808b02d608ec2cc8028a41f17449075319a6324c6c27d8cb10a8e32e298dcb210aa632b298cc50509f233742a38ce2a61b141c9865317827e13da93dc1dd24f529762a38a5ca62b1ad48e1531383ba053a988d31119561424556531189f613f4559530f83ba4912986c50509f22b22985c66d0d314c2628490e88213043408481cca60f2b4c27d8aca968f153c2a88545168d4c1625984eea6071c2c0ee850924f54c060b2837703294bfe0ed83670e0e0bfc1cb4a3f893a121451f52fd8e0e1ad42a5928ca5f70e340b281cca44b03743069224a5f305941a452f78d6e339a93cc55d24f2493c0144cd9996a122c66c52cf847218449674a4da5ee29342498cd8a5ef12942488a3ea5eb186406f847ea5e7058c91ac0d924694bc61a8821d24b54bbe19692ef21e1489e0f1821d06a21aec0af9227065a4bbe3c38792a5db020c975c5e504714ba68b1824ea5cf078c91352e58d764962971d2e3147e122c51452e38942124c651525f890a127424b8a20984f309c0b8925f06914ab63fc92aca5c3030c0e9849325914b7e88080e8a5bb078407587350e721c943f781450af14b6e01c80b4a5b312cc27952a7a54e05ac14552d789761322953c19f254e0a3296ac5ed04754b4e2a9854f16654a9e325853c8f8b1f143f7528386f20662927c161032d48663c29148a41304fc27a51ff826a13d28fdd1ff0da1470e38291c2a3db0eb41d5853aa34705940cc51678aba06ec098812f243a49e48d1515d835603aa613c42502de14fa3e1d2830f8530960b581cc984348240754c1b8a7e06f48864c17a4ba0612606c6b522b648dc36947518aa61d42601c13523352fde0de853e96db12cc8944a85814627f639987a6922f1c743d0451d984e2db46138a850a3a245c606854f092e486460149178a3a27f460b80d5184a1834886840f122e306c8b38bf703c6489c3cc87b503ce02c48fa819b23f630840ac923893fb245c5428c1b22ce12148f6451d984e27f48ae81b50a3a2fda8aec917183627f48b38bf722ba14765428917184a0784913879310321e643da87050926305c30684a11806127460691f5221a30842a3851ca2bb06f40cc4c25984a45744fe891718362a148b3849b23db30348bec0b10339306e60d8b6d184d306e6138bf7122e150c38381e3251a1ad42ac8c2096db2fdc1b58b6c97a70e349534af9a3ee01a248bc917184d246625484c8922f2be42a991ed122e03dc57c8bf703aa490c3c8877122ce306c2a9836d122e2a147448919182e1244612826317a62db406682412549246657c891717ee075492187990f6a45f460185531836493c48c517d8aa62a1424f848b184a45f460b52d18e9a1e541cd4c1b8a86309c60d91eda3da3032967c5ef22194a162e183eca3db2be45fb836d23da300c48b9219150947b624b8a8498372be45fb81d5184e490c3c988190f321ed4383836d0a86245c54291af183630948be8c170916300c2a183bb0aae30840ae86b50da2147c32784a9099945f606a917c9837150c542849f0922300c60b80d5249e11ec1ed8c1b09fa47b248bcc27122e27f248cc3bb08c5245e57c8bf703aa490c3cc87b50fe20e145428919122e12942508493093a154c8e78c251806305c606917d0c1a493c05f81bd08f20f6c60d83bb259a30842ab92850072118a966c7b502ba1ad40d784d90a3d498e8858184a2bb1294542d15d01ee309c5fb8b6d24c6078c54252cb8266055a92fc239046a17bc92f5263984e2be40eb8af925321fd43cd924317ed49463ea87eca44b0f7c23f515d96da27f46138bf703be1c1c1b5915d0126498c9308bd30186305c23e92250a9e151c9288c0ca2bb2db46138bf713fa077c5428c2716da27f457c809722ba2fda964c0e90e721fbc94c52c78f6a1482962d0f1030a4b0e3a98798a53b030c074515d93fa074c92187990ea61cec1b6929d01d245745e980c30aaa153460b8c0d24663082960d277076d4afe0f3806100524af60b08194a573056c95c52bb82c2058c01452b986c24a4a95bc127029d4ad60e682d704c102f605e8472a56705840cc52b18af247bc0a852af879611d2956c8070c492a163898a84a55719ec37f52a98822181c23952a78d7e0d1c323c6470dfd4a96303824e950b0dac1cc9225150a4a8e3cc87f10af14a8601880a6a1d71b0c1a44a85a2ce150c87591fb0a8e06c40f28c21150a13f460d929f896614f437684f2a3f7459c2a1854723f6066a921c36d24854a7606080e8a5371bd413052998aa61c142bb52978fde1ce487c529582b64a4e35b832ca523179411b48018ac6) (q (ReplayFast.packedGroup 6 0x33fe206806e99f7344468b93e10b4e1ba437b8cf5006a0edc3d387a30e8e1d9c4028cfb1a321a94346821719fe340c157851c9a0733dc67e868d1a1a0a541588657023e340c1ba882499f733d468b86e90dee467434386ad0cc600d49f085a7076e1e8438e85b10f4e1d9c3a385630aca4fbc6818213055233e49d591d5047e341c67d85b90bca175c30e85f6a7df34341098cf9070205d408f8119053a050c67e93ed85960c628ceccf5006a4f842d383b70f4e1d9c3a393ed042e33fc8ce93ef0a39467668680350de2070414a82b70566047c6818347233a4eaa9f6ccf5006a4f842d38d11076e1e9c3a38d0d27e20a549f653f19a2233d468693ed27df461c321829d19f94fb6284811c9a1b158c2b080fd020604046868cfd0c9a12f29f5c3ad22d94fa61608276a7cf341c8ea8cf8a7cb15842b293e38bc610b29f0c5630aca0fc41fb8d0727bf013c1f453dd8e0a1b529edc06704d54c8e362817106914c86383928d8d6a4a3231cc6390d6e09e291fc059247d29769919321163d296652e8a58a7b31c543565175820218d4150811d22ea09e26a5c5091a954f5e2d28bd8a7ab0c8c11d538b80f2110c9c553d38b0212c29e8c32306f544961229124a79f047c397d1210e5d4f362cb823aa7974d0c21a53c98dde14e29e3c2ab048a07e29e2c2ad02f644b29e1c5e50bf94f062f285f8a77f094c9755125855205ec89281f8a77b178c21853bb8d1a175a9dcc5ef08654ede1298238a76b0cbc14853b38596083a9d8c2cb051d4ebe3a3811ca62f1a0c98b53ad809e0fba9d5c03703f1088e082829b04f2088c0fc53a9852a4d8a901d203077138568e08e15080237e28e0c40307fe37fa6e9c0c50426374a112c38d056e0de2111c7790ebd07fe112822303fe08048e052c583aa4b129d3c1050c7612c29d2c38d16ba2d7c1a98ad6a74716c422c93a18bc617f29cfc35516bd4e763cd882aa7371c3434c882b0f360e6a9ccc70d073501ee1b68b8c808301ec020800aa72f1e94897538da71a4e029cac011003e02da9c9c017016d383607e8e0ca71b4e3407b8d14a7230e341c7864305660a329c7c5890b2e17f29c6c213018918be22c862ea28b03dc8a2806aa717144420d538980fa17742338418a70f119c03c8418818b4d4406247ab8f561062706c103071a0e3c9bf82930c8638323d8c14323551d6e3d8875a8457441c115538585f60c345b953838b5216bc6e95381872209929bac58526e3163c2fe53618c3a17ea9afc6630d4d46262cb8666a2b30e3c9b050e980ee028a6b6c38d072217bc047823c8fa31f442574d699aba4c2455c4d658bba10626b0cabd1ab335646224d5d89a613ec8744d5985e60bec63a4cf78b4a0a8467b47cf895e1ebe3e787ae9a9f15145664d4b948a13f44e44d438dd60e3c37c8d429a8f03340d749bf937e0bd44e04d43863e346e18c86630d4933de31a8bd88fa31f443b24bd18de606fc26184c50a7918be2f19158818b031468d4383809e0fb2062d3810706359467b875f0ef21d8c4028bd1052a00cc3b28745023e04749af80c51a8635b2062c0c503aa2f4414a862f0caa194c1b68707061a353c1cb8d4b0f2a0ac43bf8d47262209da6a1c03327022f4414a83831aca33dc3b28745023a047c3af8779018a35840a48d4b056e0acc6a78d4706a609e431d84c11ab933de67b803317a20a549af81f899ef0e349b8936f1a9e350c1208cf703260df21c1c3831ac125ae8c481f88707159c6ac40c597a20a546b485a90706346c019938103f21d943a280c51a9e25ac6b682b71a9604740a48d609867064c1c6837c97b31a34329496b8c5e35a42d48bd1052a0e0c68d803303f21d8c40286530d1a3582062c383071a2e046b485a917a20a541c18d1b006607e43b287452702047c4b58d6d1ad216a45e882950706346c01981f90eca0d84062496b869a35a42d48bd1052a0e0c68d803303f21d8c40287650e8a0e34327862f057a4dfc6ae912d0caa1c861b08b8087074dbc6a1824119ee03261c89374818b1d145e8829500664e0408f811d03a20e341c1838f0722198c647896b18aa30cc5ec931102b6049c3c181af01920314390462f8c6a18bc6a35381820604046ae8d4726ff0e341c7937d821e1934149537b80760f22317c38d071e18bc3198293021e35729bcc76101454dde22f83c8a6e308fc9b8537581ee09929b9cb9b05e62df29b8cd4326df0e341c89290a6db190c146536b86a62fa23b0c72d0ec14da60ca817b26cf2bbc576835515f54d8e1c68378a6b71a3428e53558c7604142574be1829204725e8cbe11a8e4d545e8535983f2194c402876297c34d645e8c38f07224d6c5e8838d17c22d6c10e92911a854d869ae831aa6b74d6c9afc5a91ad14d6e1c7935f0632346c9b0803302864d6c08e91210ec64d8c0fc53658c6a194a9b1c38d0722099407b8cf7048a0de46a75361871a0e3c07e81010516351a9afd35b1a964d7c0e281b702ad4d7e17882f714fd4d7637586f90d494d6e9aa8d4726b30a7468d53578d4a0c6a9aac38d071e0a343218d1b055e35b29a9c31702ad4d461c78391269f013410444e38a06138a9a6c367105d4d2e1c386b70ff12f9e9a58beb06aa2f9a9a5c35b06ce312a930c77d0f21289e0ef92609443289c25284911441289e51384931941191e3258646a693) (ReplayFast.packedGroup 6 0x7bc2f285a700620ee420186870b4217dc3d085b70c3a044e38e85d6812b37bc2b38dea808334f40208a47028a24642b181b90382158404a819727e22cfa04ac7f31baa16bc6d840419b8a291c3f98dd5028a345c01880411232027404a85af04820ee46c1879f27f617942d891090f9a37cc2fe841b0b02118c2608d3d1c16044c2584dc59a7a37143f98dd50b5e051468b8031123204546cb87651c2e1e94a0483b69b8b1fcc6ea85af1a7a37146d8ca470fe637540a28d170062010448c84c11c16385c0819409076e1e7c3e68db09b8b291c2b18561028a06e40e08197167e4fc448c4db189fa12b26cbc5af2755291e0208e17123234f40a48db1028a345c523817b1b8a0adc59cc1750701291e0208de51c3e34f42608e0b02061fcc6ea81451a2e00c459c8a4708820ecc3d387330e8e01e408f80a70142038c7118295008213047058d3d02061fcc6ea81451a2e00c42d79125053a09046e28d971b06190c9da4e239232050c700c011234937963f98dd5028a345c0188b39148e11041d987a70e8e158c2b085111c160eb48b68d971a7a04040be829d023d33c62f18434948f291c6f94b398fe650146ea4145828a385a28dc491195105163f98dd50ac215949f08e1f1bca15742178df327e64f8470f8de50aba38042b28561085e37cc3f98dd5008234f401a84c11c1624646788563167233146648cbb0f3e146c0a24e01a7c2387c02087f309824dc26f2d3e11c3e1584230855e96731fcc6ea94090f3a34f23f9c0411c2e13149ff472d808e16f41eb41458d6a1c1427e81dd0f9a0e940818145095e031c31b87570fea1b84234933680831cb46ea8041086e4f949f98df28e5b380402084370e5a345c21e921e8e5b010421b89190dd2158c37b85610aca10bc6f9843b1c3e12fc70b86a52816382c20889e31bca13543a040419c2e1cb40208dd512321ba437b86a508be1fca396ce230082375468b8e170dee1ba4352940b0e5a37cc48c84510fe7050c2b193088e5b278c6f289190e5a387c25f8e0b09aa1fcc2338e008fe7158c2b287418a12335a396c07913c637941d0803b074e24640a185630ac21444705916d1b2e34f41508101005a05f408f873f0e821c64396803f0142038c03446398ac2159423385111671010602080351a79010671185ab07721e8c40280410c6634f431c82af0ca518e671180410c7234f23f2c1dd0e1615d43f0d1c50d391e3622a93e48c73246431985ab07721e7c3e68103280e12ba020d40b1c4616ac1dc87a3100a1e7c3bc87a7123233c42b185611c160eb48b68d971a7a18d43a385ab073e0a843f981010caa194c0e8815d0c7209e413b854d0a3e0d8409387e10fca1dfc3c687572622010494a540b92321ba42b186f70ac2385c352850909fa3372a03c5031c2d4fc627e8e16a3e304a40ee84fd0e0a47c42ba512f809e45ca4f1c5630aca502a48cc9e31232345c89785b127e2375422f911d0986382c70b84d5280d4fc69f89405a812385a9f8ce17075e44bc48c8d17148e37cc4f185630ac234f401a9371075a45b42608d971c3e040421f879d0f4e1d1c14e811ca6e316c470584c909aa11846f2804f26e245ca89cd1390f4544be71193f11c3e44bc6ea85ab0ac6158469e82af280a0eb48b68d971c2e04048d59409a7ea0fd46f25405a7e2387c266912f897e50247054919a25e50346ea8031148e37cca028e1f088601e41d189e30ac6158448c8e0b075a45b46cb8d3d020205f408c873f22421c643d183b327ea0f446f24919a80a503448c540f862a461aa06c9e30ac615942618e0b1c2e13546f2940b809e102c1f45405a80a13146ea5405a8160a5469e802d280a278c2608e0b1c2e040c26a8de527ea0ecc3d38747023205d40bd83811b89502e69e802d280a278c2608e0b1c2e040c26a811d1bca44849fa87a3076544be9f8912f1c3d4fde22083b8a25f388c2b185611a7a00b4a02940b075a45b425f93f71b2e375408093af225d502e7118d3d280a00b470581032812375489787a70e8e0abc08e540993c6116c2d98e1709aa4deca03c40b1bc950165238df3087a3802a01c0e304c950061dc927727554ffe9f08e1ea7fb165c25e53afa75e1e9a9fdc5610aca023c2f78434a7f3190c1484a47a7ca115452353f78ac615848b68d97054234f29fac5630aca0fc49ef40cb88ea1b642bb40c7818e032c38c53f19c2e4f862b38e00948f291c70052a5a5121b3a946c5630ac24faa8ecc44b07712b3e08086350b5a00cc08e91d90ca9296652c85490aa62b3a538ca710a8e29da90fd3e51be5467606692a49a33158c2b08cc50a8e33224f1d3e11c02487c4f14a47a33a387a4f1cd171a3238049f085630ac2385c2b3856f1c3e15749468a4313c6291c1229321142d4a362b1856509262edc04b8b369a3334642b185610aca380407b8d1700ce016c70b83e91bca0fe46538ba318ce32b42b3856d0ade091494653e19a32158c2b293f127c232ec700848b00ce324a9f0c5630aca4f84700849700ce32729f9c4391c014fc670093ef8ac615949f78a2f090a28e29f7c5630aca124c24e8cbaa7c312147004d0d9a1a0e6a905d20b0c4d487e8ce84611c3d46762b38e169a33158c53785630ac22b1c5658547153e078c1b593209a1b487c3cb4d0783c61c4c35a854706ce4d34681d2890da1)))) (q (q (ReplayFast.packedGroup 6 0xadc6a6439f8b06040c88480350b4e0e7c28b93711aae10e45ec8d450bba01f43fb841b095614449f784611acd2f6601c81c70382020c014823b25b604440ba832f023e0aa46a8457f999a164c2b185651b6216945ec857f23aa278c67d8dd51aa60fc43468db117b2158c2b08583099a00d48b691e1054217325ecc5630ac218cc31a8ddd22da17322bfc58326ee35540268db1225e1de4157857f04121694666858f0b0a145c1298d751bb2371c6ea8bd9103a1d9c6c482411c1645de22f85fc9bb300cc2b08565073e1fdc2ee8dd926e210b4705843704820ee493b8824a25f169440a8583055e45da6c4c8250b0533366c485cd199a4dda5f0c10317c136268978d55009a071c37b826d1b120b8c10753a78ef21fdc13c85d927a936268978d5523423624925517797b237526c4c5830b520a746c482471aaa01341298d7522ee382c9b0c03923c703dc0365177806645da6c4c58300660a742d482471aaa362470582531aea45de120807703f21d7c8838779045216042bf4d89807200cc14e82c11aaa01346ed80f700d2050c6ea840d22ee36c426285671bc5145e2db912f0a2e160a666d12f2755145e2dd85b90a2e16dc6aa829d054a17348f18d4c8ef712f426645cd8ac615949b045178b7216ec28b8dd48b9700ec6e2457f85820b2c6c4810104ed15ee2bd857f0b9a172c8f045178ef64e9c2dc85bb0b6e33342c18517099a278c9d5cd5523c701349d94ccd8ac615841d6916d0b06145e2dc85bb0ef636c4346857b0afe194c40a87790b6e333428b89e31aaa36248d0810127d13336346857b0afe100c8f1477b8b7216ec2bd857f0b6e158c2b0877b1bba0eb48b684c30c82333428b84bd006a100c07e8019076e45cc3cf8d551b121de49f3477ba74e16e42dd857b0afe16dc9d593f127e6160c081803313c635548d082c10596362413b93e10ef61d1459c811ea7e74eac9d385b90b7615fc2db89e31aaa468402693b30582362408282770ef61d142c1803302394fc69d593a70b7216ec2bd857f0b6e0acc15b8ccd0066040c9f0811d0e7e1de44f18d551b124f9e9f491a0a7c300cc0a189e3007635546db804d224a4ed603480f71c154eae2bd857f0a2e100c6668103006a46ac1db879f0f9a13f425753a78b7616e49bbc2171a994d866c491d51a9137762b185651abe47546ee5357807201ba6d1c2cb26ad35362b185651b4647546a64e0b8ac615949f34d258c8634926f2c5e50fc5349637486f71c1534866fd8de51bc133ee2b1856527bd310e07b806885870b0c6214a8389f614245414cf599f634122c1c1450082158c2b28cf51a42160c69282131a3a47540268039263b03dc94a4d2da3aa1032692c4c5263a34e2690c3f11a4a349c68fc5b3007a4dda2c1cd411a4215840a28cf50c5e34b41d180410b52333469893a71a4e16cc01e845f1a3e160c38e8d370d1a4d842eb4d1f8ac2051467a862f1a5a17642ee8d1f010608e42fc8263016d4e9e69085610c5e34b41d185a9199a00dc21c83b50f3e1fdc2ec85dd1a3e084c3f18d1ca6e315842b2808508694c7669b85671a6110be2b0856508a610ba690c5630ac218cc31a8d3327d63482672c3fd07ee373a5a5c74f072d1d566728b4a8dc31d5437053098c66194a692d3f507ee34a2672c54919c905160a293fb1a4a090468f521f8c86382e35691869a4b05149f28437005e01042d48d250f4e382c90f4d258ac205142b285e3086a01d49f284370f1a00bc02087330ece029c5238175052a0e0469c81811a494a56206806ca43f05149f284511a4d471608282788e5b119c39651bf877246964fe80a68227044c3d04e238b4e382a70fc3890cde1fe270bc5e50475382e1da8df3880610046fd4d178bba1fda2b5c1e30e260e6c8a891ce84f727f41da4145828a01046968ccd00f215ac6f98d270b4e00c422083f7076a1e7c3d48779221234c423383d70e5a1064004803f1a3a16042ec85dd1a3e094c41a820906460b0413d8d210596345a6f9c0410dd21bdc6f984c51a8234dc352868d097e34f426a8d329be70ff469b456b808234a42b2856323aa084c68e4145812606e40e081451a7234b40cb856b09a133362b185650b7616e468e91d51a5115ae2218d4100821ba437b8d370d4a1a346668e0b1be60eec2b54e0b87fa278c6944df38a922c9a666c5630ac2337466684f9077632c26f2c5610aca0fec2338c9e8ad7152459945698926030c0f0927501d5145e2b185650b7616e46a991d51b8d14562b185610aca328c6588cab08e211bc2b585690a2e145426e84db237d37562b185651ac647546f04dc5809a01ba6d8c5630aca35bc8ea8de69b07278c6f14d3d8ac615842b28cdd1956335c1dd8411198d24662f285f6828b024c02081b9038234e46968197088601e448c8d3d1b06130c69385a7006247643cf87a70e66029c0c081451a49360e69c8093037207040cb8d330a22158498e8bc89a7b01e422182951a7a1f342d4802f148e1d9439887a5014e0ee40c08d271a4a130c15a8d330fe6348269ec2950ebe291e2d4802f03f124660208919148e0adc68bc2171a45291e04981b90382065c1c08919848a34923f9c511274d05163e6910908860dfc0a28d330a224e2c9d385dd1a420cbc68f41458b621bc42b181c10ac20eb48b684c30c820d2c6938d37230e) (ReplayFast.packedGroup 6 0x34821ecc5610aca119c21d8cbc818f031c2c141478f9a12ba063c4ad073e339401f83cb028e333420680c7251a190c1ec80fd0206085c6d482cb05660a3a1ecd28d0b4e00d41db87a10e3a1e8c3ec803f073e0f2c28b91ab052a0f6428685d703e637dc2b2847389222e821ecd28d038e06e437b8aac818f0e7c1e58ccd081a051c2568ce50b4e00d41db87a30fb21e9c3a3879f07b246ac1ec803f009a0e7c14e80c71b190f6607e84731991031e67687cd0f520e8428b85630ac2046467e8d8f09aa14341ea83d9194e12bc34480c7008a159c35c869299fb13042398d95002205f403680f719f933360a384ad0b4e0e7c6728ccd0fb6364a666c147007e0134256839f19ca169c01a83b70f3e441c2b08565251a190c703810323560a5415282a91b5a36f416593b304120a3c146858f048e007c197843503e635f44168dee955b1a1c25581571559332608181011b1d1f6e0808ccc8dbb147c36e872488e7158c2b084138c8212f20a3c03f073e0f2c2b185610286051c32084bd0022013467f4147895a0e7c67285a7006a0edc3d0871d007e051c70381030826050c28b85d70d0e0c3c6d6857f0c6e34448928dbc8827051c0a184c9095a0e7c67285a7006a0edc3cf91090c3a00fc1cf857f1a2237ec22385b10f1a17dc6f785d9270d051e27e87db007e0134256839f19ca169c01a83b70f421c740a3879f0f52145c1ea83d9008613240a183a10ac6158428485d70c06124438785770fd21fac3df881908e635240378ca7195600e4331841317fe157408a8b208827193c2b181b90382158420984110fee1ae4664855f231e0d340ca47db8a861322256c5830ac615842568dcd0c8212f407e8011007e01341cf83cb0b5200cc11687db023a44843b181f91aa24c746824d51803e09049df8d728fb700fc026839f0796050c67f44ad8b06373c1cf8ce50796158c26a81030b5200cc11687db224a36d425681491b3e0adc2068bfe895b16a40818033224a36d42b1811d042e1cfc6cf87cd056e12b45f88c1d03c6151c99047db807e013468287db23c60e7c6a4c3cb081934f6321866699f7094c197924b0b1e08da67cc5b1123133ae3e98820988716c48c387e38b2e17da2bfc0390afd18de15b83208aff0134621403f807e358a28ac51127a64e2a01fc57f007e354c28a8582807f160c01b85a70afe0e7c1fe8ceb0742145c2b18565076e1e7c3d387a30f421ea43e68747100a1f6438e803f1ace33ec3f18d5f09aa12bc2568c9d07b218dc35c80c7008a33e4349c3fd02321434349815d03ae06bc39287fb0fd211b42bb47e38ac615841d6916d09821f8a67dc5630ac2040c0808d5f27d6352267cc57f073e0ff428b85630aca14242eb84fd193a12446ad403f806e0e7c1fe85a7076e1e9c3a3879f0f5215fc28b8563037207042b0854319f2329c1ec85450a92002401f8c93164204640cb80b30162050c0354cf9873e0ff42d385630ac213546af83ad22da352408084fd199b0a748d5457f873e0f2c2bf840c97b3007c00880b48fc7352467b8d6e8aff2f646ab839f07fa1ba437b8ccd1ace1314352857f097e1f8c69e4bd98f1a33ea28ac39f07fa06e40e0856117b2359c28a8d57085e33e40cb8d4d82fa2c8c6a2c54716512f661cf83fd0dd2158c37b84c50d4a15fc65584bf0fc713546af4515873e33ac6b385150fc635ba28ac3fd0dd21bdc327868d0d4a14523f1c4c519f51f6e01c803b1a091bc64129179105915fe6b7868d1ac508b637486f7052a0abc152829d045a35bc6d98da31b3508b614e82a505520a541cf85610aca15fc1fe86f11aa636d46cf8d87009a0b2c9d9928d0c860a3c14682090b1e373400f8323065e091c21a93ed1ae637240a1807d0bba08b418d876f0d0e1f6c28646f1853a0a9414a86e90dee1bc490f8d848de30a7415482950de207042628bd90c861f8c6a8804d05960a34104825306911f8e26287e327da33ee6b38ccd8ace356a5eccd950ace36323f1c643281e190c1478019003e131401d87e301ee01b44b5c3bb016d1f8e0dc81c1032e0e022bfc29d054a0aa414a80330ac215946d68d631b7a364c026928d0c860b2c9d982091c0e0a3c146858f048e040c00f8323065e10d46be8def0bba01f418c822d02861dbc3a28b39023112ae165831a873f12ac7058039073e355402680f700da33342c785850bfa117c20644ab8afe024c1cf84ab1b6e33342c78585037207042fe9255070115fe1cf857f095636dc15b9376895712ac7058ccd0b2216a45ec44ab873e35540268ccd0b22163c01c80f700d216a40a18d550b061f8c01984ab055235d411f896a97b30514255856e8b9b16142c785f68adf00cc89244ab8ac6158407e8103097a37721cfc5650ac647544f18d530b0633ec1f885a7006a0edc3d38747009e15fc66685930b2215841cf916d098212f42e68d67002203f414e811d023e050c0be93b4873f15942b191d513c6354c6ea858319f60fc42d38035076e1e8438e8d5b199a163c2c28ddd02060e7c03380f71c16449428b85630ac217dc30e85d70d0e15bc27d85090ace4c1c5639321153d0e7e2c18ddd020615942b191d50a2e278c6a98dd519f60fc42d38035076e1e8438e8d5b0f4e1d1c3cf804f0afe33342ca85930b22163c2c2839f1c1644946a885f70c3a175c34386950cce)) (q (ReplayFast.packedGroup 6 0x4e149b9464d83e20eb432685a090f321dc43c85a091cf239447385a0a8d70a04171546985ea0292a33c28124c92f0628284f91781519632684cca8c717fc27a469f896a463234dc69f0dae1a6aa30c4b509dd517e25a9128a8bb059c0cb545b83ae273aa2cc13525b1515e4f0848b13b951560438238a87b50f424b848b198550f664d8485194942c686590a107ee42c26adc1271ab51c7e38f931288eb04b423a525da4ba060a939c12924e51946328943c88eb0f343388474a8a7141ca28c70524f5513ea27849709162eaa814d03f20520fdc80f544f974212145cf44098baa1022a26c81923f9512e1978236a8931c2c2bc544781322b72a22c27d226d510e09f82e6a8831b9c37a86a4a87f129424889e0a87b1b3c36d8698a87720649ee5221809e11ea3e1c49f244111d63e18474a8731c7c0a753158aa60db498a54379e1e3c541fb8f24a86b06ec1735153824e357a6b5c71322a635aaa19c66d09c950c63878578a443173c910542fa8321d22a16c77f059150ae56c836d16fd50a60d58474a5fb141424592fca44314149105427806e0ee2141c2bb05060df2a12c5070a1231aa910c70f2441186e1ed861a9697076c08a836516960532a11c10b03991ece3d98408a2331424385814f22321a62a10c13f05c9507e1e690b0a83b141c99940738a1601caa0dc509275550663be82c8a82f3c9414e9000a82b0754a09c36d105d504632f86a4a81f1f7c3c953e78aba487260bc15d182e47f2897d3e70a7d1b8619782ba82a31b84897414d82a2068c0a6540d834e060a3a8c7050ea1502e48b83b0a8130cbc1be540785f230baa02c70d24e550061878aa2a7ff0154107527383b649ca9c5c08127154fde89d82e6a7eb0c5403753f38e161f829f8c17106954fb602c915e98fb122c63e538780aa4e1a930c70d03b6498251eca3d090a28ca9f4c397273a1a729f3c17102ce0dfa9f2c5070a1232d29f0c7010ca21a629eac00f002e01ba9e9c04d00960b9a9e2c70b03ba14242bc42ef85de2df41758b9aa76b13ec53753ab94ea13f45e0538b830e02d29c3c2d1041d4dde0a984f4a5fb078c97e5371974e0c345c75261a62249841cb482785ea298a3d9c7b3104d4cf619a823a85df0bbc1808b72a65f1414534531d83ae1f820c9c19301714c568e791511ad54bf638992a31ad54b1e08484bc8fc31414054c7e10af10296337869c800702a400180a4a563124c5dc52a98a0e299a94cd29906ce0d3c5c6529997020d6c5ce527d810602da933cbb5170a0d545c8524386924be40b680baa43f00e405b520983ce06528f3c04f07d5478e31a810104f14786085828ea3b3005c11c454b8e0e152a111c63b0445463e0ef933c9ab7141c6ad457b806e15ea8bcc03527ed45b62a39314a2cf141c95846d58e061b52897c1d7265d309e3628c26a24b06cc8b35105894249f23a8c35b0ea143be9a891049c170e448774cdf8216337a448c1d711212cfe0f08b3e8c73152431c4ddd81ee4b6a6ecc5b10bed375601893f69b6f00b49e24db5806247626a3c38b1a8d36c606692a89b5307849334da38b5e0ec2195c3610655367e0ea92429b27075c94c4d6b8e260e52487c0d5236900fe01f8d6a9213243c24589088907255c4a98483129d363e0f881ef1b130de46bac3811ae705941a54abf8b5e2afa6b7c5250865358e34192089aa715646a94d5f8cde0b1a6aec5770f8a11d26a9c4b31ab928ee51d8a250926327a510cd53144135760b3853c947712842458a3a9ab70bdc9894d5780ae0fa26aac1bb0366065a6a9c4a1093e122c51e4d518b7e0faa690c4970942122c5164d058942127c24b8a3299fb0aa414d8ede99db33b414e82af1ff533b6790829f1db533960628213042236ba098d19f041e04c48f34cdf838206fc666c647052133262b280d5039933160ed814a912315242ba488f911e22442d04ab98d0e35742848ab88a1b13ec2864c258c22168259fc0c1094a4b7c8bd48438e26210a59bc0c3092a180c23a452d811a14b42194abf806e5002556c08304751f660f4883f267e1ae62b08c248a97152c35a91fd25fa20dc0d092c68d27198c355463982ba075c0c2450d8e164c2a217c7f507b31e6c8a6422d8c6a09da0a2c5611646154c65940c7873e06e40e08561018e130c1ec822d1a22381c0a284c5032e384c0be842f0a1a4f946f7450d8a22110c597442f828a384c0be8dfb0c7211446f7422d818e130c217822d098a3822116c39f018e13542c18103098a160c28b839f018e0f641fe842f0a1a0ebc01f8d13009a00ec116869302860eec0374693805a047439f84510f5237c46fe846707a914362b181b90382159426281970a1a1a4c59b84851bf914362b18565197637f4233850c8d27344c2b18565013a37f42428bb68a1b4f946f8442f873e0ff41ec80c7037207042a1842f09aa14340cb86930ac615842a8854919891a4e2b18561165a151459f450d89aa150c2b181b903821a4c0cb850c8d2713542b1856107761524653450d87762c82217c0c709861a4a1ecc0c709860e7c26283d908be143421786938ace37da256c547157d10be26184c50a1a10bc2b1856109aa12b46f58511198a1a262a78cde8a1b382426a8dfd095b03dc9f743d9818e1314709842f1bde130c7038511073e0f2c25683d91bf512b62178def0776) (q (ReplayFast.packedGroup 6 0x1a7e33d869ea8431a0ca1053ed8b8e4fb295ac39125694afe02d92beaaa318643068266a8375544a0d8c74aaa30bc41858c44a8370be46154c3f987e0be41858c28a27b44f48244c3f987e0bc463553b58ba21754657854916493e1e10b82111f0d4eae9d5941b27695516aa8954518e95546185830f1535553e81f82131ea955363858574aa9713a42634f9d9cea09047ce554984223dfaaa3c2131ebd3d6e7ad8213209955161848abcaa87004400c806eaa83513ca7a553f8b4221e427e88deaa7b2eac2488bb0aa172e44a858adea93b084c75750b3a93a44a2849d0b321260ff485250b388060fd4859553b893e125c2458cbea1434284a9cc44b1d5554de009801b00dd54d6844840120b535460278d50aa67054c0e6553187ea100c1ff90b2aa5f3aac85e844121413dee7bd8213219554b61ed8d62aa573a2c1208facaa4f42241098f669ec7549c7b1552987e610048355527842641f2a92c14f0e9e0e4aa91c04d0b813a8621f8ea0a15b14cc0b94fa784823e9a72fc245047e38e41098e5e9ca708fc1228e529eef17448d64f6da122084c7b64f619ec2084c82f4f11a15e084c7bb4ec39d86084c7884f6f9ede084c8524e419c82084c74d4f739ee6084c8564a0b8baa282a409c8132a09548654d84fd18e130be61782f71545547e387920da41a1892239d4f508e62e92a7ac843171d204e40994f4aa37546c915551da91a2ac2a69d4d3192d546e40995029acb01f46b24e39848a08fc71c4fa99d0e09047d4551988962afaa8bce3d04823cc2a39c5b328e54b066cb85af006e4b02a8ac30b05f22dca93bcd9724ee368aa89c2bf05960af22e0c5c122bd1ede2e0825b22bd1956319865488331edc20c5511863e0ac4a214ca1890a32829b9c035234d2c165828b0f171e0d746254b83a6e6299a582cb0506d20d4c5c14b0595ba0d44582550f890a4a02413d373104e29d2a86d02908020fec80d54e18e1e538293fc70f03ba49faa85c35306d22e129f0c70d27c20e6a5c4c35d18992c265c48ae706a22c22a84c013004202eaa70c49b24fd533e2e78626a6e34dc4534548ba916533a63ecc7d29c231a263ec49f18f9541e2338970aa0b1c441cd54d389223242545c2f5061a2a2aa45d4d3061a522aa81c7110c49540661e8491186d53fe951914ca9c31244632424d8592538412654fd8e1e49faa7dc1bb012153e60f194f78e2615e48a892e6a9eb1c4431054f394ea141c5d354f1883a11ea5c4c36906a62e22a77c66d09bd4cbe284932ea0ab53bc222843b20a953be839843920b953b608784cca9d71ad40ae854d0a3d497692e86d2a9d3076c0ea8a5aa9cf4b642af54c782d6531aa67d4cf11312c2ea73835506da2c2aa73cb4d06a63182a72c441205d186e2df861aa8db1a7ca3654e3939a2872a5cc1bb0386024487d423d8dfa1bec2f4823d2972021c0e6409983c2026290dc9f5091627c204cc0990aa2486aa49c49318c94f869ce869aa29f4e749f049cf8e0214248a749cd939a273c1b08a0ca5730c1c284814a86b7524c95c435986b20d6c58d54e18eea1e024e6c35506da2732a6fd39d261553761548f20a9b740fc3469040a19b40ec866868f21952c562a38b149f9f3b9414e8fcea9b3078c2bc54d790321b3296fd2df0aed02a6385866d09f602a24dec9bd29ae286c18389c0a9af0bfc18089c8937b14744f7830d1379287e92f8d21143d282e33782f527d126fe50589bf061a0bec5014a0b943627241798a0aa9ab078438584a10fc14c76385848b263929062458a40a957155c3bd4d4b8286352a8e2c6352389261ea558971092e261aa69d48b05ea2202a68d02b20920fdc81154cf92ce0bcc498548d893e5232802cf29053a4012a5cc08b2971225e4be8507112d533601b80331e1d532e3868396a99316fc1f754c789761502a62c643051d530e06a847aa983152464353e98e1a4fa2a5fc4b709e533466688553166152f60f181d703ba294aa5dcaf70a8e2beaa5cc5e9047932366b1930c98a316fc1f34b17991a2c5c1b08c50a96f2c6c2a48c88a96b04a40938c38a8c74e14a3154b3869e0d941b38b0c8c9b190c32654afa95e52c628284fb12e92f7628284fb17b952be4d384f912fd52b628284fb18cd52ae245848512dd10c62f38430a953254445683651215529e040807f039950a633683cd28521392a52c5e904714dde8f3937699c3022c0e64ca99952338427c8cb49953141427d8ca8a94713ec0969490a943132426886410ccd193632684cca93f25542428958a93b04fc32682e6a9373bf421d8f04a933155c29c54978e0214242a78574a92b4cc4a49d0f32421302e2a78547181552462a4815d224d523e1d69343136552362488aaaa917220c17d8920a9134eb4206526f91ae23542d047c589160f342bc87c524dd521e2509456a90b182c30686f50d3e04d49c284f52392006c1f54475819a122c23a54678622519aa41c1e1092615e2a40c2ff0a3951fe17182e10276457a0a5c705022a154c0a5547ba8f60b9a25ac4b509e547be8f78574a8fb0eec268547b83760d2aa3cc5df0bed51de0b2837704fa0d1aa3ac55d033950360f681f105c1052e0e885750fda1fac3a6910b281a052a3fec7df0ff951ce2ef85f8984b185461254718c9e1332a37cae706da2f32a36c5a1270b0eb41d484eea6e7) (ReplayFast.packedGroup 6 0x5466708822d1b220a6c12295189c1b572470655cda6de35eaae4ce19045a364414f87f7a6de35ec12087f69c1b032468747f7957e111c6fc422da6fe08b41d784cc845b4e342d7838d071e193c3218d35051a383415a856f1b75080e3bc863502021fdc38c82030459571e74e83f31d2d57060639578a557158c95555738c8e0a4a6b7c4d11ade1332ab3c25922bd557e27683eea78f0cc414940ed8b5a4f1a073c0e7034a03b2a72c389024e1d5aa51c1bb068d30860ef80c318422cda140c67d05ca0b9c1408320a9031c2ca514099893a02628ecc7032421338610582090b1e476211ac235010e33823c0c30b22991dae98882190ed61e02a11c5070af101ce0fe807291170c0c187851c9113222c4448028957b508ca408abca8470c041868a80a5a305340ed92d084ef041413b505fa0be415c1fd90529bd3111c2208de8a833166cae05401a80239c473a84391ce55006a00901f087a4072a00c44729c931662238031076a27f64fe80a0970b33c42314b8397062ed41aa8b8497070dac1a88c58904f209c5c153fb8b5e16a48134761805e07e43b0809ea7af0c2ca00514b95a20c24645454b8822152a710c30915a5384e23384188beb16642c585f49c1307bcaaf4dfda25243da6f9cd6327da50826f8c38f026e508c6f1c67905c509fe13f82de9bab4aec0ca4dd18a12370609495729b0704cc1c786ff1b0649326cac133071e1a0ca1086ff1b070b9c188833f19bd1f86282870b0baa0be40fe80a50fc220840d194189a7327f41d9462f8c5e57240198d389aff119c1fc84d51939359e6f980408c5f18bc689c0410426031a317cd831afe09046898d7f0ac218bc6f885dd00fa37f42b185652b96359c8ea8de308ce00e407b804d00da0fc420c8dd108be365220cc4390832368a6cace210dd21bdc2b280f70816378c0208e130d4a119c3468a3f1981360e71095c70b5a4fec6f88dc11a72559c1578e091a2601e42f28d831ba237543cf87791b2a20d4ae64d838bca0abc01995672b8e360c40a804127ae384a6c1d3fb1be20e8c3bc87191b2a20d46b380471b053656191832f04f23652704ce211a720abcab38dc127f637c41d195c70b5a020c7048d952296573c9d3514b855e1cfc04180332ace452c6ee4e0981060abc01993fb1be20e8cae385ad251a0cbc704823b0bb2573c3fb873f225a05d46ee55cf8a2e01026e0cdc1048a344c04193bf2b9b359cae5c2130081559e08181012acd57260208213018e3884ae38d39055e4d643468e12ab8f18d431995679b2a4a34704525f8936497a8abc5b322ad05ae0b58110a2a3559c8a89504ab8b197c32c85a0ab870adc0ab516183ae4582ac9c2b5226d4c160b79304a99700e4ac952898da24a24a6555afab5e11faae0c58d0bf956fe261840cab7b16c42fe55bb82e21b141a355b99a060e5aadbc677233556d630a83e508fd1f2e1d585b10f955266abc86410c7a0714279546181ee118a982c16b005110ae2599461260a13c4376867f037617fc2d0842b0a81108e2119498ab674a2c1cb55b18bc610caad7c1c309ed2fde23c847b0dde2fdaad6c0b108c549b60b8926c8d7b1af436085a0ab57183488646558b5a1b2c15586549b6b16ac6da55a981aa11faad3c25327d956962f085e30a711f2e2f185a08f5b1f2c3d655a388164deaad0c62b0dfd1ee63e487b8ab3f1c54ab6559d809e102c037559b8076102c9fb559987b6243aacbc4592b2b021405b5593810a00a2ac8c07f010a4432ac7c45f017150c633b918c84ef18ec13b5251a8624944272525f8e1e15da8fcc60d23f24baa6b5c1e31ad5287e50f925f09263242ac6c38f0cf21bfa9dcc08f2771561602c9584ab1719dc35355898026008405b55879d2e3a741fb8eb4a88f026ca2355858b8e0faaac1c67f09e956061d684b701b54b5619b92d4aaff191c14653598b5a4d62abec6490c8a1bfaabdc67b0dfe192427b50f3a1e60cb2abcc63f0c7a1bfaa6fc1df0e1a537c1cd418583a60dd404b8184aaef077c902c36b21e136b606692049b5736b46d581cca9ff1c440f1849f29fd55d633a86730b4155ce184874e955b179455655718cda140c34e556f862a4932ab6c6770d4955ae33b83db2336070c23f533b83be4cec075474fa6261d3c8a654338252140ca1955678e1e559aab4c3db25e9559e0f084a50af15596186914ca0970e3c18f8ce49fb33f6414f904aaac719dc27a556186ee4be25a5c2ff1695533e2e186fe90172f9ca6744ff89fe202aaafc1ed04c155768cb8260a5374a6c173441389a2104c264405380a60fa2aadc1df21e1533e636834f18ad50a638494ce9017180c38485cf0c4e202c40887d50f8e50a2aacc5990b1617daaabd55717d60dac602555786c60dc46365555875a1322923c6032a35235e92380ec91ab235446b8028a73f08ec1304b5d96ba4e7c5b753f7809e01b2977c1d306ea025c60b52a386ce1c1c68192fea45717ac21640738baa01ca3c3c5e10bed1dce09f8d6322524fb49fb424f8e1a078c8a6850525450486099832082370d4410e87110c0a046c12781a503524bba08dc7730ee21e1c3c8832d034248aa063c0c70081001609080050235554ea0d9028aa1b07a49a08194a05340a4a86902707e640b225ac67b096951ae33e946aa2a70bec8a954618cf65182a33c67d28cd))))) (q (q (q (ReplayFast.packedGroup 6 0x4a40968883124219e48e9956e8ea3122447783a90756030406695e310b115562aa83a707520eac1d6926d0aae14e48f686ef037a12044ac87510cc6131a3a8c93906c2154c0ba83a90756241c1bd875120d2119c83945558bea0ea41d594bf03ae1c144aa8555091223bc1d583ad12b2527c2bb87e90fd61efc40c8db112be49b4ae48938abcb0ea41d594beabc7530c4ac4489aab2098c24455e18ab252ca192c3a30649577e169820ea41b1c3c248920ca00f0a7480355dd909252cc4345555874e5552aebc493094a265aadbc4fd10e9442e30194fc91a70ea41d6866f0cda248498b895a89131224382896c89132164a9c89592bae2554244910b0a86078446995b70aed234e42c95d712aa026c46955d7abae442e42c953912b2124c88555b78fde1ce494e510b83c20e9c1d688d312da1c14adb87eb1032442c45494b312be151c35a95db8d9a576632784cea217154c88555b79b264cdcadb55d7aa72256442c84930a86234c4b6910b2bab1574454510b83c21c142bb87eb22160eac1d68375030a4bbc8e1815912be1ac42a055d3875a141428384f912ce220ca18895aaba30ea41d695cf826a13c2ae6c677270957261b09210aa731864a9c55bf92721ad4936895eab6f257ca5988a8aa730ea41d580df090154660dd81b3033152fe3068478a967059c8f6510f81be443aa24c1e50331378e13e8de2a3af19e417091d728fd511e18a92caa887126ca8f46e18dc20afaa1dc17b15ad50e60f292faa8270db40e4536b839252cc9b553a983ca51729d2c30f06162a9a9d1d041054641fa9c3c011001e062c0b9536988aa44321adc36106b54d9e13e8320a57f170c34183828fc319bc3f0516182b615441ae809d22c14ae61aa9210a56f170c33b8382a563149c36352698a62133a92cc60d1aa142862a9941306da50ec3c945df8bbe178437f4d919b2242842248e96a45b142409382fb262548ae1b992b8a1671a0c85951eb9e4e0a7c76f422d8bc646242d88641045a132282ad05520f6415c2258e82a31335bc8b8c45509a12c5e23e876296132c2458b50bda56227927d3c58723113b5e3388129287249a270cc8d7021f043c8944e118cee52fa706c6f50dce1ab2214c0d9085138162848a729bfb0e4406b808d039937e62e1867707dd37b6223803107692a160188a849bbf531c2af4dbb87520f84a2f85a09b6f1a347af4d7ba07e111c73d457d9af615f26c8c4452a71190632087ca9af710e42208eaa8afb42f42238ea2885310a48864229806201dc05187290e66441c3d382290afa0ed269ccd3901451c7e27d830f02521c7ca194d358c1a5322619c6770d592fd606a95aa97df075c2a485768ed73e9c74141cf80ce29fc1318bf5039e147419085d1061e142482441cf8ed6019c53f826317ea2fbc0e7826317ea019c53f876b17de30cc687c21721952fbe0ee870f0cf213f45f8813f09e6358c5b695b709520f2c5f98bef0922180c5fc93370a8e1ad43f48d5d0fba06a428f4c3384c62fd43b5820700ce29fc6199387039e0774387857924f61fa40d581290f7e2fc4adb8bef1ac6180c9574c3384c62fd481d81cf893612445f68bef039e11f23b5c1fb00ce29fc1318bf517c6468487b831905ee049c2e286170ed614743878c3324f61244ad48bee9867019c53f84fd0d562fc4adf84ee8ed7019c53f82f717ea17443b540cb8926030c0654c1785f22f8a482d5c52ad9073e2b28bf9120e2414207841d08422fcc35a8547039e1fa43ee917124724964577815917ca079c058838d23ee49e20e7c41d17e610845fc854701aa15943828907120a22442ba8aef039e07740588a7f267e4afc09792fb06f12dc60f09448969f04cc9ff4aeda3d6001246bc68328851fde1ed95a88ec737f48ea46eba88e27722f7c08f0bde08e232ac52b24550e8e14f82ab055e3b5a192c325053a0aa47f443259e120a6c77142ad8cf255ba111c1df06d2025c46b420386a648b20dbc54d182d03b617992b6819303246dd80ed26c503261118dd3036e06fc1a68d3501920ab4101817f098a3842156c4c50331080e10180ed071a2bb457783512749080e1548d3483934d9ca5983591605032669a8e19055a032469a834d01da0e340db81bf26d2343a076cd35040636449bf8e0501da38441928dbb02fe040c14a80c5038a07240db81bf0066047c3a2881b0caa38649c882111b550c961018d9126fe03b415a84ca81db080c6c881c503921bac0db81bf071e1be419280ed1b760ac43fb40ed81920c9470c82031b224dfc7028d0f1a6a00b46db91210ec603b2192c223098a374a101d5cd040636ec1d180c5071a0e3c1c88325169e07f45b843a3847e5732101c2231ba616cc10183a31bda0b0e22893a084070b0c687936f1af6090403b82231ba616cc69a810100660a54062803b18660adc70c88250b5a1d7c38c8203008e17746ef8ded081611441e44c3384da07140e481b7037e0e3c6d581570576198c41342c384da088c6e980c5038a07240db81bf071e117c6198df91c22383426193a317a20adc7028ded1b56144421d82c29c1b088c6e98d1f27521bac37c82bb0d4a38329d4c39100ce0992706c38f063d1fde6d581570d5220ca111d38d04464ea43fb422d88aa17f2111ce0d045a364401b85af1b764e34a8c95cd048a0c9411184c11c09) (ReplayFast.packedGroup 6 0x6ec284887d032a21d243ed5d10a120ea41d684f103860eac9c286f5090222340dd86ed0a82224c334812312620b1c3be87910f06075c0ae8d4710fa4e64244493187520eb4ae895cd262e22042848930922b199c8dd49119f46090473e48efa82a26ea469c3ab075a47340c1883b928649b44d0481d8e0e0e520c1c1d502ba060a3f9c6b50e0e1b421bdc3ab075a49b42ac837a8f6316742c585990b26223c4d089a90d6a4a8a0a4c149052a1d741c0422b80f2110401785af048217741dc822b0f3d1d762ae88ee8dbb0ea41d68edd09aa3b6226ec7dd09aa137436e4149829246ea391c097258905261a685430b3a009c2c583ab075a193c3ae866712360524147829124da245435a872305d20c5443f844d0e0e076cadc47238cf2162c2cc93d90bed052639181488ebb0adc15a81488e47167400e858b0b260eb415b86672b9a244c3ae84d51ffa084c3918f488ebb00742c983a91fee084c7a3872391a6083a0a4c3a702923f4410b8ff082931c8c3ae8023006e0fd40a48ed51c4e4b0412082111d964efc75e414989aa008c08183f50b5e4b041db91ab0f3e05243d48e61226609047a193bf1f1d1d761d383a907563fcc7f58ed91cca3f4c01b85af22f246145f0472380460e9c1d483ad1fda3fd47348fd707ea4b0410882411e924efc7c9441588c202ea005d5550016162c2cc85fd08c2162c2cc83cf0bee579400e8023074e00541d483ab081a105411c872304823a747518eab2b0e541a391cf9f042e3f2220ac26300d90e760e086fe8017002c343859d0b160e7400586870b3a162c3339555079e162c2cc82b712aa105478185fd048a118471a4415aaaa04043ae439d852a199a082c0370b5e1fca005d555075a1c8c41d8951004616641ce83a70b260ea41d5800b212a426c85390ab020a16b432988150ef209dc13c82c10646468411d8f711f6a16f468b400b8b5e00dc1d6883b12a2008c2cc839d074e164c1d483ab082a425484d90a7215604143298815103a1de413b827905820c8c8d0823b1ee2002c7da4415875a20ec20a83b70f3e1e9c3bc87b0907718ec31a90d68f6325440118599073a164c1d483ab075a469c86190d7216e041413b827905820c8c8d0823b1f123f2c005c04700fa002a391c7b10e46198c1d3883b07525344206897e8e470eb41d3883b1de2410c08290230b5e0ea481589510e46050c49c91aa8e4720ec1d4902b075640c44a891a90aaa1c8c48847b18f6225561d385a90b5e42a23d8c95112aa04042a1875d069a46bc226475d874e256482d875d01ee10543d891a88ebb0eac83883a720b60f3c01185991d0e3ea49db875c92b30f3c00e858b004616641d380150752091411f89591cb608e42fb826325292566011895892ab0f3c0118955056e3c0c1228e3512b311843a1495587523c541d38f0f1e4a0fdc206890a92a307cc1e747f3887e480c3f9483b9f0e00742c9820f04da0e9c00a83a912a2474ca9c801d074e00541d4883b252a019c1318cd91a1d25468e88cfe91970e9c4aa48a98cf20b823aec07900620e741d483ad2102419c7818f6722f2040c90b4719a2720ec2257c165068510561d383a907a342c41f9840121690f3e1e783a911520e9c4a883a7075242d420090b0879f0e9c1e783d1053a3c3a1e8c3cf11520eb41d390a7020a0fc400e8015299a3c3c1e8873f023a050c03743d1875a0e9c85381050c760eac84d83a9212a008c2cc839d0ef21f3413c84af06460f4438c807d04763ed21e7c3a7075a429c1d5909b07524254454839d1fde232c8558f0f0c6616b4019882502061d7c3b387cd095e12c41e783d10eba105438c48cb874e22a41f894cd1e1e232c14a82b512b20e9c82d83ad214e040c00e80150ade07e474b87650e8a45124acc3a70b5242a2465c3a71e1e22a41f8859d004e00742c58015051e34f446582a527ea408a4aac217215125461f990b092730fcc81d4907886e23be2c585990bf92356a09936a91a700741d3801507520c5467f48a98046009c00e801512422352441c2b70999216624482388f8309f417082df0dda528a3dec6ed0dc61aa23a8c935262e26a22fac5430aa6151caee455587520eaca61444d889a25b2074c1e101d11136382855511521d4424488ef0716220c2fa844d2966257c2a387bd11a6259cae6895b0f821b3441b87f10f6a15dc2b881a11013135c28f47c1889a0e9c1d695d88f7b1c141d383ad0ff220c4aed444d901211322fac44d0bea258c2aa88a9074e0eacaf2895909262164058855d08c511362fa8963089a5794a4f444d92aa17d44b1855511521134a59895f0756579499a8958889b25542a785f512c6122447789071272024caf289591b6210443e087bd089924e61d383a9075654bcae9840d12a1241e2aa88a90ab2257a404c5552ba917d62fa8543120e24e424488ef0c0a1c143a8862510122064366864f237517d630e8555115252cc4af8547120e0e9c1d595ad0be924e61d483ab0922578a483c48911de181442c81e1094a547a3a8c3ab075a1adcadf4555910615544b3870111a61224477838b07560eb40eb85530ea215d43f487f10ff64d2cadf4883891223bc1d483ab0c02181c23c89588ea313ec284895b2ba2220a2aac7510e0a15544af89072ba62544490c3a707521032483d5cd12b61224477838b2922)) (q (ReplayFast.packedGroup 6 0xeac1d687df2376269c32789a9061611a445b836d25121adc35a883a88d30c2c38981e30a8615644d086b525120dac470438583ca0654163c1bb02ad052648582eb1249026648383a70752103404c84f9058e260c2ab89790d6a1574456815d09a652bc27e888708d6075c382814904da4744492812d070a150caf2846912e2124c369885d106e098c6a388f28837101484b4385858e0e1420d446b86da11321c2c099029209b41c28469813213e42a183a7075210342ae8557130622b42348978870b13e41d383a907561244252840d12e2530c1c2441b81320524136854307520eac27d84fd09f226d444a897b0aba155c8e889b7117e26ac496870503ae057435a8389025a019c43584690836575a234c51908990e1638784fd09f6150c1d483ab108a21bc8e8855d0aae2144439884910d20e24096867103ae1ad40ae838510c6106e23d8479017e180423543858e1e1244301841a858f026427c892112dd0266163809886f70dec284855d10e90dee2ae88c0858f5744ae682c706f624841c2441b8ff61fc45f743858a1225fa1bdc3a707521fca163c5072ba257342828898822b13744c8806710ca124c1788d6a8133150c2ce858b0b32164c08a834d13520b1c4d38701295e14244478099116e15648dd89a10c9e1ad422681e306164a2204cc9a90e020eac1d6837b24da155c4a1898902b602642aa437b8a861b72163c149022a0e9c1d68481089a09b42a183a7075a244c1bd9471134226a43d88d0723a20bac4944115889a04544d382c7116e150c2ce858b0b32164c284888f070a26242ab86dd295d0e1616388b713520db42a184dd2a1e264208ac2c7116e05242a1844d135209b42ce858b0b32164c1b687df12260e1449491d1111e045497f92c311a50e16383836d07560eb413782eb1286505493687990f2626843a988190d6a060c15086d0858f05242a1855d0ab226a44c489a10d6a0b1c3ef8913089a0d9c26e8991090a0a5c6b542c793521c142ce858b0b32164c26c41498a8616742c585990b260524163838508d222dc4d4855913421c1435a841b09b3269ca578509111e07940ca91bb03760594327815700ce250c1748865089a07841aa928888370e9c1d684cd135216742c58599074e164c1d4841b111e12c628387588837193c3ef89130ab226840f29447089a106c4944469870a11a425888c50aba263a258c385029211a43c187230962136427d88c0896305241c284690f061c8c0a1855d09f646ec4c68663096224323c1c027003a008c00a95b70aba13f444447238a861c8c458855711761ad422681e3251d1c8e2a181e50aba15644c591bb032a1c1435a864f02ca1b4449f9219106111a60a4838508d21c8c27d84fd101222644dd81e5032a05943c18948901305241c284690e461f7c258887f123607940ca844d02ca0d5448144b18fbe167401384b1051e11341b3889b03ca511a3efc66323751e0e1aa844c8e4713ec46088c509b30e9c1d6844d06ce2284240c66309990e161c284fb090111a63c184d9088211a2240c385058e150c2ce858b0b32164ca5885090e16223c24089890aae1b764d0870b1352019c43292ef11c112060ba854307560eb421b89a90abe49b44a1836106561adc240455580ce2192258c2a90db9106e1758d06870b0b1c2a183ab075a0e1420d89a124da250c4d486b706561c141b084818f0a20c48dd864f0da1106e1c2814907520eb427c841b09b2120425884d5055238ba258c2a91c6512060118599074e0eb424084d51d2a4b041b4823f091208e472c4481804616641d383a91d1e4b0411f836910b2395220dc41b02f613e41d383a9096213542408f0a896313e40bd83a7075a3c34240c24525820d94226441b89f20ea41d6878300f211a4018844107661e7c88487cd0836105c2c0848120ca119c83b448189aa12c40818efa88d30e9c1d483ad20b21354829438588d20b1c2a1844d070a264424084dd87520eac26e94c310c913766d495e513450e160a4815d08d211342a184fd09f20e143ef8555111a25c426e87130e4623722aad5390aaa213c6d495e511f10e1627e88090fbe13e427e854307520eac1c280bf08f622344b884dd80ce218a26cc3a9075a3a0426a8e84870b1c4c1c281d702ba43c41d483ad0f321e440d784dd09b24192404c4fd03ae150c06084d7133e1f7c6d495e5136d135e1c292cd09ad11a616381490a8611a422647f3881a221a234c3a7075211a44d4851909161d6620689748a330db438981d70aee1fac8dd88190c9e1fca234c713070a075c0ae83a9075a13f43ef87830eb2202483284d90a321c9423491f29013137423391f28eb31e0c1d483ad0eb211c428c90648fbf0db41b289bb1136246c3318317057d1d660d58713070a075c0ae84692501135e3cc8d9e88d706bc3ac87fb0fbe2022234c78307520eb4233846908d641940d784d70ff51e0e1d483ab075a418426a906e89030da447042c787520eac1d69317270a13c4ae695d10cd21bb437a81230376070c2a08481291624c416387830efa1e4443e8899135e266c44988c103a205746a388fb11de1222449d5cd07520eb427881c307564e1437a8481133606ec3768541135e574444c8669024624c416387830fe207742ae898d1376121499b487d82920ea41d693172b9a574427881b32916) (q (ReplayFast.packedGroup 6 0x2fc1318751101d21ee3839576901f006c0f68013093a0784249898511b6255c389806910fa26641568927101e0bc443d487d8e260784185878110f7463c3cc88b30e76039404993e690eb21d40f6954f03da552243ac1ed042e553a439c0c3267521be1dd840c90d716342cd85f690d312f4265486583e207bc6b9486383c6483242ed53f2a4d21662e98014909b077ca82484591a225a41af8936907709047de47b190ce009c429475181be186470441b7a83223f442288f7004e23ac35b87510ab6059c47687070f6220ec878879310321e643f881b7243a21ec0cb81e7109a507447888518776134432786ce908b23f42a388fd11da1ec4422484f8aba51f2424c54d26411d4644f88fd0ea20df401388f711da1ec42a68845a64220ee0f188ec836f024c3a887b111da23f4383883b113e0df40ea8027036e23da41dc8ed11fa1c1c2c6859b0bee116404987b1016221340ef955b0f321cec94e88f50c1a443405f80e48ea323f43d888ed25ce1e4c40c87131076227c0f881ef0aa6008c3a886b1068920ee3d888c704ca5064058880983da1fcc3fdce3f04263a2a3f9c1ed03de090479987df84263eb23e2c1e32a351ec646388ed06d623f23d1c1f1211e0a7c7f2478384823b323aec2411cd91d660f882ba804f05c4013475191d6227c47e81d506a61adc94747238c26098236ec70d2675164e2e885928da310bc355867906311a5e0b28379033918e60eb85532a9917d6143834a8b3b1c2c0524599801603dca8644318c3210c22c9c1e30922180c00a458baae233aca1942eb89fa0baa2b8c25304cd1556252849b13bd146633a85c8891306d40de9282889b00ec03643ab8e0e340c1ca43a98e264cea1d3c55f08250456741907b02fa3bfa013c1f103de1b141a540238aa61b4a00ec0df01aa099200ac7111a19002e005861d2ab1002e490800b003a0054226806d0752243c0118027074e0eac2aa856b130e150ca30400b8ae221ac005897b089a0ea41d581150aa9002e2b8886b001624b401180270a32019c4d188950ce204b498987490e9a1df43ca8489059115c64908570891307f447c880f091115c600a801d01c601b223ac60708e915560118027075910be38a86a480170054005801d0aa90eb6389842e8017002c33c831527b20eb49ed897a875b002c18a83a90046009c1d394d0804711340f1858b0ae20ba40058027075a164c44d802305fa0bc4a7b891b126a0d440998de31299164e22681e30b16009c1d483ab06d653dc8d784a1091617d42a98547298622d4af08994822b530c08a458b8b16007400a892100d9162e2b8858b0b32019c2c988808b33162c492859385e211322c5c44d001615c4013858b110e474415682fd03c6474c485953904fa25c449e826312f61244a7b83551305162e005857105d2019c17e869310fd15c60a1801d002a1556490806e8a335734005450d8e0a15d227bc70b0ae1137633782f50d3113668128e7889a70684879448183b654121bdc70506d60dec8e744698baa0be4a6a442f885e53621e7c49122150eb601383ce822b122c24f89968017002c08a40238046127c4db42eb82523312054c1dd292d008e24595e5133d002e01195d1004e0e9c1d6800b137626a4385866d0152260c26484cd00ce150c327887303c215d43f6882305d6085c34b40a9801626ec054802287b3181c3e240a98baa57444d4866d0e16009c054869d089a0f6441540a986161132005c4810e0a008cae88143052a009c1d383ad08d222dc46080a9115a0f3c26484cd00ce150c327800b109200cc00281e1220644842ba87a30fda0ecc41188cb0a1902a646095d1116e11342ea802703c60c2ca7f80a9117e122caf288b489630c2c98a44818eba5552235c377234511a601385530e0a075c2ba87f50f36367c226437ba89a1faa011c023237505260a388148047009c1d383ab0c9e008c44d89bb03ba1c2c0a4875d296626cc1bd85750a8a263c23180b12ab221ccaf29483133d052601189bb0e16226c0ee864f004e23140a485430aea0dee3f6882308d105260a4848911fe0dec4148469861e0baa1bdc70b03ba009c1d483ab075a1fc444889b323da14e45fb815903761bb44cf8d4709ee04a44d442eb8e16009c1d483ad05d5052638581dd004e0ea41d6830d02920bae34c850d0cde1d420a4c027105220ac3f8879b11220e5ca4783531299008eaaa80270a860f3c226836b235d002e01380230b320f3c0058edf056a3c0c1b5823f091208e47684099a9ae1faa013d55506f6009c490809909fa13e4443409985d60dec49094af004e026427c844d0fbe024c0f1871308d205241cd87992bca1d4c4c3855d0aae22b4a54863912f111a617e890a85d70dec49094af004e0264049854309f225ec3ef846910ba11340a483a907561244a6189708293150c940884329520bac0a44469967e45ec47987ef2a721ce494e897086f70dec04c80230e850dee23481752ba257341bd44698132008c6ee4027889a16642c9858b0b3a009c44783a7075212c2013c469004e04562ce858b1229009e23480991226024c2a1859d004e0eac1d689a906ce13744c8811512524744148926d13420bac45b846b0a32122c4ba42eb831e511a08ac4dd132204541758975091635aa235c36d09ba264403392e110c911a638981e30a86) (ReplayFast.packedGroup 6 0x165434284e7121e21c443a894f244e25da43ac1b70916255c913899290e3046c1a6893b128224dc97e8946873b06fc1ce486d83e207b418d86711071219e92a94188c9b162432645938616164a40ec36b103911a6337846890c303549b4485f892a308242dc1dd2845215606295c090a7158ca4c484783c64542422cd21143d11d627c84749073363c08d45f582d217d2418c5c32abd202608593c684ff04dc13f47f388a2455a3efc461032510a6308842881b7002c12381b701b51ec6a5584d08ca31c0432847a383c24b7a326c5910c991e2e1f8948687b313e41ec414b86e6052a3c4c30d28090d660e889ce869f0d3c1ac477585e64982364c70d28d119c637682e68a43046c1a692e689a711445fa44af84823f0a162c2c501625062162d419025a079c43a82c50aba25a40f7811b036e12bc1bb8937032e08740b38fc10a8e2572257c4af02350b1608d834d25024b9c2a187910f0a0b14257c379065b05940cb42c58a86046c1a681b703de0ddc15b819702b2059c42f821d244e3f1419686c9136104b60f3811b069a04b447482c511b202c446892810a86151ca2e88e2858b04b4474811b069a153c94088d0825b079c08d834d025a23a416292e711a10b160db81f103da235c46681fd018a167c2c6859b0b2a1e543cc87910e9a1ed43b88dad11b6183406a8bf50fee103c93784971ab6236443c92231002238c0ac8547247104b6162811b069a06dc46f88cd03fa04b433888d125ce0bc4a168794858b2344162811b069a46bc2a181e711d2151c2a788e323962362162c00b03e207b446b88df0b3e16342cd85952a7e13ec430425189364a02110c0d52219087e973916304a106162a4915a82a30a7c31a9358823706dc1238265030a046c0a887df10b606dc11082c5043a087c43542c58aa62292110c553114d087e3ef818502360924a0c8151095e216c0db92e70f221dc43c2919d2446250499888b2830b12bc42d81b703de087c10e941910ba02c40c2421fa83206dc0a8811b0a86091c42f8167268a099208dd419036e216c290821f044205441628937023612bc3ef84d304823a24846845f08b202c483d905d20e6214c2008493083114860a882c5126e046c25787df03de3eaca0c84d38ab625140f19320858b12bc42d81b703de08747d5941908c206163f98e508237054425787df10b606dc08d88a7114a087435b87072572134c947411b8236054425787df10b606dc2908937043a056c998878b0f121e143a98775106206148ec885512c20b143d8452190b606dc3ef8d9f0f221e4c3c293311032148425787df27ba193c0a887a310ce2402290c11b0aae5062162c0d523ea506208dc85b0fbe12bc0a882c5036e229c45c88a50d6a0874978815f02361e2c3c48785117a1ed43ba87910a424674423840f17ea22ca162c151095e1f7c42d81b7058a25744a2870729290b160a884af0fbe216c0db86b502ba0b1449b821d26621e2c3c487850ea61ed43ba8831030a14848ec8855081e25845fa87b1a33a255a162c4af10961f7a0a8c4af0fbe07c40f7802706861ec40b28151058a24ac42888a28493154c12442c582a21f7c38381f103de0d0c1a286b102ca009c25782c50da620e43cd82f110390b1638392e70f26206401182498a8e22e20a8c80903e207bc1a181652a12024c45387df004e25742a687b1123e05641a286b1095e06dc1c581ed08c23f947d58f69058a09243828150901312bc404885a895f1f7c42d81f103de0dac1ba8845095e229a3efc85b03e207bc4b487df06a20da44a584af11851f7e42d81b703de21b40fe89330f62252c10e87de90db21b4438885b03da07bc799824101ee38fa436c1b7048e500a423c7072ab6367c423486783e24cb49ee4861855a239a42ec1b7048e099242dc85b036e091c2cf81f10b1a166c0f6859511a223a4467870706aa078c97387950f221d343b4877110d609944308f451b5a236c487885d11ae0f6c466926f05e209bc6ad8f4d119221e418b82190baa239242ec00b003616541f6859f0b1a166c0f6806710b921860f787df001607c40f681b703fa233446b859f0b1a166c2ca8249269619a417382e1024604cc17488772a7e053a42fc94b0a8e251242dc8e903e207bc1a18165113a216c1b688d090b707c40f7834302ca009c46888e3113a21462a6884b83aa4c823d8c1f103da07bc1a283430dda50d23a8c1290e0a0c3c336911926261b2c8f747379f0e44f2313c5d10c4d1b3e09a9562836f06dc43581ed04c607bc3078261017e06f40da87510f62078443a80eb05d21cdc39c83a910321fbc42589690e0a364c2bb88a70a8606641a689690e0a45b44ae80270d9e24da425c8d103da254cac4809b101f527472347b18ea206dc435826310e2098c42a871310960dac1cc92810f26150c2a785471032217c433802710a61b3e35b801b00261b3c327947d00d91d460f681ef036e21ac3078261038606d4131801b0026203c42a884b03c61c4c3a8887106d60e643c988190f62159c2a38867004e549c034935306f11d46131875110c2122c42d848510be215438981e3109621b4185914d0f262064438836b10a2159c3d8d2b926421ec2428c26310aa21b4185914d10960dac3c988190e2646bc2a1854710ce009c42986b710a1203e0f681ef036e21ac3078261037a)))) (q (q (ReplayFast.packedGroup 6 0x158448e41c1838224320e5c0f700724e4c03641c18a86070490e80950df6072c0dc85610a2200e407b874304ca49f400b81f304c224244629375041d247e9948cd2923b31cc2a38c769237005c03649158c0613f4a7e44ad895a2aea489c4fd24fd243604a85611217242c59a8547165d242e2a48553199d242604a85610d13302c6074511975e151c5da442d855e0a746cd40958d1215942b08095085a37ac22285111b911a2621f843b012a372c288c5b30bf9025604a843b0886342c21f8dcb007a163c2cb85630ac203dc9ca80b7097a005c6fb91731bb614446fd40958bc60252006c00d272514462b185610a22135434449078c6618d4482cdcd251a361a481c54f10852406295926891ff03141098dc291fb38e479982411c7d23ee382910491f30adcac948f78c5a568247ac5f10be61682479c00f002e022c03481552a6523c62a78d6a8cc3198432d85a091df4fb46b148ed8e822b1427d8ac08e8313f43a048eb85260a3c15a932291d30a4c14782b126451ffe3ff813909e1239e04b92c88243048417348e5893a153c94048e3855e3b52470c50324e5237e0f282c7243922fe2a688be91bb235c1f748db896613c246cc3ef0819156e2ad816724ad234e2a692ee91a3153c92f48cf83ce02c42ae88cd914e065a338d47704fa21d433848cb8fea1e6cab248c985a61a12463c0dd0051231618892ca91870da494040af815e4822460c55902ce512245fc15d2402503ca0a48bda7da11f4ac247ff89de358c33d828e823b16e420285d70ffe1ea424283d480030004004811c8eb71d6c1eb48bb8382365224cc5ab0ca64dcc40d8499272d22e637a86e70d4d22de2a794428e7b076439e94288b7f16fca6748b58602453c9a6400b80162412459c00b2b8922c600594ca8d7b002c35e442b801610aa456c00b260922ae0058dd4914f002c95d48a5801655d2451c00b24e12286005950c913f002ca5c489b801630923ecc00b0fb12266005933e912b002c9a040d180160342449c00b2649223e0059278911b002c8ca488980164492441c00b23912206005912a90eb002c87e4871801643ea2ffc00b0bfd00a600580288b43002c2d0485da75607cc428ca830a39212e22a93e28edb192429384bc8b3701dc12087608a43130c277415180660542013c1b7048e009c1324249883a0882013c0130492009c0db82470a42099a013c11b069a0ddc013889d11d2238c42888d08a43046c162837c890710046f64415882a25f427d8972882b141427c89a48177084c77a401b83e207b418891c6802721740db82470236120c13382c50042004c00d80bb04920adc20a845f09a1006e0db848300360924188831710ba07bc2cd81fd0a4224bc03389230baa14147e4459b836e091c08d848304ce092442e82c5056e006c0a181f50eda07c40f681ef0b3609047978ebb22ea3d022cdc1f103da389471d91751c9d120e241885c8a43046c1a681b7043a24744998377004e228c4958851123d09260db82470236099c132812d858a0e02012cdd90d55006e009801b0a4204b4425806f036e091c08d826504ce0b1415b859f004a0df401384bd0492132c1dd855e825b006c009859b036e091c13281b7048e21c4133812d064121c61c0811a90cf076ca92452183e207b446b85210632212e009801b0b35148600d80130a42166e24180688a4307b40f888d7036e091c08d82b710ce099a124c249023603dc441888084930924a0c44d380ce4dea124c0fb03e20b1408d837d004e167c01284bd0b360eec25f84c30576567c16281ed03e2046c1be80270b3e009425e88d704920ba42b1838d063e04d4079920709a5092608d837d004e2604124884a89a707b40f882c502360df4013859f004a12f446b84a9036e21c412484d3123e25940fe85d51f15134e269852090e3046c1a688c3137225a449981d50a0a282a2cdc2c502360df4013859f004a12f42b184a9071a0d340f8858d0b2a166c2a184c105760ba44388317026a03cc03381cd290a056443093770cd2212c43a852113724bf44ce487592ae259445385d52639148608d834d0a421e643da9201135a4bf44c9484b82360d344c088ab129e212c4bb487183da07c42cf8025097a235c433d59f063d166e08d837d004e219c00d80210026166c037486789a204d4ae1459b881a03dc1ed8b84858b167c012801b0042166c00981e7058a01bca0c80b10aba0eec23180f30992065c6aa8533097a48bc21a412d81ee04b40f3886690d300c41d94865818a00fc0e6412d825a120c08d859f004a166c0b2818b02ce1b1c41c82b72b3e21a2241c0f71101085610a8040875719dc9ec42c581ee21c409682c503e60eac03381e70236054c18b837912120e340b28cc88757079c0ab887100ce079c162811b03e216540dd8135032e0e0c48783ab06f2198c15d43ab8a86046c1a6837710ca242435887bd0c9e1574241943d05fa0eaa438c067025a0b140f881ed10e2471c07b888910e922060f681ef1102085c443488983da03dc0f788811f0e1014443c2111c9a090479f488183da07bc43fc87710fb0904798887984263e8243bce3d042639ea43ac1b703da07bc61f892303fa545a438d4190236054c4368377056e0c4417480670b3e166c05893e70316059c26588710d8e18ac316839c90e304b416281b70b3e) (ReplayFast.packedGroup 6 0x170c11083ea8003000457c45bf800216fa2c1c00111e5160600088f68acb0004abf4563800237f22b0c0010bbd145e0009438846b000411a4503800255ca24cc0011b0511c60008df088df0004abd441780023332208c001294d0fd6000957c87af0004abc439f8002484a195c0012b1904c6000813085430004323421580024bea084c0010211073600092b4838f00045e941b9800247da0afc001233d031e00090ee812b00048a0404580021bfa021c00103990106000957d258d00fe23e92ce80132d1c485400789aa32ea000c583012a18bc3c682a10372057c01a804107ea388c3d087c90f4e1d9c3a3879f22121ea428b81c7075e085404a82131b2e0e7c01f80c708ce0f541eb80070012011402180010832105c48e81430b0205742bf8cf5012e129c30f85d1093213f467991268543010410980c70542010401f815f006a0fd4711879f0ef20ebc10a8abf065633d412282411b7235dc2f28cfb106a362c19191e2865701041cf83cb0372057c1d780950c5e1594230832a87eb057c02081b9075e159421b844708721d046848213073e0f2c195c0f7081a2112150c0950c5e15842b2884b1be9071e6b3815e837337ec0e381b909aa37dc0e381b902be0fd410a80950c5e13049468e031b1a34c431a82a10a064dca0e3c04104260e7a0dcc15f07ea071c0dc80950c5e1e346f541c7842a025437485630dee15946088c9d038e198c35482e9108631e20e3c5630aca025466b88170e16019c51c81e10aee1fd463c879b0f0106e60af83f5012a18bc2b1856108e211bc20888150f4606e46b4855d12421c14495881f1b261fa43fa878512462b2456386b51212071c2b186f705c609b413e832b1529248e0eb81c70ac61bdc2b0850919ba0574a728c4905c609b413e832b18b9248667185091595207e17485631b261fd43cd9415103e2a7a484ce1f1519207e2b186fb8a12320a0dcc15f07ea071c2b181b90df6324c0338a2f02ae0ba41d48c708df7057c1fa80950c5e071c2b181b9103e32ac2ae86fb02ae2c841748c6706da35aa40fc15f075e35223d1c215012a18bc2b1851d17fe30243858a8300ce27dc2ae87a315ea025c5b3481582be0fd42388411042a025431786e90ac61bdc4848c090aba2bd460e8d930fea1e6c35682150ac60ba4a0a8bf08823057c2b1856108821044653881519ba158c2b082151212306240ac5630ac2025438585090f462b1c0338a4282bf025431786e90ac61bdc2b085651a26057c4f1884b08b612fc02086a5102a380c6ed8deb1bf637dc34684d5198e33742088cd6902b1ba468986f702be025431786a508b600ec2d983c90ac6207c40a80671ad2121440b4815903e1ba468986f702be025431786a50082116c2b293ef102a241e3468905947e33042498a34902b0254317815f097e278c68988151bcd207e48280950c5e057c01d84bf1c0e344c70d845b0b06085401980f72b1e1f7c93e81751b7a35f48969123103d24160af80950c5e278c6f085650ac2212c6f784670082344c70d845b0dd21bdc3528d1112523304347856b18dd205626a8e0e82bf057c6e74761a6f2291a3a2c17b048a1d823a0c0950f1a18ba0afc15f0aca158c1f893df1241057e68986e90ac61bdc3a0815f124d12ae27d8bfe82bf344c6eb84ab02bd070627d8bdd03fa30e20afc1c70372055c68982150dd21bdc0af86a50a39057e68984cd0952241469382e90e82050c2b2856327be371c6eb890719de08540e381b90ac24d4c6518cb1195631ac0af85ad0ca5057e3898101042a025440a881b0ef21d1413c800502be0d4c35d81c11ad51d0668986e90dee1a943a048178ac6159447647419a26375c48382150ac6159402085a50d1a194c40b871d124624b44978741158924be2488dca925b344c6eb85a50d1a241c10a8653102e1c74491861d0aca019c5268dca9257295c2848b409253025431785610aca10f44258dee924f1a9498644ab8d1a0102216c55d0bf50a862d582a0842b160c3748d130dee1a942168215052a572c255803e8f5f007c11d4215842a1ebc6d982af1a451ebe10a87af1b0a0a5469247af853a160a1fec3fd0f5d14464e384fb1391085628880950c5e249c260892b042a0a942b185651252475469984d51a5124ae17e830305d2071c2b181b902ae2a7a494c2a51a39249e15282a71a811f365f9854717f10a8615091dc8a2b44243e68514924b154c2a38af68fc700d49d7879c8f5f135448687af26a914461528d36812b14440fd8095073e01020a2c5890fc5025628881ed012a249c49283c70082013422688cf028a0fec1fe8dfa924f02541dd85630aca34b428849258a86344c26849238a2e4eea490cdc707f2372a48fc03515d9247601a811f230a0eca486c4d5226505160a285491a8922d601793588ffb246413046fb8ac6148e28284fb195914460208213007d136e00f84bc895b16ac8ef942688db078c27d866d1169087e0668607043d070626a846709b611b43fe8522812b24340e080950ac21444256830912390c1e55e8c7515360c1c5f645118df6144404a8561123e242633186e90dee1a92288c909012a15840f9851091c328dc2a38a308df7150c04a81c10df6248438581b90ac211ac5c18d1911c212b2490c563157224845d68dc114d524862b181f31812374454046fb812a)) (q (ReplayFast.packedGroup 6 0x2c0c1af8b1a9a130e3c2d08a1f054251fa5f0c1ef066a0c845f0827d15761bb450f8347046624b2683d14d273a1672540c51d0a122a02303c27d0626198c8eb424d8c0e093260ac38d06763052681c08b005133fe1208d8097df3ac41208fc6866b2f841c78ad1066a2fba1a0c38f027e1a0c0218341008933ee46b95851ac533d69868c8d2b0a235a5f0c38f046e08d42f68be0982f14741858c1699e704bc677c503057533ae5688045188b311411b82350b2e04d434241c999ae072263bc341073931363b684cc961b0d441b58b0c97072e0c626835f18ed335e1b4837506ba3152625ccd718da0d7c6254cd786d60d4462b492186ea2482667c3d705420af21b7c36306de0dc458d4ccd8bc217f2545d4b510cd2966a5e8a5915324c8455a42fb9ac20bec5458a9a85f70bec6ac4cc98a0a2a92662c2a5054e3c82655c4c108c5329e27384c898f3287c9324c73838606d40ab4c7181164cf2612c381184a0df2637c08b0475319e25b84f098bb1c2434e4abd957a0d2a623c3d707ea1332622c33510021a125a1c2b102211d563aa85530a8e2d0a087c10f226d2aee1c68045012b025455d4c398df2071427a499190e22642067d2eb135e4dbc0678042985722943524339867214bc9c34c2585620d2a610c5fd2786178c0484c1f9dda40e473a902f023e40f258ac5531629306621c8ea497a716c44ce4ad18bda2f4a558d3e515a214145584c158086304e083895298231b149f84c098ac21b1a5fbc83108192fce1eb918697e318244f149b3802e26ca5f7c04317c30b540224bd3866e08da5e0c421221913b6276847700852ed602a8208975f287c0224b5b862619843534b4785ca0b9c158832096835104706866106312cfe33086a49643154c8f84af98c1e091c0db83910e2a22940224af78622499257ac15f041d2b2e022815f143e083a564c247036e081ca3388f483d707ac18f82d1008523e687b88f923a91ffe0cf87fe958f04440144ac18dda504455ec5e115771afc2d04ab9a55619fc2d0437b8a8e0dea54acaa709fa3212546c55d06f9295e1f085c8949b124c6374a438b664f0a520c4e9008528f60ee89c085130a241a586c30b4128e61c885bf22d524a673b868d1cf50bee49482fb18550fae2df83ea943f1a0433e85a09417091c0db8391045e0cd443880428a23352c2884a058d7a22b429f496b807a25aa4e4d165139127de12381b70c2e184c4f1c8b32881273e2f580449393127451e49c780864aac0a049bb8d421a8c02249b98d0a01124dbc5e50b4126d61dd85fa9367007c0a0485590aa461a4d8c04506960a8434249af866a022c70b49ad8c961b1a4d5c95b008526a62458b3c89db015c276499d8ac217da347c99d0d1e424434890888d1f1a3c34a908a934f07940ca49a393463a0a1fbd05f2a5241f41fb9062934b12dc08849a3a0f641b477f811f20ed027604e809b13a1268604b8b0e933f402c80784392021267680c90170d1a404a4cdca0d06be28724ccc5610bf9265e04080b4932b1714aef42d983f6031415082d9132715842d0499182d2010a4c7c20f114e21d4021498d891628524c5c1bd036a06624c0c98b13022c3a4c5c36b06d22ca24c4d54d191d1eb63d684a6930f05040214985a032260e1578ee492ab255483f40b7807a117c05b498186ea31b24bfc15502a610424bec15512f7054c0214979a6ea457a4bbc411016d13869ec86ab0b62229207cc8a7008503c607c80f10085137e3f687e90faa1f7426f84e10db6069c28f4975809248824b9c1e7065925c677885671de525be0de81c3022125b6331838092d31af44a5496790e2450a4b2c4c309e10bbe1778b5b16be0bd428e478b8f16515a4b1c38128120aea4b0c8ad0a79257e8ff893292b3127c4ac495d8d7a14e2486c90d26f9051e0818be109aa051c39f495b820e05024acc48b188d1e2e3c5849317411bce379853e92af3bbc25f8ef2895717fc278402d89561472001c02d279e000a4aac2af1dfd254e150828e92a3065c1be4935926a122c49a849f1829253e60f8491182525363198fe0929717ac21a4949868208ea4a3d381073d25165028493186d250ea498a10928311d4397c4a1148111d651584931949029e5e18ba9177a2d6423a8b7e800b01e40be802d014e1cbc00245158d7a14fa08fc10302fa00b428a873f023d012e2c8804d0096006418c838f26720cac0dc833f0521243691893ea8f9f0fe426a81030c661f3c48644ab8a0a12aa258cb6f15ae12c45af493f81a200a425e80ab127b22b42128090927747ac157829d200511b65d38ba9174611b45c7493992720a9414b8eda92733bb414e8fd4926f109429d4935980212445fe493397822e9c27d8ba29263154c2a38b22925f05b4496c169005113b6276928492570234219492985e60c346224927a12642c2491c137022124861b48bf8921713f4a7049098a0e23de25083ac91e70e3c0998042919735d41a2484b91964f1241ac1e70429207e0f480d30085108e2598422902f0f8420648158966155c9a147db82ba1c0c1ba854d0f4747f491b92008f1b0c2ca034741826a055a37fc0db04c1015602a805100851bde0de916921ce184423f46e98986544a35ac0fb00851aa62d787da8c8f037c8da462f8116010a30fc683027e1dcc70c802901a205b402145df8dea) (q (ReplayFast.packedGroup 6 0x4c8461d441b88422fd21e8c92708360f4484a83fb2151106ea9883f90835033e16d813700c2350421b805b028603cc07b80fb04c6038c09a8801019e0e349b193831ba60df414a8175119a4e3422a80311a1a00a407e8865076a1e9c3a38733022e028403c8d2a90cb38546e942dba83204dc033833100c2016c07b80fb0c5a18ac16d85e326ea17f42c4886507061a1448793e3227e0df42ac88cc90cb04dc033833105b6178c2fe85a300c23504131805b0412050c07980fb026a2004432838d26c6374c1be829502ea4e3401880c9238229642238aed1a5d296666b8bda85b72fd4131813700b60824033806101e603dc07d862d0c56187407182db113e4dd46a091e700861be46e9938d1bd2506c52c937708de032464984fb1931296602186f91a4a2fda237cd81124e2c34120953107f23ec219cc46f2b06168216dd36f0bca2b4402293750bfa162462241378c5a18ac131813726a24fb4925890f0b0a17140af8ccd05b61144206833892973e841208e7a9117169c69643059116156c17e83051549156e67a851c86833edc1208e9a86734f544a5855b227e0df216dc263026e4d4407d80f30c5a492c0af804d041207b431580f70b0a33341a08d8d0076118c19c8043176a4fb4031843715a20d3430e80e3191a360416d8f9f206240ac3dc903a85b715742ab8d1314b22aba09bc0f301ee03ec316862b05b617c42f98a8d08a21154685838f004e287c5a38581037604ec09b813f1b4e16442e48dab00c63634212918306660b8431b87b09b63084c79e82411c9536ae5a3813f026e355c8fa84129b533f241208eb49b4f287c55d925306f936962f988f5157619741bc4da188aa114411684c907ca36562598b849a172a3407b82630bde20cc18f887e951b0b6c2f985f101e603dc07d862d0c56098c1a08a8d007636540138a1f1a15366e01d959c951b009c16d80f708c6098c315862d01f603cc1a08bf50be617c46ca8a1f168e04ec43a813f00c60fa42e48abb1519365618f883304c618ac31680fb01ee03cc16d834125d621fa6c7c67f0b91271e2ff94632b0619ec47a43418be617c40078017003e0084686936f18e22b440678045143e271c4d9867f11e90b6e1a085b327420b6c07d83410b66018c205802700ba03cc07b862d26ea290c2fe8d0d0b2e36340148c670d0a412c2b04c678272319a2bdc67f14ad0d0616d806300ba03cc07d857b071e009c6c68341011a010c09f85e30bfa16c42c4801f26ea017420683ef0ef7109c3bd4d8d871e00a443a8d8b9b06010a1a0cbf50af60b6c031805d01e603dc07d862d0c56098c01093751a1a4a441a088d89b0f3d3c10990269b0b085c1088f8c99eb0c3c1858a7e8af70b6c031805d01ee18b4315941926ea36142f185fd0b1215ec9de84330fee22b4342913f06fa1c762ac92528af703dc07d82db00ba15f4419831f1b0a178c2fe85b11222168c3c483f101e618746c3871b19ea35ec346803726561e8438e85d703e615ea67ac08d003e20cc67a83db20964f8c41f84b31062131c29585809b0f103416d4d8581f60b6c02e857d26ea506403180f301ee2fd468680291b0610341f781392096010a6c1c8a702d20df2686c091114e05b41be457d84c62b442be4cf5828235a46d54bf7808621946d08da70f5a36923c4cf99048239c238cc5af0e3115f6316862b04c647e49b780cf17ee011216dc2db066316cc9bd42db84c64f5497580f7069a33d49ba82db06420ac446b8383121e4ef42be42db8f1233d41c7954301e603ec68682db0b022d1c666833303760df48c0855921fd0b6e1c782db0662010a686d3d519ea4dd4a108383121e4ef413192eb01ee0d342be4cf584c64f54975954301f618b4315834d063e33d448793bd186933d69ba91e717ea178c21985fd0b1216c467a829310120e34276913e99eb0aec60883788f13098c9ea92eb2a6e550c07b80fb069a01bc027890f277a30d41c78d0d03721a0c198857d99ea36043c4857d155342a41098f708f13324c64c8aa918c604a43c44d81924e0f4458682411f690cc6341833106fa062c0b38412986b03dc131831f106650048148bdb186a3264554877518c5087e0fe821e9afb183ca914d779a8223ca6bac38d0085305e8768c169ae7182c304871504c64fb407d804f24b253240318c332b3e35cc2c6811b21660adc18c4d738dfa198430f8b408eeb07f43ba4d67821213326b0c37d070209f41a54d5985ca4d9c1734d4b8472022c40093d48e5716a401785d70e56028248bc235064116ee2dd89169a5334a475749178bae245c6f64399873232425dac1bb05a22ed26a4c98102ca312a6a3c87510e20c7a5dac31f03d22ed26a2c2b51a7908d60f7805b02a6010c11a808b125934366e28d0c9a83016c44a8d37925e0df2699cb03189601744554d3186f20e0419081530a2d34b6a0585d687332f6c6318c9b233a458c1cc4d299c9a1eb47534d27987e019c4194d2587e2444caa94d23aa220c82690cf3508ce3cda68ec3bb1ad11ee623384a70f72359268cc30f06122c6268bc5090fc91eb639684670f59344e187830918d51eae2ee87aa9a230e041be82b118211eae03e84670f561cb2687c1b90086054c9ab4d0da7aa342e43a8b4699af07f461a45eb8bd61b1a58dc87102ad2c36ae383f907fe3a3a581ccd7161a) (ReplayFast.packedGroup 6 0x6c925862b12560af446b85b117c217f447e911516063ea441dcd690b7720ec10985bb1d151eb641d87ad11f92b46262840c925718b416682cf04fa010c2b08581115a1b1a3e4c11b0bc61f2c1f982bf057a0b3402142c580c6017400380f700262abc9c7937501e618b408d82c5063e0afc15c85b10f9617f42f285e10ac21a143e4892b1b36130c63384f129f600a2495cca708191f262af8ddf11d50b16031805d000e03dc0098aaf26ea03cc07d862d02360b143e48bf512552abe1c6936f160626ae68082411ae124ae43688a18c5a18ac2d98a050cc6132cacf804090db10346fc8561167d1f269c793750236178c3e585fd0b6613421f9c8ad12550b1608d855f0d26198c6a188ad2b3e26ac15e401381ee03ec003811b07e60b14436826326ea492c00980f701f6001c9ea92eb11fa06549ea83210662098c9ba924b0c5a18ac0dd816519be059c16f95b117ea479c1318833063e40a43e4486d84c6001c08d80f711420b149ea92eb2a860cc49c79375002603ec904930102ce21b4ad88bf5130f479c447c00708de32346258fa890db0c7c14982b8907310e4753401381ee03ec00380130def046c1f9c05b00c222aa009c62d00260e3c33c812d8ac250442fe40138026001c1319375249603dc16293d525d623f4aa18331271e03cc07d862d02360c64147812d0b621f2c2fe8bf5222a479c1e887c8825b550c35387bd2b161be495b83450f421bdc41c4013a6ea18b4003811b025a001c1319375249603dc16293d525d623f4198938f0c56046c1f987cb0cc22fd42f091e72ac2004c4dd883988de1f266258a591512267a1f9c00701ee0b14aa1938f01f60fca395cd4920aa2962009c26325d6001c00943f3857a4c0414942c581ee03ec003811b00ba018c455412d871e006e33c856116b5004e72f88fe800f006c0098007025a0c5c162896d0eb1001e00980070be2006c270831707020de4058816527cd0d061a083a507e63a7c1208fb8844b0e041bc80b103ce05941c6813b8372223a009c01b000e004c2f884e123221a4c41c401381ee001c2f985f100361c5431580131b3600ec1dd95371b8a229461585c91165004e00385f30be2006c38a80fb01e6004ca9b93d518560adc1c083790632059410a813b111d004e07980fb0c56006c38a800704c617cc2f884370d0e038c1f8805d00c610349f68013056e0e041bc8027044a26ec1eb83370aba0c641c081750c3a16846c685b700ea1f246d4888b0e563a5a3e4c83b0f92390444585671d6d1f262b38f73111609047e640138e2a004c61547b98b620894557400781ee006c003938f26ea50640308d410bb301840f4871501e6176435584e10d5a1f2c2f286f9113e010a2ecc31702a64d8c021457d851e362208ec5610cc1001e9c7941900361c5407182630c5603ec07987c900ba018c2be85b31b36290c66685fd121e0cac2ec85e31a1a00a463380070d5a1a4c37c89711b11001ea0c8d0d0052319c6c187150c560cac1f8937524964e3c343834d1a8630944dd8971021223342a180071b6236a2003c61d000e0474a9040078c3a21b494087ad000e090472187b91c89001e79a8d21000e3cea3d6c2130f5a09046948e9e8f5b3ef43d68fb890db187408ec11d10770e941098f390482391a1d2cfc304823aba08ec1f7074a20ec7218e4d1c92135408e483b887a090479b43a5842607dc5f783a50b763ae474f8e6b0c6a011c2de875b08ce3a9a2ddc43d107515f63e483f100361a1c30e857d018a4dbc6e99383271a33fc2dd886c8afb15f4315801b130e16c4557cccd1375261e00d86d100361c544c386ed0d491116224843b088a3a424c3c7c900ba03ec2be801b0626567ca0c80f300c616042068df917ea261c0468a8d9b0600a24c3c5e3008626cc8c4457d8f92017407980fb271e4dd4a0c801b075615f43e588d997ea23622bec01b07564e3c38a86a70f7a1be433c857d12e20aec6c44971901226aa3e4c01b0e2a1f2437694111999249e74982411f651f2600d871504c64f5497583310c560cac3e48581018a374c9c68cff10da100443fc44714b121b61208d788f93006c38a862b06560cc4aa180f301f61be433b87a10f9226ec432c4d1099a062c294855e8f93006c38a826327aa4bac9c7862b065603ec07995430df219dc3d088091b12198c355801a8f4306e44c344a783fa36b216dc38106fa082613e8af6826f01042af84ce819f09047e0401b81f603cc09b8061019e04cc4798d4103da07c400d886d238d033e01382db04c604dc02d820900ce018407980f701f618b43158d41019e114422d8bf524a625441c0838d24620a5402188010082054c6ab8421187e307c7ad88771a9a25c2210c24d1f0e307c82483fb205509361268c1f07f21014816424d8a0a13e462482f11905033e16d813700c2350407b80cf071a4f9c1be40cf819e0b6c09b80611a82098c02d820900ce03cc07b80fb0c5a18ac071804302a621c420d83e907a230fc12684630bde21fa126c3d1187e010c43880750be2115444f821b15a2512c022954f0cd221dc89e84550a860f440218123086e050c1a6861d27ce155c6238381008223d414a85b7049a406c8108d7f2039093601788690f4e1e8439987c90142129c0eb93fb084221944458213049a2f72432cef523ba3f6a210cc291882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x349c3d6476d800e04dc00985f10c56098c9f6876d08c617bc45d476da7da03cc07d898310c24f7c6a588ba826f03dc09b46f3837e1bca09bc013077604da2adc245047e3972297ce7f04823e9209bc263026e4fb420642e78b222444297802902d2460a0fac1bb012221d209bc06300ba019c07980fb002617cc2f88263000e046c42e813705820e3c50f86610b02007c1738043027e156c2f7929108c60cf43b682e111b20c8414a843703e921a601889fd10d107de1b48375152907d612281f503ee39041dc879f0ef224841098e6b04ee3ac2490ce4904ee38ea48bc2451d6a084c72548d9862615741b7888f924221fe1b78aef06d62bea2adc137071e03cc07d80130be217cc003811b143e160402e80630cc20b9c021885d00ce024422a819d16060dbc1a182cd04fa21fc270855a826f217403180fb07e2001c08d8137071a34ca09bc06701e603ec1f880130be617c4316862b04c6001c08d888f11b204da447c0f301f6046c3768ab9114a349c18f887f25d6022c447485d80c6017403380f301f60fc400985f30be210dc316862b04c6001c08d861d10ba260c2c0894b0cc2007c1738043027e261c2f7929108c60cf455d876d0b6e0b8494883230582260c7b0899f122e0a5431dcda30f3e1de431d8213210a09dc7f3463b9e8a3d9431d8274933f0b04343888b210a3a2c7f3886903e618ec8de8274930f001c45d42e78376244432582e693074dbc4d5494b800e0fc4033811b04c618ac31680130be603ec07985f110ba23644a58d27063e0e6209bc1371297001c08d862d0026019c2f88d1b09c104de18f813691b34bac948801f02da2aec52b87a091771f2447e485d8236229450f8d27063e1eb67a68213202d16ee1ae8aee8a6b0d441b48b0688df09f41a1411d8d4204721ccce6f04823e5a121c34902d2254c1a242359f56090474441379a4e21fa00dc06126de08d2009c1370036019c198801301e603dc07d862d0c56098c003811b26ea4e3c557924b048623cc45d82ad238e042c44c816d118a337a156c0f30c5603ec3168007023604cc3ec80410622461c2664243a6ea006c03382ad17ea479c131924b000e03dc00981370662090c237821b07a226041cc8d27133d11be47e87ad14b2349ca004243a6ea006c03382ad17ea479c131924b000e03dc0098aaf0662018407980fb0236090a156c26326ea492c00380f700262abc00d806700c2016c07980fb0236178c1f988010706243c29a41378036019c198806100b6004c07980f701f6098c003811b26ea4e3c557924b055a04dc5fa91e708de1cac44f85bb0fb2157a395c5e509c116ee08d88fd113e1eb4395804288df4dd400d8067000e046c07d80f300b601849c780f700262abc09b8bf523ce098c92582ad0662090e0a9823508de010c3ec88fd0abe1caa09bc5e307e61f2c02181530d55006e00d800712960c84131813727aa4bac009824301ee4dd492594210706243c9de85ba826f006c003894b0642090c07b826326ea492ca1081370b6617f42f2885d0f1104de121801b12960c8413193752496508402e813711b116ee19085bb06de156c43f45bb91fa0c8443f85bb2a8904de12180070236018c07980fb071e178c02e83f3008621d42fe85b304c6006c4a5832126ea492ca10938f230e004c316862b026d252e121862d071e19e42b0801b0bfa16c4368491182de05b43634661871e21d4014804302160b9a29ac5ef0a6a0b1647e8b030f91090e13182c527aa4bac198934f000e006c18c801301ee18b43308833048519869ea92eb06624d3c08d86ad09c24adc2f1866090ff23f4109894a858b001c00d831901e603dc07d862d0c56098c162883310fe17942f792eb2522022c60a81c7230e17f487185b30e365004540487f8036004c00380f7058a20cc18c878912964e3c8c389110d1a14741b78982858b01741f88263269e001c00d8319002603dc08d80e327b21aac27091910ce619d43e585e517ea37e4162911523c20d22162c61d05891e267d48245047e396a121c7891066001c18f894b04c6090c20188fd2a9e21fc43b4243a02639dc1218f9e911f26cc021483b800e32347d447c9842654aa09bc40d275a109c09b47ad9cbe0fda330c8fd08de26042dd8a588a6b17bc99193e2858b1eb447e8b030b75006e00380f700262abc1319375249618b408d82c506624f549758661003614d43e094210706223a29ac007023618b49ba80f700262abc330801b04c60b149ea92eb06624e3c29a85b10f960acc2fe8bf5222a261a29ac00701ee004c5578661058a550c9ea833101e603ec15e82cd059e09f4021858102e614d429784ce8cc3098c16293d525d6550c198938f26ea004c00387c917ea479c3308c3510660c7c81489808cc34dd41628007271e4f54aa1826325d61f245fa91e7249603dc47e83310026046c41d82bf0572198414988eb0bc2157c1a4846f0e5520ee00380f700262abc9ba862b023620ec33085e1137520ee9ba82c5000e4e3c9ea954304c64bac3e48bf523ce492c07b88fd0662004c55780f301f60af4474855f2a86567c237872b0f411f2608d87cb2b620afc47482bc858b001c07b8013155e098c9ba924b271e03cc07d862d0236017403182c500361f2457687c128424a445818fa9107623f2576d375271e2abc3e4811b0c5a) (ReplayFast.packedGroup 6 0xf246f99023207639dc22383f2883709341c7815f052a027c003802701c603ec07b80f300ce0174031841b086e0ad4021813f10ea0a2403a83c9209239dc3b0c02f0ec11dd6315862d0be217cc6848a1f0b91106e131809f049a019c0af80071be60a241e487b922790f261e48b9b061229d21e4c30b061e299a1e0cb571b5a2eea15ac8a71a6d09360af809f049a0ad4003802704c603ec079934f00760eec3ba8d4110ce24cc39b42b5849a057c04f8263000e03ec9a7803b056a0f241e08157026a24cc7c3871a8783001c41988310e350ad601d8263269e03cc07b83f100ce01742058d27227a001c01393ab078210ac0138c670052243c52193e31a1909360af809f049a106c31582b48837098c9a780f301f6001c013877500c2350443389331636106c9ef83d1187e44f2433cce510011dd6131934f000e20cc89e86bfa65e53ca15ac263269e001c1f880671a4e009c31685f10be644f49d588170b4219ec6d28ce5109e0df435f92aa849b18ac12682b501e603dc07d815f004e4e3c9ba85b10f964f0c5fa877523ce30d4030889f2b851dd6206805d00c64eb468680290bfe360c4d242c396aa2e445d98b770eea29aa126c263269e03cc07d815f013e009c316938f26ea3394126837d0586219c0308d4119d6200415d83331361219e0038833227a20c6997954f174e125c5d942c386fa03cc07d8007004e0fc4206806700ba018c69382c30086444455d913f0e36157caa593aa849b18b407980fb000e009c126883310ce103402e8063114e010c4188045199a1c6c9d584e9099920c6418868490cf0ddcaa18cee9063103402e806307b620c407c485d957e408a126c37719e6055a0afc09f0d25029e062815e813f029c04f802706fa0e340c3c1e901e601846a0897a81e3061c078409f814e217404f824c8ecb08541bc409f826a05d40f48007004e038c07b80f300b601844338d31119a1be414a84f3097e12dc6e9938d113200c403a809f0e621d946cb424d814e0934003802712660324433c1e901e622544bd485d814e0c5c1bc81e901e6054c10a44cf8c1a218219ac56b171d0cb635285f10be62292156c97306f1029e126802727aa029c42e8321063e0ac4156803b1b8a351c99c828111e90ab642e831f071e029c2f880270be6287c2c0824d04c618b43158321056218dcaa180f701f60ab4196837d0d7e1ec2196c55d08c60cb44a881bf066a133a42ec0a7049a4f5438a80270be217cc61582b70449029e1268331014d1ee69ba924a8bd7013c9ba83ec814f09341748263014e0c8418f863705620ab407b8007261a0fcc6c885eb121e0f44aa045eba7aa013c9ef83ed17ea163c6b74335808a0fd448085ea814f1c5412682e904c6001c31593750f72567c35283830cf2243c1e880a7289e2e3c4788b9e855b23bc46b4289800e4eaa126c289049a009c13180fb01ee03cc033805d00c60ab418f42c382da2a32156c62b0c5a16cc6c6833505863432144c24d000e03ec07b80f300ce01740318d9b121e009c144838106f21b4410a84c51aa90a262d9871505d20adc158959f085e30ac37c86750bca17c42f188a11a1a150c25f80291b062d0c144812310ba0ab42b587051739217642e8a6b09fa2eb242ec85d172a13f4533485da5ce1c4c6b58793090a20645de9211170d0fce5358bad02520fca3b6c08d00510fce535886717210ab6156856b1726299c242927a8683182c5f8424d849a0de41c081e702ea18b431583f105d2001c01382630c3a038c07b80f300ce01740318d31042a0c64343812305a20b346c683350656304403a8d0d0d7e0d0421b845511ea16dc1f9876d14e2219c5ce877b8a8e2e5a3b6cf85042643621f9c3f30ace3dbc44588691d5d0fce7b9888b10d23ada1a0c62d004e4dd4560424d849a17cc2f8806300ba019c07980f701f60adc316862b004e098c615831f1b1a0cd4686845528f90ab68d78b90849b098c9ba924b271e506415882b70c5a18ac031805d00ce03cc07b80fb081a093418f8d8d066a235c00f8d0d0ef64eb2126d37528320adc031805d00ce03cc07d842f2b3e0c4c37c8df917ea178c1f987a1003e08b209bcd1315320c2c559401ba146427474c401380724d5c4c88028800f03dc1568137002617c4316862b04c6001c08d80fb01e622ec1a0845108b600ec5fa876d10ba4dbc97592910116352c41d93d52332309c479804100360dbc395824d122d217601d811b033a397c557883a8edb046c3b6819d155d0d060038013026e0ab407d88bb01e617c4131834123f24dbc6a593df07a10d060038137055a22ec729885d048a0d0411f84011cad22ee6a4920913012176156826327da397a210c9311652152465942ad80260ab422d845117ea001c4c181370be218b43158263023603ec079803b0eda20ec4c392eb2522022c6a593d52462071c47980410036132c3959187052a108469395272a9e159c80a483b809a492c9a78dc50b22057c4798911115a00a40b486c68edb013c6cd91e727be177c1f58591231a2004086891111310ab607980fb026e098c42e934f055a4bac04588f327a90ab642e8263249616dc2c8934f0026001c3b683f7130604dc21b861d0a5e54ac4458687042e358c1cc82ad10752176003876d07ee03cc07d813704c6046c45d92eb01164f54479801b0e56)) (q (ReplayFast.packedGroup 6 0xa24001834d000e03dc2b58543033a13960df84b1a29a1e543a6856b0e264b44258931285df013428c41bf94ee0db4528411d837e0e740b28c08815f1dc46d6409f813e098c17780270239027e13193ed000e139404f8b8f05de02bc01392590e2a19dc064959f10a63dec39588f509160f945c944e5815e0bbc04f802704c603dc08e93d505d2009c6cd87150ad6150c33b80c92b3e1cac6d08462899f2ea41b68adc88db16cc22885fc85df02bc04f82e905dd0fee1b3836515d50bbe00382ef121e0fec5c78b951726122ca0f43fba29a0eb43ca874d07f6122c536930f176d0fee534930f17450bbeaa180f301921c5495b8d9b07064f7c35282ef0e5502be04f8007064e009c131811d1b3602ba1fbd2a9171d0476acf95631ac6071408e40afa7aa03dc00383272b3e000c1a6804f00de0fdc0df838d1ba602bc8e08b0487ef0c9c33b8715004e1cac3318da107ee0c62193c15f09f2141c5374225862619e439586d0813f11b40138263013e567c06483fb1b36358c08ed34f044a363c08e409f81e603ec23682e900060d3413180070192133c487809f14ce2d445ca8b9303ba0e2c09480cd26261d243b887251b5a46740ac832703fa086c0218b8116e60b341a144cf80ba1c541748003000e0f2c69a809f14ce2e540ee81291dae4c4c5b987490e960c4c33c832b0fa620643688b5f0d62139432792990dae2e7489f877b0d99027e031805d01ee03ec001834d000e009c389914d03c615ac3ca85430e9a067404f814f25a212c6094817f15c5047638a811d063111b638a80070962299c27e8d43172a55b41fd867708d912c612686772b3e350c1fd846d9b3614821fdd59f0cee1c540138817081a0f6c6b985b110a6264a19aca6d094e298a126c06300ba03dc07d8003069a001c013809f09fa2f0c1b688ab15c5027e1a68a7706da22ac52840038962018403380f301f611b4001809f000e009c1318335049a0e3c1ca924b0b1e18b441d43358962019c07980fb08da000c04f8007004e098c6ce9011202e0e549f6924b269e4034340813311e60fec3ec88950842257c19a44b181ee027c001800708da0f24737901104c6038c80b84b12016366c1ca934f1ac60a2480944b18802111c01885a71bda1e9c39980a321d201e47cb85ef201d11b60018715013e098c1ca924b0cea1ab21cac7ad042e08447b5421f800e1afa086c70d0729012e258851c8007043448780f70096027c003826301c6133c174821f1ac624cc84490792a4e3a1c833944f05960fec21b8f031fc62e3c2368ba902024c54001421fa69e087c7b183f32a4d133e08680f70096027c0038067081a0c7c19082c11ac60a5414490892a4e3a1c52382cb0ebe3f8c3bc82770dd24202086c04f04c64fb407d804b013e001c013810d06420c6c0338061071e549c30f8932821b133c13193ed01e603ec025809f000e009c47f8f632a4e1afc4998311100204348f3821f0b22170c1ff918d1ec204242618899057a05b4149410d97ea0f9404688990216043415e918d0c7a1f2a267c40b07e20a5413193ed013e001c9608f608097012c18a815304c64d3c03380f303d2027c003802711fe549c7b187d900860fa4487821f07e710141fc906a87d3019c38a9259256e011435285610c7e1b1c48882c382d2226210fcb8f16a62dd410f8ba082bf29a427e8ba2825b2d7c5b7931515ad012e0af82c32a864f541c78679062604b438a86a501e603dc07d809f000e009c131862b07ae23d4025806f00760bbc1f983e91b420fde655912887e70fdc28c81fb0d4d0bbe48783e523ea133c20942c3871e19e409680f301ee03ec04f8007004e098c071805d00c60fc421b87150cf21a941c786870c3a18ac1eb88f5077616dc20693ed0cc23d8403a888b1d1600bc69c412d8e2a04b20afc715004e0c640af85f30be2198c615415f813e098c9a78715000e009c7b188ff06324dd408e959f02be513c2f5890e844b18243058b4082bf018c02e831901e603ec38a809f004e18ac47f9375023a567c0af8043114e22b4020855f0995057e4ad82bc813f0b0c112815f013e0bbc07981e9004e219a177c263269e001c1778ce500c2016c03380f303d2009c15a8801126644f2161c2c301ee057c1c083790aba25ca161c09f02be339407980f701f6001c11283c9004e098c1c0837902ca08540dc82c3027e0a241f9897910ee553c2238d87007616cc610887485870e041bc816519ca0f249a782c310ee553c2238d870c5618b49c7937518260cc42d989990dda44441a58a43081908960af8225004e03dc03085d91a824f9c1c045d980c203dc013938f1a824dd42ec46a7971e2d4c5b08a6917420bf40ed8dad22c60e4a112c775013e057c67293d52a861b0c112809f0e2a19e4353872b804e4e3c2b085b126ea1682361c6c3044b009c11246c3804e1cac9c783790afa1b0cade87bc8eeb027c1d5871502be009c07d80f300ba339435686ed0ce619e427089710bca362220dc8f3011a2262126d51517360bc45be415f8836093404f883102be009c13180fb01e600ec4338dc51b361dd20afc831049a057c003802701f603cc43383c90836001c013824d01f603cc433809f086e057c14a86bf10b920c620d8331049a009c07d80f31062219e0308d76906303dc20d824d02be027c13180070d7e) (q (ReplayFast.packedGroup 6 0x192c05744238d82108a0b7c16f126d1f961c8881e8fa7009c47a413982723842053c1fb014d1f46001826489af153426b47c18bc646223d6c60310c51dee384920e80471c14011477783ae4282065c1e101950e261c494808ee71a0c3b94775a81a224a3afc47d27d91d5e3ab84931982142455b4757938a142451a4751949a284a3a7d023226240c23a5cd7b204d1d2615482ab1ded1c9600791b08def05345cd46e9969e450c16d4583810e160a36bc31124991b3626684d10ab212f2365ccc526911b0e15d8809057d1ab6007891a8d4f1c2c3828c8e888b006c85f8ead0882428a00dc4450035187e30f8c628d3b0c2c1848ac48a53157c29484cc8cd7503445145158a8212fc28a4639912e142428288848c3f141463a46078216010a1cbd2e9072d0be658c82f915f917662a98c9a8b3304d48ff86f9067115de73c843d206514860ea85018e0e56ca272ccfd1e060a747f144b18e0e4a9441744a7867a0af224cd42519922a620e0c50503810fee5eb81fd18610fde264810908250fa662684d087b32bc45f5836d1809026638280990aed006e00d909d18310f0655c8044837f2dbc0df8b5e866b4a645ae42eb979e0d545c542898d86299a0bbc3fb02ed098e56e8ba9262a2e3a126cb4f03d2015440f915e843f07b43768a1f018d0476499895f0dda2ae2057c333051902a619982b1082d01ce0b3811c80970e0441a8378800f0c241788a62800701cc003804b043e02bc5cd8003004e02a45c785d5049a2b6c07b9346849b0d342cc421f800e012c03980af173614140338b8e815f001c025807300060d340af8b5f015e05de56d83731739052e0b68800824b23cc50f84988097052c0398003000e148410f812507f605340f1804b06160e6c2b58795104602a426785d50d921a6c34e86cb0cd22bac5bf8af706a605da10fc14b0006001c092814d0a0a02a4267414d95d20db45e7407b86a601ea092c073024a000a0a5c71500e6000c00380a9024a133c0a5814c837f0db456b417784fa2e320a6c3fb029a04b40afc3170d25053617482f10d5a19e4a15414b800e000c38a81e9004e13e42ec86cf286219dc356831711aa12cc1c680f307d22002092c34d015f07a407b86f68153019c039409f86120eb2039c007015204945c78a67013e0fdc0398adb173a0774131800716a2000c1a6870522aa0dcc1b080af0fda2d7c5c08b930e9a243c6ad93ed0f822dca039c007024a299c0ee80a907ee2e3c1318b51013e000c5ce8705015e2e4c487814b27da2e6c039875116e650845ca40af83ba122c1ec885b172a1fa417580ae82971c540038125173a02a41fb8b8f14ce027c001834d04c6243c1d583cb27da2e540a582f706062dcc5af867926bd052e09481dd28a63b5c24b8b73172219e4172855d03764d12092c14b297a02a4092821f000e0f243668002829702a4092821f05110496054809f0006001c38a8125186606fc18485d9096214040af41258e2a000c1318007024a0c2417e82f10d8629843038a62824b027c1d58007000604940a580a9069a0eb40a68ba3092e2eb40589474829b04a43a7414b869a1b0c2b581650a864d1412641258152027c00393d90cee0c9a054c09f000e04941e4814b1736299c0548adb173a1424131800716a2000c915863906c205dc5af87ed17022e543bf944505d64c445b940a9800e052c092809f173a001c53381dd17361c2c284826316a2000c1a6814d2b322e4c1758dad0eee1fc42ba80a90a8645f45c842eb83f607f4a108b72829b001c53381dd1736142400187511729052e092809f029a0a2400383c9229a1e443b8879510461d342b587130006098c0df82eb0bb256646f9814b066a2d645de84a716fd0cd61b686cb09ba2b62175c71305d605fc5748aeb0d964c2a144c00707921a9a126ca770a9e29aa0a6c0070792098c9d58df32b3245343c887710296142419a8a5e82972d5c5be81fd0781049604f8007075604945338b9509fa0a240a68adb173a052c1264289860609363498b5e829b0eac0038b9509fa1c54001834d004e098c34986ad16be464438d929925f2229411992ea824b027c0018007024a09340a683ab09c9093618482fd0d2629820a6c6a7024b027c1d5824c813f027c00382891736187c5c785d514ce087c18f838f05d21c2c0ee8a91172a1a0c09f81250dae2b6a092c00717362e3c174814d024a2e720a6c1e701e6010a092c1dd0baa1c2c548815902ce2e5c2a3850d0fca1fb43f4866b0e9a208c3ee9313029a1a6c90081250fa2209230fc0070512299c04f8b9b063e0ba430f8adb0dd22e54341813f0daf2e74131800716a2299c5cd800306b20d843f48b810ee235640fd93ed1b5a1b5a374c007173a05de09481dd04c6001c5a8838b00060d6459087ed0fea05dc3ea8757286603341e586d7921e2e4a30fc0070512299c04f861f172a2e740038b9b03ba14243a880028d8729dc1aa8a648513027c144821f0006001c36194bd05d21b360df852125a215ac0bf8ae915d62b742ea86cb27c11b0e04f8289043e0ba4353c003069a03dc2b5854303390a2604f828904c60c7c01380fb01e601740318d63063e04fc1c7832127da235c140892a8c7b14248d6461f863e04fc1c780270c13079c079805d00c603e22eccae306da2f0a290c70d0e0e2f3a144c09f05d2) (ReplayFast.packedGroup 6 0x2dac3d68b6483d726c4130808f03d611f446e412d829e198c0a783130056018c025812c84ef18d445a412da88243dc079800304ce098448c804f01e603ec00182670d4a162409682bc844b194c9b2894c83ef206c3d283b11ec104b608388808153111c41c402b809e01a401c802b1c021c94025814f1b3609ac13287150c5602a418c86630f8255b43f3847d07dd02a638a861d02361a1c1f882e9058219e41898225065620bc21784370be618fc2d08dbb0b6e171c1ee80a91c2e0c8c89f833d082612f42ae812d02ee20c40898f60825b18ec096887f03ee245a054c5c70b6e0c4c21b868705d209848bf81bd036a070c9fc819512e20c8c054822b82ee3d844458e8b1f5a08ac83a40a9815209dc096c825025909de3c481f710fd02a6a9388252a56044c297404b829e366c02780a9000603cc07d806304ce012c18c90f7056e510413089af0086359c26689870f41012e0018267048e06dc18982771362000c1338379009608bc09f82cd04c109de168804a8153053c013872504d6380413287150c5609dc2f985f118562be415b92d501520c648bf862884ef013c135814f0e2a009c13287251b364dd4112831910da08b423e414f829e366c027826b01ee03cc07d806304ee205c190831f07e2235c1b7843704ce091c0db8321052a0c7c17488ef04c21bd41668661027e35642b184630a860a2416243b796061daa162c7892a4e0edc7bb886685130b1414492771ec123be48c81eb0b620af246bc267048e06dc13588ef0562235c1668261011e17341109488902f053c133826b00c603ec0798321063e013c4ca82d10086205c4a8d5130b621c5c4ce4817848e06dc15a43b3a77211f2166d551299109de0a785fa83d70b340838d030085053e4a881eb000609943078437029e013c034803900561c940138321052a0c7c1608d9b07e218b42f985f1199e22ec3e988170b8e0f744bc82b322fe385cadd8b8509823dec9d58f631ede0ecc3cf8779131209dc1228e669313091475449799c020fa24a8c1eb00061c94190831f0c6e0ac44208637109d23b62258ea09083000c13289c106f914364208a4a874f2a7c27d8aa4829f07ac190831f05d225e415982b71b36000c392804f00d200e44a886650cba51d4a5e800304ca183c027806900721c940138d9b0c5a17c43e988bb0b8e0f748bf93391c2e048cadd8b850a8623b42b583a7029e1d343f6850d131123b6288849311d918ee31d8f6092a30f6c09f868312a1270630780270c5a17cc2f88a1f11762aec253917e92f307ac0018d9b099a38044bc87b107d219142c04979863e205ca2f87d29013124c5c943a79382124c54e4281837620220f5c0031c021c94190831f1b36099414082b3056e27140f588d70cca0e9cadd93750bfa385c8b5872283d72714140800304ca09640f585c704ca094c19082b7056638043928027063e366c332865d12f21684264911502e642b45b6847d23a927161908281056e0acc0018265009e01a401c8725063e366c0ce89c511ae1564ad8937508fa52224e2c04f000601a401c832105020adc0ce89798b8e1c940138d9b098208b44d242d58322062c021428180060994307804f00d200e47008725063e366c140897905aa04fc4d9c3e90b0125e60018d9b099a1344132804f1c021c94432897908fa4dd41f7486589ce539a140c26506420c7c14081b303860b4409f930104c24f343664281899a0994190831f10ca26cc14086cc93670c7c2738d231ab227140ca81b5136527160de89b39c2e0982432c4d104b2544c43281910085098e4c08262936319e433049ab83e2229a4d2cb1727d9267e2c291e8932312145dc46078052041e0838606930f13a420648ef871e351c6c580288e3b000c2fd44d982ce1c7221fd02509b223bc21f8e7293072e9c2e88ba492f73bd414e8fda92f313342688d6f0a4a4ff2085d4c50c86042c0838d7505190c0e28e85d50ba23002176c30305fa0bb45434973953a124455145e78bce273a4b8cdf908aa33c426492d90a4e53244dd495f8a6213224adc55725ad254689492d9129713045c24937aa3a52342458ac29263548cad4492ba3021682490ce930886426248dd1651466124c65f4911aa76534a220d0a508824302487ca851bd924061958af4847b11ec23c92f5036a070c11e48ffa7a60c6247ac5ed0bd226ea417c38f0cf21582314c6a3105d0ce63148338910b22142f748efa04a39c2019c037006523ae2a88b2891b317542e98c8a899f133c5c748bb871e2eba455d07b1d5a05ec78e444188823aba451d3d7229522869ea8dc50cd5225ea3287b0912738846474885a5ea445a003c00716e60bdc53344a78bda4b54253823a806700bc0198e2c8d4b1bb437186a48aab15545d848678ad62e62177c02700d20bbc2d048638ba617545a4485d8f96118a3b1c46309821d8a293c5310a4e118a429cb3109222caa41dc5b308a24dea31ecb310ba22cca144c63d051120d67028bca906320c4154829b1dc120c67f3829d1e0d0ede96090a88227169c08983b6905f1a842b088b2904b2d9c27e8a60844b1c541c78224903f070c14087d2901306cc0ca474585521d12360c487248d0dbe08d88aa82ef0dbc0bb421f8dca087a236c5e308d91936001947889bb1c3426e44ff8c8623aa246c48d09fd192e2cb864c815f)))) (q (q (ReplayFast.packedGroup 6 0x25e229dc1670a7525e637686f507811dde5f58af10eee30124a5c0650052256c4a5811092e3118c2648531082525a618b802a92ab1bb437a86f90781254697a90f71071253e188802a8863178c7058563086111162228954929343dc2064355977a2e4c1aa8b868ea3153c2a28c89061a339a34ec69d18fe0c3c3a847af8116252219ec5ed067a1ebc28145418d7a150229ac53517122c42473c493163d0be617c830b05e22c02412c1e111cd1bae940892c8c5f287c9264087810e18ba0e3c1c7104902ce05980ad10e1027604e9192899f2604267409d813a1baa4a6c1c9066924b64d08a10925344341b080dd07d90f664e5849315c109de13b83d88133153c04c4921811210ca0fac2e105be287c0e185e303e9245e0e181f491ff0fd43e948ed93360dac47648ef9756124c4ef48ed943a0d4450748dd9706499a46bc35f06d6313a45fc02715761bb497c48b5899a13a440f48a991520bb23a8c69d15390c4e1898750828f18cc0a348a5a06a1a3481b48818ba62f2a1f3d58507cd21fe083828e85ef0bdc7ea486d826a358cac1820e90cf4bd4510423184620982432c619221e037caae4841a4ee409a172ca1f05c90f9ea1083e71aae170c17248398c32037c130482f877617f2412d0eb0b41207e266886509a1205e2ae84d09017094c02545778aee40f20e7c1cf1ad11ff61298ce08f4301142df86848ebf095402140d3809609ac06982608da3041c14946618ebe475232bc9291cf9194e15590108c6f0a5c15390028c63095ca5242f7853e4102176c2ed05ee29fc1788a7c85ef0c2417b8be28b47226c1104525800627c2288d12921ee13bc27885c527fd11ce069945486e71c541354291820e0a421b2c46d08f90d8644d8478868b0d141a3822f12590c9e58485110ba20c9a19dc4cd0a4a1342193d1b918a60d84647427786ca31b41b98b0e805700ac132c3910097012c13242679e1e0a747f742639ffe0a74791412d8d460f5c09641f78e7645ba015c02b00e254dc9ea800301e6099c0fb831f04c604fc6b18d9b102e11f4ada822c84c707dc190831f0056098c31b82b100e2000c133807101e6000caa193d52a6e17ec0a287b1007616cc6e2887512324a6a131c02b00e2000c13380f30b9a0e0c13183d1007616cc6e2864d0ff9098e0158071000607dc19080f70bf651d418f82e9261a098c1698950844b465c23e41f783ee00ac038800304ce01c400193d52a6e173431482251b36479c3e0847c844b01c400181450bf603ccaa18d630f6200ec2d989f71b8a1ff20fbc3190cc600ac038800301f603ccaa1953703ee0c9c6cd84cd04ee0892193c3190cc607dc015953727aa0c9c33b9463007613442a184ef095212cc038800304ce4bd41a680f705d217ec40d94bd07a21b4419d951f1086180c632433b8da231f42488ca52642327a193c02b00e2000c0fb80fb01e6550ca9b87a104ef099c2e689af0cc107de18c8663005601c4001826701f603ccaa181f71b3643dc4058261057a13349be833b044b29043d041f7863200ac17480710006099c97a8663052a1a1c07980f727aa54dc2e685fb234210dca3a94bd0cc2246470b85a30b660f441128815084211cc4c081f71ec631f47b686530cae18c4280426384c6549a112c071000624642d983d127aa385c2e691a101f603ccaa187a1067609dc1938981044919868d0860916820982112c5fb086e051448c8e170b4605c40fb8f6d097a089213bc071000617ec21b85cd2342099c97a80f704ee0f44330481b89b215745c2466180e2000c4c086611ec5205e40592bf00e2000c13380f327aa479cac2858f1ab24e7a405d5511aa11db60b28e168e5731ac2e88c6886cf0a747fc436586ce0d945944277957e42ac7f782771d2d1b466348cb7164a22fc65746718936153c65b4661926e2a2c63e42efaa6a0ffc872414f97ce202c602402b829e00ac330800304ca0bbc18f860f1c02009c2d8862d07ae19c439582d3143e1794391840d0076036a338c60f004e17c43e98a1f040e172232dc2131c7d144658485d11615129e7ef829d1dfd0bbe350840d007616d403482ef0cb6190c47f42ef80d2013470080db004e22344dd82610bda0bba0a7c14f06421b44330444585565372189c49d090a28520e7c49d0a21053e3308313063e073c7008725004e18ac132814f007215fc96d80db04c219c4556414f839e00ac189866104ca18ac70084a7029e00ec2d9806901b601349e182608037006c22288ed1241129e316862b063e1c9401385f30be21f4450f88bb25ea129c3b6804d04b20b4416582072a2601a4420896905aa00ec231476d84c2172440f43138626073c70080270056198438a87e7081a10bc8d085b30076229413285e501b61c8a330c1cf04d518ee86782131ef917d61a585f50ed918262c7852fa3421c8a28fc33706f10ede15a8c24876316cc20642c59c5610f477e42899d8a084c78f41eb842642320e7c14f02b30eec38e414f80561032096c6c71375012e00182668057053c0158003025a0c6433c804b0d462f4a025c14f025a0c64015806301f603cc07b80030096046c6cd804f05d2510435282670bf617340f582d1059615c4304804311960c94a5e8159115a073c46a83930f321ed446a8003099a51f4254854310c20a241db894f2642147c35d8be88513) (ReplayFast.packedGroup 6 0xa22140cf7311164012019c03305020b542b38aa885ab222c3f185671e490a067b9888b0fc63ca2115c323086e0d0c4fe85430aba118411580d716d22d9c5b7828115ae135c5af415d804600ac206806500be054c18a894926ba1a9418b802709a213340cf826b00961c54acf815d14720d1416a8380850315ac5af402384d618ac01182650c5a2fcc01182b704ca18b41eb894f05021f4c206804f21ee0f841ee85bf05ce1304190815500ca012c54c8ac125b6149c5c243219c0201a401c897085cf18b4011826507ae0a043e9840d0b7e0f744a790f7009e0acc01384c908c200ac0a9806500962b04173894a8503253c011862d04ca16c415b82b307ae009c9ba85fd12161f2c4c98561081a139c2648281063d060e13283c082bb013c69a8265009614a451c826081af1f2447e40cb8712281a011c027064200ac0aa815300be019415a82650c5a18ac02592950086036c12c855b0be217cc47f8a3900460de418d82870241008e015806500be4a540aa8027056a054c13280430096037c9d680db01fa095405f83cb04b2035c0a1834d05d2253c1588b4300461f7c2684033851224747b74023852a1ac44cd83f10a4e2e148c18543109e0c8c2b1881f0046032c0ae80331551057648f8583006700cc40e87072515032e59e849313ad00ce58c84fb1625008e4cd880900463b0c0198e411e2209048ba8f908047075c8d580230a420e4c3cc87530e76060c286402383ae15b40118c8509f6323a011c02324ba20dc0ae87f10f8e28640658c7a903f266c14491ab124d202655491ab0b0736c479245638ac60f646b58ada8ac72a2c29089db1012470a2adc04b0056055401380650642017c15a815304ca010c12c80db252a4dd48b58e19063656045a145298b06385a190c02715860994206804f064205540a980650ab62b0c190806502a6012c206862b0c5a099401385290be217cc47f88970642054c0aa81210cc2158c3e0452986420554027836f02a6012c18d937509a2207c294916b11e523fe2f985f1236e23fc4e2455b8ab611842088029256602d2561c94f1292009c15e831f00be0194132862b00962b04a7680289583007c2c186fe9327333c342899295172f3c5e18bc907122dfa140c0270982017c032828102aa024c9c6855a8c5f2a2c3174a59a5a62b046694a3789f628ba2a8c5530aa228da525c9d30a9e275a4c2c67913090a0652c855f0502283c4538ac68d131a2460585451845238652588e095834b4c2a88b4c8ca72a1c329851c87fb421c7f2908320d242341fe8f68957335ac5f64ab7890a27d2525c54f0a8a292a545c2d918f107ae0f58f68949b37b42238a8a933b293483c4441892613ec65d40a9a802110410b80a913391106a008217088125be130896f0dfd2abe7828aad853a3f92507ca4314d91656453811085cf165417349b792aa51b2488d53b122117e600185f886af0d5c94c40ad815a4bca4c7c67f141d19262f086488bd31c1c902423181ae08c212fc5e904bd242e0f789b6823b047435f4013871a004a3adc1ed131d0e861d0875a8a2b1af428a42e78b1e0b9a20dc1e908351cf60ee890a85b307c416c44a389461cf226bc1d509ad2a8e68e930c89db1be427649b9828a1e1c38b89b8915722ac7464a9d8c320f7e1ef8a56915709047d745498a922d342a38b4487bf0f7c06c4631a87e42f20bfca91030205fc714419b914e066a1b8c63100890d5e1b1835706e231522a4c5530a92339a08ac11511552a660cc816102ce12f254ac5e523b52a46772901502fa39ba53ed277203d14d629a950a930b245c17148d595b62b9c42389ca8f93397c3e443b3876620e22aac555093a126c4f2476b930a1daa2ddc8d517ca16ec5af425f84be51522adc15300ca25da11ac55b04692616122823f1cad1d463a88d4e8e9329f43a48984951b01944dec05f005125563728954860f26f424e8306951700c48d246538ca60a9c9d14a87a19a2a1ca6d46538ca64e8a543c6910d2a434a542d2c1201529fe0f0945a94fb0a9415182a71e112296452903094ef413c823868d2099186e30d84ee941f0f842774005888a3bfc741906d000a41ea4e6d4e3139a283c1a989d6949b293478d436d86da322a526d0c702063aac52690ca94eb0454a5d4a71924a3072537c3dd0c2a11e2536c16301210a361468a6b871e0b3c2b049fba21a11ec30a83ec938327ec4e08c0094d3401c7954a67809a11322e0d07920fa1a3483f444388fa4fb42e04005888600124e4cd05139104564ef81148de342fc7e090d10de23c7244bd4ed112d0486090831a94cb4ec42c893b294c70b3c199804481b3036423f4a61893e1d524fdc49f094227ea52fc38d05152966456854094af00a406c8bc0949b16a42b748b181b222c423d41258642049418d4a47a66e338a4efc17f030238c2253c4a705520a6c76d49c993be126c86f4205840a0c6a488c91109363282090ca1f0241170623d847901ba170248dc9c91235290e0de81b50329022604493bc94830e344a6436d86da33a2464c511119128ce65b8491194927f60cf84c8918f1f2c26840d981b2231a4efcd0521c2325a4e7c47f01b256c2090c121063527164aa84f2938312944f846498c924ac24d0d0f7041a22ea4ced09f087a3a6a4cdc5af0b5a16a48574989a86244a418d49798dca)) (q (ReplayFast.packedGroup 6 0x140f482bd099a192ca768293018a4dfc06882c31001022e132808b00b60c6c08d815303d203cc02580430fb227dc161812d11ea1822045c05b0636046c0a9915928820014266815103d2000c079808b1ace010c009d11b0026226202dc06100b6054c001886b02e5061e45984c6829b48fc130883918a1047e37686e317a5001607b8003000a047c090c42d11bd047e07b80670662000c033806100b6001408f81e90242113c0ab81c3026a27ec0a682bf0eb20aeca04889e829b04cc09a812f0d5605340f8828b113e0cbc3a489350ca50536355814d126607cc016414d8d56053418189352195053631b8fd882430f14001806700c2016c002811f03d2055c265812f026a04cc090875905764df414286e1127d04860dd802710e2048421287870a7d0486099819f026a04bc3558143097a16445a7814d005a04820a6c6ab12764c640a6416b82d63d6a0acd3df23ce19fc8c6414d94d20a9c7ad4111829a0dac1b48b4c800b03dc030805b02a6001408889ab02b1044603081e9000a016c0338153030e4dec2c68895119a12fc08880d1038309940214187804e233a0bec2470095052e1d688d90e550326a9e849b1321001603380050157116c198400580c2054c08f81e90996001418880ab0236032425b80d111320af49bf814b26f9032608f84cb057a03169bf80ee8157001418b811f0996031425984b7004e226403080d103d2019c02d80030192002405582b510021bf452b81871bfe34540be8d3a830f4ed42a440c98ab60184068805b03d20ad4400408b80c2016c0f480f3009604240218899097a022c2c8820f0dfd0316002806706220c5c08f84cb00c2016c0c38391018a032420a855b26321bcc25c84bb1ada24fc0e08a58830f009c0c3424d856a010a0b9c2b502b31f9402541218a8a24940ac40058702046c002811f0996054c174831b22b204840b7c06700c207a425b80d11132200420d816d22761dcc23e8cfa8243047c265811b02a2019c02d80ef064a000c126812082b324ec18190db1e4a2b3c800412180061514016900514d21a3465485d318d61eb41988ca308a203cc4fd40ef83e205449f540058b660012009c08b01a5001608f84cb062a067c174815307020c9408d868700ce018402d81e90286000c269935d28821a940a8801301de12dc44c80d114ae200449a816d011602343b5894d000903be0cf832500ce000c1268120802703bc0558d0f002604240b94121833e018402d8159129a048411a87fd03d5056608d8345009505460f484bb107e2262090d08f1e0a05447f2401381de1044009411f8b6a131409084d3023e02c446f411f824213142618159023e16d4269806103d2055c08d887102de02ac03a8133026a019c00182a904c6152421082f906160e2217cc17f10c64122154c00301c60aa417c8c3f06da127c08a436d99521e341b69086855340548268ef31cf216a43a2427797a61734342416b84223e2a08fc1590242131426180f703d2055c03085b509a6019c0018381052a05ac1318717038a047c7c38b4f0b8a2f4a08fce7720863bc408f87f32061098e09a8415263205bc438416b83d2055c099813500ce000c0b58b4f000617320b5cf5b0c7630fc24f8ca91f0d056600185b50242019c26981e902ae04cc09781c30376018402d84c50986198c32c91911c1a531429e815902360d1c438894d0156046c52b816b0842098c49a8a7484c743742728405106105ae83d8277126905668c881bb00060dfc48c834a824304840ac84c50b6a07a49bd805b00c202c401388cc8243056426281e90242198c32c831502a6158c294811b02d6098a13bcdbf1e0a21fc55642638006098c210852114c2129a131c2a90a42098c802840504ee2aba154d07b05523c722b1c15302b2048426284c328620c5433182e90006009c4b6816b049a158a0b5c4c509864d0c953816a8ac7009c0a982e90c9e158a290d3910a41158e0f480f30ac629044a68043058705b41614563a11a421c83d84050eed14a64b68120849b108453887cd0eaa13e4a7f412182420adc08d800302b20c4415982e9098a130c2da864f0e2e4dec0a984db049a05ac98c85290ab703141098e1c8a53000c286d4790b9a26e20b5c4c317a205aa126c11b019205ac1268f2321aa436484381030b5215bc07b8eb289b74634ae78529138905ae0f4883f02d62262126c003075e1432090c5b50cce1a7c0ac84c5000616d44cf86670c7e167c7d38d3d05d2193c1d78717063604841c78133117609340de95230fb218642ad802d2632401465485d30ba232e426d8b2719b247ea2adc5450a1b10842a4850d0ea91516131830321b105f60be8a5c8a5319fc8f3804f083e177a290c0f310fd143624f85cf0f661a6a26dccb109f2337226bd4c116310a060f1828084ab095450543c187221d7a1c9c47d00950e2658a94b686cf358c3ff43218172063c4bb42e79f020abc76242d58a8a2f22140c1e11479099e26d843284570dac280415d804e00a42ca80b48067297c4a9402384d6008c0ae840d00560c5487b806502a605540a18969009e1a84351868705d20fc4013861d0682099402585810c52158456085b707c20f749ba8029086e03f44ad812d086a05a402180bf23b608ac1c080af02ea1574019828105aa222c13385671edd0b56a0b856706ce) (q (ReplayFast.packedGroup 6 0x1c1456d80150f321cec184809f15ba002c4e588d5094a45bc28484fd15c22ba4ab58ae28273027c56e809915ce002c2488ae10442035487a931e813f2bac382809915ce127c42d87ef101a188a04cc003139607640d58ae9013e2b8c33b8715035a2bac0ee800b04ca011435881a715ba567c09c864f01322b7a0d3c70511f6069c8b34139813e2b8c0d58ae9000604e41d541d983562ba404f8ae305d20eaa04fc1ad09fa027c56d41ab835606b6001800b113a0fb420a842507b22b7c1df8221244a295c5ec83bc8357000c4e58aeb0e0a14240ee85790fde1ce4187915d28a1069e0d581a7035a4b7200ac3090735002e0058ae903d22b74282801515ce183457080031396002c20f8ae8802b0e2c0058ae903d22b7430086f5285220443e380151396076452884df091a0d0459b41d9802a272c1c5800b15d218040f48add2852204439d81d9094645bc06084b6802b002c57481e915ba173c1c58601000a294456d81db061a00521c5c1e907d9002e0f483ed0016136c573400b9c1a002c5288005139607840f48add0c020ba442c8ada86832b8c1e591fe83d322740f48ae707160d04574438b88660e2c00283d915c210b44e541e98c3a07a4219838b15c200144e58495085907a60f48ae887171bd4601838a8867002c52841e98016294400289f704d104e61dd8022801710cc57484e315ce04e44e584a50016131a09cc13903d1002e308861515d21b9c44e84b900162b8a263cae715d2077444e84d30a1a131c56f83bb0a26185c30988b3004622e2289c1dd15ce134c28689cb09722b8c2638adf0dea2b54393917b263e108c259861a89a707a426944e388662ba444e8340886714242718ae70c1a10cc57044e383ba138a286c1dd000604e45738ae909c71424271955115c1138e3878491242a1dea1c5cae30c021194306861915ce2b541c5870f0a1a10542528adf1396001406a8a5102722ba433685d1061e55c468b858b105220841e587d70ff253c4271851315c91436573851b0cda13ec28689cb000a29449e287ed104617441878c5c8a372ba435789cb000a04e452844b989fa12e2286c4df03b22b8430c8ad5252e4f1226fca5115c2186456a860d15ce180437a81e10f862b746018ae309f64a5c5b8442d83c2030c216850909be2942216c42d16e1137e38586010dea13ec571918d23fe12cc1e5931f1ab9136e37e86ef0dea1602269c9cb15c22b7428385690e0a2baa0f4c00315ce1c3c3008add03d2216c2e9920a8273000c573889d0272124457086150c22278a09cc1dd02722b8c09484fd1c1a2bac174945082730fc40018ae701c6227409c84c715be0eec031805d01ee21bc4fb802927da203c03a88691edd131e30088b715d512e60ee8601094a53f225bcad50c322b82219c0031396107e385856887db2b740f484a107d9088620a8adf04421074572841f113a10cc2128ae70e1e12944e580052b521fdc52883cb07ba2b8c0ee84fd0aea1fb426f87d5095250cc57488b3099910ce20a83bb15bd088620a8adf0442272c25084a515ba2b9c1dd84258006272c2508add07b2105456f84250006227420683db08662ba4011844f8be21382219cae30006272c0f084fb2a9a10b63fa879b0f022b6a1b6c36d0fd110963068003077a564496d441b87b610321dec5430c1a227498f841d08c6306c53783bd0d79105624d849d15ce0fb600189ca878b1c2c3828bce873b00140018c7d126e336452e89350e162d2a1c8c987098d0e3e1c7883286e34b541b8438991520c121bfccf90e4637621bad421052509ee018827b25410db63ee92e4868f0014001893718fa0bcc4ac9500868b1c1c369433ba202039a181c045059e159211cc1ef10e208ec11c80db0a2d0be65d284a513b90b4e008801900d90b0e1f284f485530f944db428b89a21924266420b85a6082a142c055132909de455868d2a55098e28d8c9c83d307a456e4225893e2cc2102cf1f055e434a0f4c49f15cd04460888c8f06ea2c620e4c48b19a90716002800319b2142449b4141825a133202bc057028106fe5af8b6312062dba0b9c3ad173505bea378b9882a31c845ce412f86764ee2096c4e70b8619143424121840a012a080cc6f04c103be2df83ec81130224a00402d811a00b41ce40d1844a2542033c9510095018663f8491191500b629b8432800b03dc00180050242054c00281e901e60994021804b005a225202dcb2509362c72002c0f70009004e0bb8100800b004c0f48741002607a4965805b002607a4001800502be0afc0ab81c501a1001603080670026016c00281e90006055c0dd812f025a13341f4819f068e1aac077412d823616c462186590b9a24643e5889e8203223c0df40ef982e03bc4bd8fcf0392022a077c3030b76405a068c5b10a19016e02d8013000a07a400180f304ca23cc4008043025e0e0434987170bf6051413b87b080b7004c02d40c584223dd2045c9830baa220202dc1bb03d2055a016c247036d004e02d815300260c54188802d06220c540018c42805b0e3c08d8067000a000c266899b02de03bc1928303005a3c948448eb5200204042b7401384ca022c02d80c50236000c18b87170cca1974033815301e6012c3ec888d002613042af84db0a19004e0a980f30fb207a40218005000613241fb81090025031608d806102a6) (ReplayFast.packedGroup 6 0x1d8a030c005039a0f24056830f017a0014031805d01f607341828003114620cc1c782e902463464030812922521a0c09f84a90eea20fc64387db191d01860e680ad061e033405e800300c104a60e680bd015a0c3c64180ad039a048c68c81d1000a000c066869d122a228a091c005039a20cc066869d015a0c3c05e806300ba03cc07d8027071e229c021813f1906001400182ed11450336056830f017a0014031805d01e603ec07b81cd052205a43db80270006228c1c7847f0fee110c1e595a70b8e320c09480cd114e1d6c91a954503ba13f439e849b0dbe4942066c0050792103c1878003114634640e8870f09fa4584aa290f509ae321c1b68574815b02f4002806300ba03cc07d80f7039a0a440b483230006228c55285d1015a294c02583c906ba0334ab48a9f09f60df484440cd852200140018571039a0f2445180bd154a03dc26385d1074902b600280fb039a0a44013805d00c6229c41980f3071e010c40588750006033405685fa819b0014031805d01e603ec07b81cd052205a405e80031146009c5528833071e229c021887505ae202c048813f153e19b40668aa10d76174438483870d3a180c25140cd8ba21c241c3893d084e551434e84870c063fe47e18329255902f6002806300ba03cc07d80f7039a0a440b48323004e000c4518833071e0c2c18480cd14b6229c0218875101602442078123159a24f42139545091a1a7430191b30d82540c0d280bc8247143c00281cd1066009c03180fb01e60e3c02e830b0612033452d88a7008621d400188a301ee0a440b4808f02461a7419191b30921048e00281cd1066009c03180fb01e60e3c02e830b0612033452d88a7008621d407b829102d20c8c00188a3015a55146a791b304a103361858005039a0c24031805d01e603ec174838f1066000c4518305004e03dc14881690e220e1c10187990f221ed4066802910ea1dd435c86690d022b3492586bb0ff2180c562847d081e0612066c003000a0734451806300ba03cc07d80f7052205a41018797101a1e643da879106a607540ad830b06120e3c013871106460e1c0b68acd107e048c0d782e304a6569c047823d14f6033434e42e3915a000c00288a30e2224f404884270d3a1234301862482db1e141c388330d76452492d826d043605b448b840f24762b4a0b6c833071e0ba402182e3011a19a422187f90c061a720b4c005004e0c14419838f07be09f40b68029021205a4491416d800a0c14419827d0006228c0b6857101220d0c608840f069a0ddc25c8389061653a45698a5b10922b321c4caa5154e294c5508709071112e6184830f1a32323c6438703071315346064291800a0734013830510660ba402e806304fe00a4148838907bf0f7c184830f18a50f7e54b830b15250e2603182e9000a0734419830504fe017401380292842000c451838707121c242e8830f06164e9454f86b70cda0f7c251c7f9100e18821efc30b061e180430186050d3a29e423e83df084e0eca1c4c1cd000a224c00185fb07120734002804b07920d7c00188a300c60ba4419830504fe009c54e869d0923180c24887c48713000c00281cd1146012c174883328420c1413f802700c62a94641871d153a1a74176c60300c2244a148c04b082a08bc13e86f50dde51ea0e6c005004e012c13282e901f603cc02e8063039a128c12b86930d56196417683891362105414844a3839a0ba40018e0d01a5073600282e90946000c2b8804b05d2081c0e686930971131e002800312e512e6031802701f603cc174826501ee000c0a28291130a12de3e586aa839b018c013805d01f603cc17484710052012c10380030ae203dc3db816d039a02442fa8abd0cbe1ef21e7c1dd079d08c62d0888d0461128e34982ec849b4d440f680f701f603cc0018dd90b9a178c8d08917049912562e6924a891b001400195451146121c34e420b8dda1b94053820a859f1b941678032886746447068900885b479c1e84425939e4f8a211c97909dd107e482830b0625106e51484fb1445105600f800f045e1bfa1f6c00507da00ac7cd43ed842e3ef21ecc94f234101ae027840b00d50efe02693608443402411082171fb901b6036800500dd0e2e3ef84610e390d064bf872484430d041109008868307a41a086ad00963fec3c5847d25ea566c3e04221868207a411086ad009a4efc0368f9500721d721a0c1e9004600ec6cc834102a605541c5845f12ed0e2e1a0815500be054c0f48023201200ec0138d991cda012c1c5824504823fa47ca89af0ebd0e2e6cc838b04420ef6025825904990e2e7368ee31fd20af4192836f28750d060f48023201200ec034804d0443084c7a541e9800a00aa0ecc0f30d6906b6229911c81eb00e49c586ad01ea0e7a0d5c40b08f1069e00180708033009c0088019272a23320c3c3bb083505ae7ad821702d5057e0f090f8820306f40b281008273004c347409f8c1e51e204cc71513310056002826a8017002c528800504d606b404c8adb0016294400289cb0e260ea44218873017e2b8400a8adf23ea4c7a00ac01515b5026656d800b14a20bf456b815f06162ba200ac90315d5002e04f8add01322b9c575870503ba227456d801506121e643f888d115be002c09c93c5075a210c57484fd0a864c7c57184b308460eec4c781868017077404c8ae715d6))))) (q (q (q (ReplayFast.packedGroup 6 0x15c00181bf0cee33643418669126a07140028003126e31f40ed870b02520abc9cd41cd838a0e720e4c1cd146506fe0df80570006001449b830918f906fe02b8005000624dc63e81db039245343ca874d037d0726131849f03910736245849f19b506fe27e9244835f079446640cf819e3ab20d2c70b0e2631aa074c1e124ea03a20cfcef908023c1a0cac5a90b5e42920c2c9cd09422c12047c03901ee565a021c1951e26010c0478f2082ef359488f80ac8087010c0278f17032a05da021c043030a3c5c0cf8176833707943a04195832a3c820c2cf2d0426066c76441779e5a0f2c0018d3f042e084c77b8ec9009a2654021807105a6054c27a89b2811f069479685fb086e368c3d3873304d6038c07b8e37015a3b4c0c28f19011e4efc0bb41a588023cb20cdc0590b8e010c03680391c6e3c84796805903360fc42008f13033f00ec036419b8336016410b9567041e3bdc4ca83d905960b440218b61064a00ac0aa876505b5066e12095a71da50616207819b030a3b220cdcf1900860134221806d117a003c01c8f17277e38dc2338ed304822e820cac19508b63cac2b38f26832b010c198418584263cb20bbc2131d91010e79681771e2600ec02b80271a7e085c1098ef71d920134034815502a6012c12c8043114e265c71b8f2d042e3bdc0bb8f130076015c1098ec9009a01a40a9815508163c840138d3f00960ef497a8f09048a0eec08441779e5a0ebc02b8023042e3bda0b6c0392b2905a614b822082cb153c47541618942486a0aed13705b250820a6c34d13be06740054053a47e20e4029814c82b74754170414f91da27a2098c26b0096183c1304129800624dc63e834725a1048e0a78c0517d627c44728bfa820f00c48df40d383ca009c95e8a8c81330d5c04c80d281c307940138199033a02040b080391379034e5fc8b6f06a22fa204cc33506be0dac5f2407f800a009c01c80b324f900660b281530a2e006403f86a5152a0d2a03fc165071a1a8403f80150cbe4f9c04c407f803200140f281530a2e05941c681b9007201fc1cf815d0986008a00cc0270032165c2c4864318561c5400a401983ca511c18b828f033e034c1a68333020e0014135800505a6007c18b898903ca511c0a9851702ca0e340dc82e90e2a007409880e10c1e28e44dd8519081a1f4c05b80190a86048c0f98ab9101e026c4ff88f113dd048e0df820504260b9a083c0d306660cbc1a6800503ca511c18b828f05a6054c28b8165071a009c025825d27b6037c12c89bb085e19d43e98023003210c418985b30a86145408381f3021323bc24e848513c1041e08489f30926041a084c49d13fe27e42a589f4820f330c5168cbd03c24c82069c1e502ca06640ca8005288e0c5c147855d2729033623c825f08f502360b281e506ee512422b930080eb085c6c3406384ca0fd202bc0050056015a030c115001501760028d9b2986000c3f9405780c2001402e806300ae366c109902c80af018402b808d207d015e02e800500ea018407b80fb01e6000c07183f1011a36bc3a58e7b1fb640b48138da327f61e7c3d390490ef21ccc0568fa1019a405c67c89af20a2010c31a829f095a1c6434585fb22e2229423180790a8631641ad827904ea471407e82c1208a13a402b40cd848a0a6c93b40ad805e0904874408d8426018e02e800500ea02b403080f70006038c1f88e3d1eba3d547a18f511b363d647a7808d088e018c67c8f5e80c718d414f868d09590176056806100ba03dc1e5807500c60fc401381691e863d547ae8e3d0796000c0718f3100ee090404685b30fe607d4a618f53087a119c3b08b7904de20f2046cf31048201dc7ae85a9011a111c7a7405d80ba018405680f710ed01761e580ad00c203dc07d80f300ba018c00183f1019a099406981292802553c0838da31b0d041e3cf87a90e5a084c81a40d38bca07bc04785ef232e221401492f508aa04249e540cd879602b403080d300ee0334aa78213015a018407183f10246056c81340d380c221e2046c90f1b0d01d6046807503e202b407b80fb01e601740318265020e00a4069892f012208bc02540d381e603ec083800302ee179411b847d0309023600280751b3607c405680fb01e6017403180030bc605b4672810700520234021871d08aa37640698391059906162e6814506ea0fba0bbc00301a60b34a1086d10b1219320b6c1f11ada023c303407580ea05a6001840d025316cc1dd93c080eb02b403080f700ba018c1f880cd10ee04a4aa780fb01e633940f88107005201d400180e3005e056c7ae8f511e623d642dc824101461d8439482950f520d9c0b48f5709aa0f5423387f31ea505a600284c30d562a8a0adc00304263e8481687ab0fe640d2094cd8701e603ec07b80e319ca041c0f8802910ee01d4091c0311b461e9c399887d0145033621b871c817b1d2428e40ad800615c406680bd015a018402e806300060fc44da800301f6125410380f7048e4d440f680f301c617ec21b81230252066c3ad845514d904a60bb8013025224bc237412996060c9c4204123873239bc7cb8229201502f605e80cd80ba000c2e6820e817b000c2b880f700ba03ec9a881ed01e6018c12682b50bf6010c1dd9171122d02b607b805d01f603cc03180030d5619640f685cd041e22cc2388029085217ec3e5886f0776) (ReplayFast.packedGroup 6 0x443201ac39127b219dc001802709c217c419685e3017200342f286751c1a16c438a84c5071622fc3318099006a5224ac88742806b02049ec86790cee19d433991910e2a1a1c00180270c3a08bc0778845085a415c147906320fa00d45ff8bfd07a6044a1cdc55924810e4638a832d0d420b9c2d885fd08c2000c1c88023004e196401c83410056055407a93f709924b6ca318a98872316c48bb432d8e2a009c19682630d550e3e2f1959708b217e2184c44b0302041a012c06512cd001e38e82e9004a015c0028007026e000c451849f0719009602b8005000e04dc00188a30ba60c1414a80f701c605d46e2803b007e127c0ca8eaf0b363f0a003c2e9000a015c0038679114200ec07b80030aba118c2f18024800f0c2400280571512174c07b8007000600fc2e691a1110d01e603b807907d90c260028003185e0014001830905e22a3a0e9c1e5000a017c032836d03a5058e4d3816301a5062601c8189128d0cbe25494ea80ab0154197429f848220b214ec29f00860a74110429f853e238a1c6c38f2a9d03161c6887680eb361c03a80c4871f084410b8f7e871b084410b8e4c84cb09944be438984ca1b421a0c2650681021e132808683b309940ec438784ca108a1bfc26508650dc613283708607099418140ef84ca03ba1bac26514c50c86132832086db09944bb41e784ca079a1b3c2650f41047e132811e86bb09942f3435b84ca24021abc26507ed0d4e1328628868f0994667411d84ca0472078c26501e10d0e1328d0e867b0994623433984ca2fca19ac26507d50cbe1328af480ab099402a432984ca2662020c265008100061328000864f09942df432584ca1602176c2650ac90b9e132856085c7099428142db84ca105a16bc26508210b4613283d68543099415041b984ca06e2022c26500890b3e12d9522859b1294a7c42cb84ca2b2a162c2c5131a250a162c4a112850b0e027936083b7235c62d835119010546002826880f72c0c03d40ed83b603b203dc00b00f60542082c10520f502563768094853724440018844852f2a6c0028a1281f309940f280f8851f1b2c9b68938826704cc8a142878cee4b6207ac26501e909ee01d824c84a30a1c00c831a83a707941b741059fbe41dc82b810520d9033697a85ef0199067e229959483330be424f89e48103067c040843706623be40cc808f051d066604084370662066477c419f81020a5c12882971e063bfc04084370816015c783811b011e098c9ca800d29363b941148ad10d2a1aac51f41999c56111c77f40818102066478382171dca0a4422d829a81030204715802f1e0e16a410b82131dca3b04026806d001e004401d93bf1df2067c76783b5048201dc3d3827b24ee1ccc14a80ad14ca038c0e983a304d6099402689950b022ea435884b1171d0b0615489fa8333066414dcf051dfe159c78141999e0e0664772829b05220a342628efb097e3c0c0218f0109aa1a34160804d0a222654663842f0bf50a6e0408e2b1e0e0cc40cf8b9f0426012c1208ec104a63b3a0cfc19f1dfd066610b8f0681033c1c77f808108c20664131c26504c502060478efd01ee00e478385a90102117c77c819f006e0ed43cf910905360b0c7678d6508ce4fdc77d42c39e0e3794160c2131d810a6e040845f052f3c1c1488199842e3b92040c0f70e8602e4040819903ca1c92128c46d04a10a4602b8022851f3bf421c8efe851b015c20580228493092420e93c8808f011c1d042858b4e120a05dc0bb1d7d09e69f6893084eb28841dd891a829313540a4426f81a2012a07ec0fd0fc509b697a804a84c71d0c07b834084bf015c034425d83d209aa128c2c51dfd0936027840b00d908c63848626832711740c940c98192000c0844021804208c2125c6f90509079e37181e684871bd4167406b807601aa028c0512acd08f633f82c2807f000c01f423783c652f40028a7e845f226c4944229807222c2103c1ed134108162e288c8838f046c0e34203871a090a0facc39067107c601389c683df165c14641e78dde0cf20eac49d093627c40018c0083a32ff449a84930a4907368ae93028277126c2428b3a807f2464002802b0bca00fc63885fb00ae4dbc67c800503de4f5407b80fb0276258a01fccf9000a073401585e5000a015c2d986ab0ca604a423993d50f8200fa0e6ccf9000a00ac15f414b829640fa0bfc17f152239e40bd8ef2838b326c2a38c94837f1dc4125413d8b661fcc2d14129800a00ac079813d0252012c00280572a6e000c35585b10b9a05142d0890b0a5d04f60df812900ae04fc1f39562825306fc02b812907ce358a094c05700de001407b80f327aa000c66c8911000a24dc63e88330e16012c0ed839b0f2a1dfc0949153262209b40fd881b039a0dfc15d412992b230f42c98c3680df015c0df803b000a01bc0df8129000a366c27a4129837e00143418677063e015c0df80030cee33640028937061e015c0df867f23ce00ec0028129097e13c4037c13d00dd04a60018057122206fc341867b0cfe479c09481c5000a24dc63e81db0cee336438586f9073607440ea86c303b1075627584ca83a31e4c40c87951046015c0018a5d037e19fc8f3867719b21bb4334803b000a24dc32784c30d3213c435f86390a164f9409e836912c228cc21086d4838b079c058855d032e35544b286c28253)) (q (ReplayFast.packedGroup 6 0x113c0fc40ad90163b347148241059e047c77680031dea299c7738401044e0a145cf80ad0f4e1d9c08941f984820fc40be843706720eec14a92771dcd05f62d893a104823bb400195ab02110156167811f1dda18b400185b110163b34026808f26c215fc77583f1041a01f42ee8ee908ce1064773845f2b1e05240f28133199a015208fcef510163b3408f826b00ae03dc163411f823e16c4026835b06e617dc2f18eed088604a2089c2410b5e178c01b81f9052a1154779811300860aac3cf8db4822716c410f811304b617dc316832523220ce2089c04d075e457c9f68ef50b6e17344cf90290c3a1a1c08940ad9c523bb477580ad0ede05f414f40ad8b5e1cc43d287bb015a37b42478d64849b01344058ecd049a38a422f808f26c215fc7738eed1dd60fc4106807d0bba384c774424d805e010c77a85a9049a0aac394879f015a0a0c0718ee728fa299a155cef3048201dc88482ab1dce0c240838ee48557114413d8eed1dd64e247744107848201dc55f8107052a2ce2126c24100ee16a412684551dce3bb47758285080249dc3cf8a4d052a1d24883817527a2462a127cef500861aac346880b0f062eca126c54308b613140a384bf1dea3bc44ab80430d56144413d868d1dd2135466342339dda0aac77984c5008608cc127824c855710ec22482aa844f10dc22384391c5205b4775420d84f63b9cad38ecd041a4fb412390f70b8e2d3c0028ef51dda0abc20082f100ca450c135862d044e38a4acb80b90cc217cc0ae42279b461e7c8838241044e49dc191834f06fa3b92178c27b1dce569c76690f71dda0abc77a84011b461e7c883820d27da091c00282d300a60cb489b8e290482089c0cc8b9f064618b456482da858f38a4120808a855f10e422382ab9dd6023c71442338c9e1d2415f8232849f10f42368eea849b0e2c71442338c9e3bd4355935a84630e0404e84cf01723a2c04e80b90702133c038814305a6196c10b804d14ce39bc5328e7f01021aa47314225a71e461a104c03f0ed506c6666832482ff05fc011415b8b2e06ec0e185ff071208cc1a4413ba26e0fbc2e1815a80cf059c0e0402380ce008c104813b165a000c4e98b1103620eb42498b2b229a1e543ea856b0a86537c327804b0c8e0f2ca7784a90995082609d8b2d09f6008a033c13b165a008c27d8b310362008c09d8b2d0cda1a1c31e8c5d10561e6c58881b1109a120403389d283632c4418580228277008c588813b061a082452a413b804604ec58e85051622093c47b82250006274a09dc0230276274c58881b114aa0c34284884b108e124c5988b2b0462093457f423187b646d40e18230849b2c4401181b114aa55943ca874d245908c6341919a824f0c3c337922d024e07f4a17413b8462000c09d87f70c02008c0028a5503ba2cc4343863d061e204c58842318046000c598800514aa1a1c15593c50fda208c12682308557001452a802310221fc49e24067800a2952011c5fb0006274c58882af1656019c15582e911ee008c58e42ab80ce0abc595860d16222ccc457800b166a4e3c9ba836b06f64f648d78b2f0dda150c25b8c1a80cf0abc5958b33115e0aac9ec84e10cf2179403342ab855e2cac588800313a62ccc1748023163a128448484f914aa0aac59640238006008c1b2804a855f000c4e98b111666030c24983a905d20bf43498af2849b1b7c30e863d16660c3c2848c5c84130ba400289d303622c741268b3305ea0c0457f8af30942141434182090a6a53e2126c67727b209320d8cb11000a274c1578aff1ac61a0ca9683cb165606c442f82e906162cc49ec8b32855f00144e9802700ca0bc40d88b2b18060f6c37a8c6701b10936598824d0fea1e6c00289d303be2cd42f4800a849b00144e98677049a45ea155c67710860936a2c80088363077c061849310e645bc36e86d90e6a2ccc3df92af0d9d05260d882c6828f13140a38d850739051e0a382af0719051e01d84c50d56093415580c5005e12fc0a381490719051e7c38211042e0a9c7bc8ec7028e3e0a157c1490d223e1a0a4c4bf007609340a4913d0176084c81687cf20890aae32780f703260e5415582bf0a390526262913d073a3d741cd803b049a3d442d684bf01763d5c15781030c660524984439daa8e41421cdc2131b6d028e071807901450dd619d8b70865b00e49fb42f9804e0de404a8d88806700cc1ba82da851f128424e81c483a31544525416182c20742141c5ab077104ee09d885284cf52b464140b791ce2742041c19d131602dc0418130845f009c44141d7874e13f437d41998332128417c414185060e02097c5e32b7a11b426885e32b7a4e3c236840d025e178c2ac84cd27c60f6c133412f800611b42f1840d2b7a008c35581d70a5a0c940978d610281075e23685e3271e56f4315852b0caa248423f83db04ce13320b2c1d70dd6230c6368a111b2620943f581a924c504162108165099e000c0828553175228ac6368c9b012e1c4c51380bf018647d46524105846e10840b280031652002c4e88b0f163a17a43cc873b01d6000c4e880bf018647d458f4035806a0e449ec8003004e13842f89395065a178c05c800d0bca19e470687150cc600cc33186770ce646441cd84bd0cf238342be88cb013208bc6fc828f0536347c082428f81c215fc1fe8689051e159c272422f8912) (q (ReplayFast.packedGroup 6 0x4e84355827b098a52fc897810902d607cc34440cf823e362418c837904a20e02040c5b3199a0c9440585c5007601348d08133132a0b748a182b51ac101a608a819d0ed6002a018c331006217ec31680030b6617f4173806926ea4e3c9e1846d0c56098c04083c3097e033c2af81130096062c0c8802b049609ecae786ff12de089c1288a6b05d9044e2f08151057a283c97c8a6b01a6380414940cf8bc24e3c2ac94c71a22054415e8a6b11d102062fd833100d216cc2fe8263006217849e1846d004e020492080231a220452040c62d0b6617f417382630bc24f0c23683c3019e0024040819c819f18ec067820b048e1bc2018c5fb0c5a16cc2fe82e700d24e3c9e186a1098a044c26182050c7600c41318e5f029901a62fd8003066218b42d983c3278617f49ba85e105ce01a4262838d009a083c16e81330292450c6b080232b1e0452034c5fb26ea16cc316862b0d562a1c034838d05b246820a8c76b088a2d8a050c19d0141047e1218d88823306fc39a4107823e0bda017c037005e3a4a081c4770725004e0098381042503fead48128803316cc4b480ff004e1c541dd8ccd06a630ac2f280190606362404c821280331c540bf8203063200641c040ff800616142c7860b105e299cacd8518816b15ac6364033852a00cc67640a1822a008a04ec6790cd50206025802b02a6098c02f8155035e0ad41e08c2480f3038c03c80a080930664ab4863080633d8c1ca8213052200c401c80f706824d84131832d00e202d4024846102aa041c1a181f102ce0d5a018c213072a0a441778f612a4e1fec0188447013a02040a8879d0aba1e9c3a380ff00561154002855702060e4c3c54103800a02040bc8543012e28ac5129321125903fe2a1802b0ada155c0a18b231652046408180ff0f4502763fd821305de0e54015829b000a012c04e88c1076505de0bb8f62844f25a44a786848427018441d803b042625d4036421380c2035c0f58061007601b40268f6283d704a4510415982b201aa06bc0610156035c0018a6702ef549c0a8c56703d5035e030800314ce3d8a030c5b30076015c1dd840b02ee26d40d680d7098a130c1098151041a418c83d907709aa089c1c780352b1e0184663853b01c21d448084227833a045474180230016026c4ea420d89860eec2d9811b0192241401a846d26ea4f0c1064151807616cc02b83bb081626d40d680d7098a130c10981770d0e01840a880c9039e038420f80b900960e5412983988427046c21584f109560e1c9f181bb038654642f280b9012101861dd80d7098a102c02b89b5035a16cc131819d2786084c08480608427130c2d9811b08da4dd4106c95d0319035e2058057136a06b40bb83bb0b66083406480d7120a1a3c13193c304ed035e1dd820d081626d40d680c90b661aac0bf83910e2a1f9c8d093c301ad08364da861d02ee102c1dd83f120fa418c2e0907f0b7216942eb8803100a020467b8fdf017a3d8c0269375276505de20583bb00ae41e40bb80570776102c83c85b3035a03242fe85e50f1200d4131841f007906b623694be817b0afc34786ab017905fe18a802a8223044428284ce82f702041528fce82db1d044994151a0221a5483e413384be01b2083c00510ce054206cc05f00ca24ba03bc2e723b6021c70b825718ee0702037c3b304a62542034cced0576147201ec03d00de09aa01ec71b00d239dc01c838f007a408c0b691352092368c109879f1eb244240d683bf081a171c8ea8d7d129218b40ae4069807a408c0b690490b4e084c7ac804d10163e7c120807700d201b40bd8107202501a601e902302da44d438d904904263d644058f9f048249dc14a862d009a0dfc3158949081a171c16c83391fb100f6037803d14ce44f201ec03b00de44f40268069077640ec01e806f227a03243dc871b04a609647cf82410bfa39dc30481332b1d00f601e803b004e1c6c306820d02fe005c00f8a572b460362106c03d0c1a00ec037802700d6380406c417f807a183401d802704f611fc066c1b5163500f6106817f00de033401e897508990336037817f207639dc0668f9f04820662066c71b041a05fc0378027019a013c0358c7308da1794160420d82fe01bc510903a82ff01bc81d827508164bd4037826882ef05fc48d416d875e01bc81d84370e9e111c0b68e7680df412481d80e301ee39dc2d4803f1f3e090403b806f204644d4223890e80df00fc7cf80f71cee1c6c02b80e320764dec41d8437206205dc232806e82f740ec01d902300aa44d40bd8a4c835b40c4232847d1aca4bb47cf403d8e3600f402b81ac83f304d494f419f855a06720c6c19d001208d20bfc7f328e611e20bec36b11ba12740a74169808a0ccc16d40f181e206341b64139887e05fa08fc2a702d1044e15b91868223044437b40bb8e920afc09c851c815b17ec2e6814510b9023e2bd8955157501f62a782d4807b00f40cf40558176015403e8437049901f677a807d07e20cc477384011dd901f6776880b1d9a01f4714824100aa02b402b808f04f63b9c7788227049d02b65cf8331055e3b9a047c07d1c520154778840d0466093a03ec05500863bd44058ecd009a03dc04793610afe3bb4775844307e2083403e85dd1dd2119c20c8ee708be1aac4838ef080ab012c167811f0c5a202c76681ed04b2015471480ad02fa) (ReplayFast.packedGroup 6 0x2f2c0ee93c50fde1ce418781cc81c3045c0708143106a001c12e803c822f050c08b802b1865045e5e680e10dc6354c5cc8bc50a8e033c17482ff0d262daa070c00b179a2e640708b7b05e603c62a980ce81c32f340058b991b3e1e643da813f01e22f2c14380e081e32f340058b991b3e1e643f8835881c344a41978bc4819f15ac0678bbf09fa005453940cf8ad6033c5d2850714e600140cc8842819f210c02b8555030e18c2059c49d156d02967ce8a7c8087010c14e401b886e02e400d4043854e010a046ce010e4a00ec0268028810b20cc18f803c80ff05840f9878a80cf019c01381e500be01940d780e12b8602cc03f81c3118a012c30495bc80cf009c032805f035e0214438806712cd02160f288c505ae05e40428135057624342654087881612fcae7406780ca017c0f28005004e03840d782b702f225ac40b836c806f0c4418b82e9000a019c01b8173010e23dc4f38d0713b1021e4ed8b7308d22e6a01bc06707e20c4418b82e903ca00140a1803708d6150c05280cf1406286c2ea866f0b3a20a441087f10efa553427b81a3058a125c1648297010e023423e40cf83ca00dc23585432602024c0028067062e033c2508374819f0644250833b0ae502960f2803708d6150c03382e90ad500de033831105d200140678037014a0eb48a68795104603c42ea86c881e31c34500914d03c6122c1a885d50f2228249f4878501a21b6c36f89eb250e08740d48396814b00dc03382e911ed00de1888005006e0fc413782c4810f07f44f64037819e019c18882e9000a1c2c0788a0d1406215c2ea866f0fc202949f989ed105220840d181a10fe21e3c3be87851abe0b2427b8409080e04ac13981fb0402150c2d78037079607fc4328a15079a285c09a8087026200144c5834d25262872043c3af00ce0a540f281750286021c9d3873f022e50da078c70b01e215a42348bd501a230b2067c06706220c5c00280cf143612840af8a1b18a604640c8916f01a231fa0afc00514361ce43f78181266504665eb83fb02be030410e8118819f0fc4067826f25c5033e17483ac80cf0fc4188831705d2079400280670316054c0c481bf0a0a06440678c53108645342a1879903a21fc4630933718bd033e00283170322071450d8c8f06be1adc067861f0aba07448b68c86838b0c4488d8005062e0ba44218543038a293c2a38a4903a3059c0fc41c585d245343c887850f321cec421854306a20c5c00283a901ce024c9d4804b017e09ac098860f0436070492d92f6825709c40958d5e838302fc0d4914704c106fe0f2800507e213e42828267032229148a683a90f3202fc3f881c102ce291c66e418b85d20c5c188806707e207940028189037e012c1f881eb000a1ab4169840507fe07140e8803b1c2e062a0e8c3f107a20534161858f1c8208ec1208fb6838b0fc453390f707a106fe188826e80cf0fc40f280050312019c137878a80cf0fc4499813503ca00141e285051736279c5e782eb25024cec2a380bf00ce2f1a0b9c0050baa05cc25089e6831311ac0c49300835731b451582cd196d06460f181e11435062e30786fe83031c4c35340958dc602520bfc49703a900b61ae802c82f303dc1a041518d56194a09ec0030279022621b8088829b0fc4216414783b60d5207ac0f701e9047e182883304fa0b7a084c38102120df208ac6ad05a600e496d89470eda1bfa084c3330575015602a821704223b1a078c4a116e244040af40438086088414c829c813f0b4c2d9803b14ce027c37f40d992a24bd42e1807680b707b42c8820f0b2e190c63c402381b2008c001805b093e125c668405b81b2008c001805b0ce2176206cc0d9004603dc26c40dd85a21f2a011c0d90a8603c4250849d1936154c011829b004e03744e440f181b207444e4829b0a86009c06ec1090bd6059c306802708fe03740da81c313160044078924e81bb183423f81b501ba08a40cb41098c1a12cc6a986ed2b5e0f9435e85b10995036606c828f0006238206cc0d90936153c24b8cb681b3071424f8cca81af009c06c806504aa0d2a067c1e1093a4922065c0310819020e183803c8063020c06786ab0662020c2fd80030c5611b434380cb006213140d5820c8107032c01885fb0006033cacd81ad0106000c3a482bf13e6124c60340838bf6000c06780cb01ae0424262808302d6008cac78181018904262fd8003019e566c018803b009a06b4099890510da107c01e8441146e28d2067c0cf0bf6000cacd40cf819600c42fd80030b66035c13181ad0212033c9e18e5e819f18b402689950651032e06785fb004e00c404080030b664e84065827b007652fc08481150e6e047c21581f3028e303c605816a823f24142208a36822b17ec2d980cb0076009c040862b2786045413f86ff009504562d985fb0006009c06593c3010204546398130822b16cc2fd8003019e032c13d8031274252fc17d87570079032e06785fb004e00c404080030b66333419293a10c5a18ac174804b08fa04244828313007600ac131815302aa044c4a782b101962a544d781c081971c3409886ff12de02fc0de9581097612fc0cb8023231e28c40658a2e82270c6c33e8681143e29ac4858d88819f17ec2d98ccd064a19cc33a8677019e089c34940cf8bf6000c2d98ccd064a19e433a86731216033c01380310102)))) (q (q (ReplayFast.packedGroup 6 0x524002825904a6091c0db86cb0d562a1c28e82bf08da00a4048958f0326019a014c025028200a201bc013203e085c852400d8b620d3408d9375001a281403e88dc8067228c24f8136805b00140018cb515660f3c651402b898213ca010c6ab150e041c28e40178bca138448c400f802e003c099401d8186124c07440198a9e440a009c25d005618ac0258013052216cc31681e9004e019402f815302aa00641b6801d199a0c944ca8021119a03e445393c3097e036c2fe896f168609440f740218026017c00c82910b6600746668065004e4f0c1db401d80260a442d9862d003207a40aa806502a60db402f862b004e084c1b79375278601ec49781c6802718b400e85f30be210dc0aa815303d20b4c3568013004e012c3158021005a25540c18599138a01dc13d82c30a4e018c3e982a90b8e2e1426080370066111201bcf7b101e3dbc20184af157d00b601080130c56012c00e85f30be205540f482d30d5a009c01683d11a3e02ac533883b013e113401d80b523b6385c0dc8239024a05c450582950082268c088899c805b4f7c0818053006e033c132402183d20ba400e8013017e0554016802102aa0efc058402d83d20ba400e8013017e18ac02585f30be2055401083d9043e09642c8807304c9008605f862b009617c408a810127cd00760aa81e90286004c1748331003a0a54188862d00421bb4063802c806f013c077402d80964dd4016814d07a211f403780d102e213b2016c195017e05d47b7891f05110086316804b062207a4198815502a60b4c19282e700ee25449ba85fd26ee16c41f4401d86620074010937502990086009801d039605540a981e905a600843768243002607a417480bf005a129c8f28122805b36241bc85e523b60852010c62d06620ba4173938f26ea17f405f93770b621b3200ec01d03d21ab4025847d01be56c4132816704610076306833103d21ab4025862d07a211f406f95b104ca05c401692bf01a1004e009804a80330eec148401384ba007401b860f052200ac032845b03d2054c1908019010e017c2d980270c5a0ca43768995271e4dd401082270226034c0094037803a0a3497a8291077600dc0644047887a11241208fba806f07a4013802b00be0554032815306da233414885b326ea4f0c2368013199a28140c6837d0562035a00ec1e900e2054c0f482d30d5a007401b845508a2009c1168047083a08f42094047803a097401b845508b2011c0f484510d5a1f0415b9475056613242f88027086a56ec2998531030a029c0bb4047808e007401b845104ba054c0aa81e90d5a009c18d8715045a1f4406c807e808f097400e803708aa11442f9894f062a528201bc1e905d201c41c982c50f16011c01b872f103a1e54411807f062225a497185d525fa1284282859d141100de3c5836b06c60da44d4803702c1011e0f483930f160b1423a836b03d20974316807107260ba4162878b003a11d440e87931032054c2f985f1004e030407180b5008e07d413d82c308c5011e9ef8046816b055405a40e38e0e038a060c1e907260ba4162878b003a11d440e879310321c1c06080e38a8647f42ab8a3a818309740f480710726012c0aa801d01824b8c05ac035062e118c05a8012818307a41748071058a1e2c00e8475103a1e4c40c87951046055432881610622251426e864f09a2084c04f83c7135e251a023c2c525c6106c0ef802301c6159c20d8023021a1e4c40c87950ed203041a293dd218a086485c85db0d6616b423385bd008d038e2a18557264228ea060c68d08364f74011401d853600749ba81e9004e1ab41168392803b0a6c0f489c908da56ac00e829a817f133c08294f502ca210c58740a7901618ac316804b0be617c416580a715f2309409083470fa502d668f845b0d2e065a058c55d032e48f4a3a4001837a06d46398000813705c446d86c5102a4c8c93583db222d008e0718ba901362604aab8c4b00462ad40f281888137026c0118ab4813731b43868ba92ab61e6439d81df01620394075809b1936148c2498135194a1a7c11e87d2816331b438680c3194a18342918135047a1a7c058849d0fa6326a058c1350186329411e80c117be02fc6368ba92ab61e443c287990e76088c07392811652024c2a181d10a2e237c0ce8cb318ae0de435d83d90381008e0768a2b18da212c0018cb70936326c636830d0a1202d46e88543195a008c21084b3016103b62848c6d061a211c65b80f1093a326c0768023165103c64258c6c81db142438580ed196622443fa879b2aca31b2076c0031456124c652860d246610745ef847907961c7c0938cad16da3102058c00304920722011c0ed17521a1c0a1850918da0c3401e831d0ad6212c01185432aae03c4058819e81e331b4284830d0ad6212c0118a2b035637442498cad194a04fc11e84b50fa503b62848c6d061a55943ca874d01e203b462040f1929e00f2070c5870b2e178c1b040cf8bda1eba066c06506e6017c1bf80271c1a1bfc130801f019901260ce8138802b00140018ab080172e640058bbf002a29cc27e8dc0801701245398bcd019e150c2a98547001607445e240cf809229cc09a8005019e03841748b9902de4a040cc863118e648ba070c00b179a03c45cc40cf81c20ba40678b9881c301240cd8a728093045c070804904d1045e07089e5022e) (ReplayFast.packedGroup 6 0x945438a2919462e9c015cc6b0053077c43d922922dd009600883d100370ebc0204011805200440128003003e18ac015803502c64dd4009801b004e18b452195ab0bc6037427082bf0e9205444288082806b564490f402b804a007c9ba801b275900a600d8025003e4dd49d68011004e004c01485870b62138405d4029804a007c02a85fc803700941ed80130756007c008800300524f8c01581350816074c05c855f0036012420f80a08057009400f8029000601ac015855f116a13242d884e7036100ae01283db0026007c0088003005616c405e82bf0e92054406483130042017a015c0110026009400f938f07c60f849e185fd045e04cc316804b007205745218608805300941f080130756007c008800316da12cc014938f004e004c03584cd099216c411287cb0ab24f0c6668ddf09fe0ae2014c4b316da0f8c1f08003026a31cca2c91a100ca026c376931b026100960088003002601c416182d3070a00941d580bb0b621a7c8c382b900522db427f94590b86242a014c0030022004c038802505860e141d580bb18e61ab413d80290b1e178cad591e6805316c409a802712aa17f4154802b17090096009800300e231cc169925904f64f7c1c19375072643d422a84128023000c13d8035002201d435687c0802301443168013009e000c008807118e656ac19a93df0dda00a48c64011803e4dd402880350c5a18ac009827b009e000c1c983ef2842004419284e70999004600986ab0022012c009802706f20e0460b851f015e1054012803d0262010c3a1808915010146316862b0026013c00185c72342014403a89a50886198402c813b09ce043c0b440518b8e468403892bf00a101d600f812e80b3171c00991a1006a09ec4d2866109ce5114192864909a100d6316862b0026013c013803503f6171c9f6837f10aa037423e88f8806b004c0278027006a4f642708df900ab178c1c940358c5a18ac16885b1002609ec00183391a8a0a5402a80710e4a0fc400f812f0e8656f49e18ccd05ce01640e182df06ce04b41ed84c90a8600d404294010eae029202cc0032b560e3439b80a90ead0156315862d0b623514168801304f6009c8e3814900aa170c096868501ba1f4c2a084c90336157a02ac01318e618b42d88003064a333400f86ad06e204c2028c5c70dd2468201ac9bf05f6209c0c09102805309ec273802907ca4dd4009800300e21ab407a874103ca00d42608d94806b004c08483248053004c001802700e21d048f381b503ca56ac1be83810c821b84098401f8c5a18ac1dd83f10be217cc0138013081a007c03b83390052569c2e38059040e43dc02882d9012a18bc09d95ab05f20264182845921c60e6454240298be2009c00f80770c5a18ac19c83bb00520a843e9857b112d00a61dd85f10be6009c00f80770c5a18ac19c8029011e0a2c0c140298776004c2f88027003e01dc316862b06720fc421b80430a3a1cdc5418143067a1ec403a80fd00a9007e316862b0026007c15082d10575007e00185f30be20eec315862d006a004c206807b009e1f4c1938011003e079c014895b09fd00a62f985f100060eec20680350c5618b403d87d30af60c9c00f81e70d6226b49f584c90a861f4400985f10006009c270862b04c2070c639811f010a01749d582810456075a00fc0030776103400980350be2009c270862b0c5a17cc03d87d30af60c9c35885c307ba0ae41a6801f227e0cdc1bb804b026210540e18c731bba2e1408f808500ba0a042a1850103ad007e00983bb006a10342f8862d0fa60c9c3638737006a155c009838d0ace05aa008c02705760afc19982e30022007c0148e0080f7009c0098a1f05ca1b5c17081c30e4a09f470b8130806b0eec206862d0c5617c42f980270026171c02c820721ee1684028809505b204eca35863f2b5606ec0d9845508b2065c1be82bc8043015c0594009802601ec15d8009006a000c03e846d081652fc01083bb016600c203ec03500fa1144001801300f60aec004802102c256ac639807080fb004c03d82bb001200c40bf8020806b1fcc009807b057600242d983af10d605144da80350b4624d40204035936a004c03d82bb006901ee00b89b500b718b43158017004e002400983bb098a130c02d869309c2464419595a5018e1a240b5405b802e16cc1dd801300ae00ec000862b0c5a0b4401393c3230e0ae40408130802f11b400b862d0c560b440018027098a347c00983310be21f4c2708393098605645338d8f0b921bb429c81a711be1cdc98c816a802f005c1354035875e00244e08040802f002400b865d10d604f41d781eb0081005e262803f1a3e16cc3f980170236051403485a31269005e2628d1f00b500262d9801300121fcc00b893910d605142d18128802f004c00489b50fe60e4c51089388013009c14a85b3002601f403d8035098613142708017232217c42f195a5006236240ce817b00120a8c2bb4047808e031203ec013008501ee316862b052a0ce203bc01309c101ce00986aa80df21848f3406da7da0e32031d30d0079017e1b58c0e80bb4c9c983405b833e0e02029c05d02510106025803700260e3402085b500760134099805b00da0524002825904a6091c0db84c5019a014c0348d4508da130c048889f158d014e2da80052b1e019c333404180760e34026813300da)) (q (ReplayFast.packedGroup 5 0x1744004903e80230ebc0298040801700fc7ce4007802603dc008800300161aac01f82091f3a001c4b640118026015c00a80050006228c000814a801b004c73a82171d5d002609b8005003209aa000c0110032007c06580010b62006400f800d0022000c0138013001200a42fe93c308da0384568808d0e4a03243a1804680130064008840d0002006400f85b1001a00440018027002617f49e18ccd01c2032400483130292084c1a4817c8013000c01380010b62006400f93c3002602041e1801a8003006400f800d0022000c0138013003a0024032840d006206b406481f300420afc0408001278604c2004c073004a008c00e862d0c56006400f800d0022000c0138013005200ec0d6803d120a073c6b1842b084a229421d843d14ee195c1c583290abe0c842fe86ed0012063c0ad40298032004420640258032007c00880ca8047006400f800300e6003400e8011004e17f4070841e803b006400883b0803300340018027002600642708023007a0074971830b0589008e01185f30026009c00c84e10c5a18ac008802508fe070c63981f5261900960018027002218ac31680190026138401185f3023a009400692e312821c04015803508b211540d3859911be106c05b88d3147600a4026895f059500d600180710056008c001800d1282004c013801909c24b8c38080110c5618b42f9811d004a166420d803503ca010a01ac0b711a628ec2ab84630d5a4b6a015c02308b6347c0098003004e0064270800d0c5a17cc008862b004a299c014c027023a01c446f8599018a02dc04b841a804b008c2f980130006009c00c84e1001a00441e88d1f08da52fc3c592e3004a0fe42028e9f205a1a4485d8017048a35141f9402580220f44009800314ce1cda011c00d05360076008862b08fe004c63981a68033003400880270be2038414d400d801a0044136400d8026003438a93d9232219e400c401b800204c200cc0c70719003600d85b10022000c00c801f081a11b49c793c3044a00ec262805b199a351403080692486024cac793950526019c6b18147003a00340eb836b275500367df90c9047e003200ec14f00ba060400e4019804a000c01581a50032329451580230ad10066012801b0056193c0018035004e004c00c89dd14220dac42581e322da4a04a7c89c3144a150c0e8841a80331c0401c884b00522e84555801903ca3244021c88902ad00a6014856910e64dc40f2816c807331942b484fb04ce066c24c40358006133c08293dd250208dc41b8c6503ee2842015c003174e328c514802b1971006e0128013150e1aac00d80351971006e008801b081900d600180130d56) (q (ReplayFast.packedGroup 3 0x1734037400b801600241e880f7000e000c01f86ab1c1a17ec07f843708aa00dc0068195005e0ed43d38733014601e43b5817512d9002e00386ab0012001402b953701ee000c0564009800a03ec0798057001e001c01d85cb013a0024331810b002d00263558007800e015c0028003001200cc03140098022001c09480d52b6a0014025847d2aa2015ca9b80030bf6051443088c6800f00240038057000a000ca9b800b257e01b423e86190e2e0d74022838d0b8e48fc09f913703b20a8419f85371255002e97a82790719001e00380098006015c07b8005106640fc005808a800f015c0038011000a0f9c1e88c8d005a) (ReplayFast.packedGroup 0 0x826b03d2001c02b800b00120014a9b80f700061aac70685fb015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35150 : (runProg 6 (evenMask 217) (s35150,get4 s35150 0) p35150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h48 h68 h74 h84 h86 h88 h96 h104 h106 h108 h116 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R (R Z7624 u108 108) u116 116),(R u1 Z3 1)⟩,⟨(R u20 Z926 20),Z4826,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1830,Z5548,Z1830,Z1830⟩,⟨Z2806,(R (R Z6644 u104 104) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),Z4072,(R Z7718 u108 108),(R u65 Z225 65)⟩,⟨Z1265,Z4970,Z1265,Z1265⟩,⟨Z2029,(R (R Z5731 u96 96) u126 126),Z2029,Z2029⟩,⟨(R u127 Z3062 127),Z6983,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4374,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,Z5125,Z1407,Z1407⟩,⟨Z2251,Z6058,Z2251,Z2251⟩,⟨(R u63 Z3265 63),(R Z7122 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z691,(R Z4586 u126 126),Z691,Z691⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R Z5352 u86 86) u96 96),(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R u49 Z2518 49),(R Z6338 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3577,(R Z7382 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,Z7646,(R u65 Z29 65)⟩,⟨Z1027,Z4860,Z1027,Z1027⟩,⟨Z1901,Z5579,Z1901,Z1901⟩,⟨(R (R Z2881 u24 24) u54 54),Z6700,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z269,Z4136,(R (R Z7749 u104 104) u108 108),Z269⟩,⟨Z1298,(R Z5007 u96 96),Z1298,Z1298⟩,⟨(R u48 Z2048 48),Z5765,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3101,(R Z7009 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R Z485 u42 42),(R Z4428 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1446 u84 84) u96 96),Z5151,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R Z2319 u47 47),(R Z6120 u74 74),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3325,(R (R Z7157 u74 74) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),Z4676,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5374 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z6458,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3633,(R Z7431 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R Z7672 u104 104),(R u1 Z100 1)⟩,⟨(R u18 Z1082 18),(R Z4882 u126 126),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1931,(R Z5616 u126 126),Z1931,Z1931⟩,⟨(R u113 Z2946 113),Z6922,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4184,(R (R Z7800 u104 104) u116 116),(R u15 Z308 15)⟩,⟨Z1341,Z5030,Z1341,Z1341⟩,⟨(R u106 Z2168 106),Z5794,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3164 127),(R Z7057 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z562,Z4482,Z562,Z562⟩,⟨Z1493,Z5181,Z1493,Z1493⟩,⟨Z2347,(R Z6168 u74 74),Z2347,Z2347⟩,⟨Z3415,Z7306,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z750 79),(R Z4740 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1752 106),(R Z5406 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2633 113),Z6520,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3682,(R Z7470 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4018,Z7697,(R u68 Z178 68)⟩,⟨Z1181,(R Z4938 u86 86),Z1181,Z1181⟩,⟨(R u118 Z1970 118),(R Z5707 u126 126),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3006,Z6959,Z3006,Z3006⟩⟩,⟨⟨Z349,(R Z4292 u86 86),Z349,Z349⟩,⟨Z1389,(R Z5080 u86 86),Z1389,Z1389⟩,⟨(R Z2211 u47 47),Z5860,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7104 u74 74) u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4542 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R Z5330 u86 86),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6274 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3491,Z7343,Z3491,Z3491⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4791 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1799,Z5509,Z1799,Z1799⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6584 u108 108),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3737,Z7582,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R Z7631 u116 116),(R u1 Z9 1)⟩,⟨(R Z964 u84 84),Z4830,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1844 u4 4),Z5553,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u127 Z2834 127),Z6660,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4086,(R (R Z7724 u108 108) u116 116),(R u65 Z233 65)⟩,⟨Z1280,Z4981,Z1280,Z1280⟩,⟨Z2034,(R (R Z5746 u96 96) u126 126),Z2034,Z2034⟩,⟨Z3079,Z6988,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z447 65),Z4382,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1411 20),Z5135,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u48 Z2261 48),Z6072,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3269 63),(R Z7127 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z706,Z4600,Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5360 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6416,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3594,(R Z7391 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R Z7653 u104 104),(R u65 Z34 65)⟩,⟨(R Z1046 u17 17),Z4866,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1913,(R Z5598 u96 96),Z1913,Z1913⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z6889 u74 74),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z273,(R Z4148 u96 96),(R (R Z7760 u108 108) u116 116),Z273⟩,⟨(R u18 Z1305 18),Z5012,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2083,Z5776,Z2083,Z2083⟩,⟨(R Z3120 u108 108),(R Z7016 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4448,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,(R Z5156 u126 126),Z1465,Z1465⟩,⟨Z2328,(R Z6136 u74 74),Z2328,Z2328⟩,⟨Z3372,(R (R Z7167 u74 74) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z732 15),(R Z4692 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5381 u86 86) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6472,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3642,(R Z7439 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3980,(R (R Z7679 u108 108) u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1142,Z4896,Z1142,Z1142⟩,⟨Z1939,Z5641,Z1939,Z1939⟩,⟨(R u113 Z2955 113),Z6926,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4258 u86 86),(R (R Z7823 u104 104) u108 108),(R u15 Z317 15)⟩,⟨Z1366,Z5045,Z1366,Z1366⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z5806 u126 126),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3183,(R Z7067 u74 74),Z3183,Z3183⟩⟩,⟨⟨Z581,Z4508,Z581,Z581⟩,⟨Z1497,Z5190,Z1497,Z1497⟩,⟨(R u48 Z2352 48),Z6244,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3432,Z7326,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z754 79),Z4749,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1761,(R (R Z5411 u86 86) u126 126),Z1761,Z1761⟩,⟨(R Z2645 u116 116),Z6540,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3690,(R (R Z7480 u108 108) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),Z4032,Z7701,(R (R u68 Z188 68) u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4942 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1980,(R Z5714 u96 96),Z1980,Z1980⟩,⟨Z3018,Z6965,Z3018,Z3018⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4310 u86 86) u126 126),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1394,(R Z5086 u86 86),Z1394,Z1394⟩,⟨Z2230,(R Z5872 u126 126),Z2230,Z2230⟩,⟨(R u127 Z3251 127),(R Z7109 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4550 u96 96) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1514,(R Z5335 u86 86),Z1514,Z1514⟩,⟨(R u48 Z2466 48),(R Z6282 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3510,Z7349,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z4798 u86 86) u126 126),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1813,(R Z5531 u126 126),Z1813,Z1813⟩,⟨(R u113 Z2739 113),(R Z6602 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3758,Z7587,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R Z7636 u104 104),(R u65 Z21 65)⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z4849 u96 96),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1873,Z5560,Z1873,Z1873⟩,⟨(R u127 Z2846 127),(R Z6674 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,Z4100,(R Z7731 u116 116),Z244⟩,⟨Z1286,Z4989,Z1286,Z1286⟩,⟨(R u48 Z2038 48),Z5753,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3087,Z6993,Z3087,Z3087⟩⟩,⟨⟨(R Z455 u74 74),Z4392,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1423,(R Z5139 u96 96),Z1423,Z1423⟩,⟨Z2300,(R Z6084 u108 108),Z2300,Z2300⟩,⟨(R u63 Z3273 63),(R (R Z7134 u74 74) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z713,Z4628,Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5364 u86 86) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6430 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3614,Z7413,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7662 u108 108),(R u1 Z42 1)⟩,⟨Z1065,Z4871,Z1065,Z1065⟩,⟨Z1920,(R Z5606 u96 96),Z1920,Z1920⟩,⟨(R u49 Z2917 49),(R (R Z6894 u74 74) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z288,Z4156,(R (R Z7777 u104 104) u108 108),Z288⟩,⟨Z1315,Z5018,Z1315,Z1315⟩,⟨(R Z2108 u42 42),Z5781,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3124,(R Z7024 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z543 79),Z4464,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1479,Z5162,Z1479,Z1479⟩,⟨Z2338,(R (R Z6144 u74 74) u104 104),Z2338,Z2338⟩,⟨Z3378,Z7295,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R Z4706 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1733 u42 42),(R Z5387 u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6484 u116 116),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3649,Z7444,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R Z7686 u116 116),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R Z4905 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u118 Z1956 118),(R Z5660 u96 96),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2978,Z6935,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4270 u86 86) u96 96),(R Z7829 u104 104),(R u79 Z331 79)⟩,⟨Z1375,Z5054,Z1375,Z1375⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z5815 u126 126),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3200,(R (R Z7077 u74 74) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R Z591 u4 4),(R Z4516 u96 96),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1502,(R (R Z5316 u86 86) u96 96),Z1502,Z1502⟩,⟨(R u48 Z2363 48),Z6252,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3452,Z7334,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z759 15),Z4758,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1774,Z5418,Z1774,Z1774⟩,⟨(R u20 Z2665 20),Z6556,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3704,Z7568,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u84 84),(R Z4046 u126 126),(R Z7707 u108 108),(R (R u68 Z192 68) u84 84)⟩,⟨Z1247,(R Z4947 u86 86),Z1247,Z1247⟩,⟨Z1990,(R Z5719 u96 96),Z1990,Z1990⟩,⟨(R u63 Z3037 63),Z6972,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4330,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u20 Z1399 20),Z5105,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2237 u108 108),(R Z5942 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z7113 u74 74) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4560,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1518,(R Z5340 u86 86),Z1518,Z1518⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6306,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3536,(R Z7357 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4816,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1818,(R Z5536 u96 96),Z1818,Z1818⟩,⟨(R u118 Z2782 118),Z6616,(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3762,(R Z7594 u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,Z7642,(R u65 Z25 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),(R Z4854 u96 96),(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨Z1894,Z5572,Z1894,Z1894⟩,⟨(R u127 Z2852 127),(R Z6686 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z262,Z4116,(R Z7741 u104 104),Z262⟩,⟨Z1291,(R Z5002 u96 96),Z1291,Z1291⟩,⟨Z2042,Z5759,Z2042,Z2042⟩,⟨Z3094,Z6997,Z3094,Z3094⟩⟩,⟨⟨(R Z481 u42 42),Z4416,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5146 u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2312,Z6100,Z2312,Z2312⟩,⟨Z3317,(R Z7151 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R Z720 u74 74),Z4642,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1630 u24 24),(R (R Z5370 u86 86) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2535 113),Z6446,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3618,Z7424,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R Z7667 u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1072 u86 86),Z4877,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1925,Z5611,Z1925,Z1925⟩,⟨(R u49 Z2930 49),Z6917,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z297 u86 86),Z4170,(R Z7791 u116 116),(R Z297 u86 86)⟩,⟨(R (R Z1335 u74 74) u82 82),Z5023,(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R u106 Z2115 106),(R Z5788 u126 126),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3136 63),(R Z7035 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4472 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1483,Z5167,Z1483,Z1483⟩,⟨Z2342,(R Z6156 u74 74),Z2342,Z2342⟩,⟨Z3395,(R Z7300 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z746 79),(R Z4730 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1737 u42 42),(R Z5394 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2597 49),Z6504,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3663,(R Z7458 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4008 u96 96),Z7691,(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),Z4916,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u118 Z1960 118),(R Z5679 u126 126),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u106 Z2994 106),Z6940,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4278 u86 86),(R (R Z7843 u108 108) u116 116),(R u79 Z341 79)⟩,⟨Z1382,(R Z5075 u86 86),Z1382,Z1382⟩,⟨Z2193,Z5835,Z2193,Z2193⟩,⟨(R u63 Z3234 63),(R Z7098 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z618,(R Z4524 u96 96),Z618,Z618⟩,⟨Z1506,(R (R Z5326 u86 86) u126 126),Z1506,Z1506⟩,⟨(R u106 Z2381 106),(R Z6266 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3462,(R Z7338 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z763 15),(R Z4786 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1789,(R (R Z5463 u96 96) u126 126),Z1789,Z1789⟩,⟨Z2700,Z6572,Z2700,Z2700⟩,⟨Z3729,(R Z7573 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4060 u86 86),(R (R Z7713 u104 104) u108 108),(R u1 Z201 1)⟩,⟨(R Z1260 u17 17),(R Z4955 u96 96),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2024 u104 104),(R Z5726 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3051 127),Z6978,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4360,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u20 Z1403 20),Z5113,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u48 Z2247 48),Z6040,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3259 127),(R Z7118 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z682,Z4572,Z682,Z682⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5344 u86 86),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6322 u104 104),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3553,(R Z7367 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z4821,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1823,(R (R Z5541 u96 96) u126 126),Z1823,Z1823⟩,⟨(R u118 (R Z2802 u86 86) 118),(R (R Z6634 u104 104) u108 108),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,⟨Z3767,(R (R Z7615 u104 104) u116 116),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3797,(R Z7626 u108 108),(R u1 Z4 1)⟩,⟨Z937,(R Z4827 u96 96),Z937,Z937⟩,⟨Z1832,Z5549,Z1832,Z1832⟩,⟨(R u63 Z2814 63),(R Z6652 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4080 u96 96),Z7719,(R u65 Z226 65)⟩,⟨Z1267,Z4973,Z1267,Z1267⟩,⟨Z2031,(R Z5741 u96 96),Z2031,Z2031⟩,⟨(R u127 Z3063 127),(R Z6985 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4376,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1408 20),(R Z5127 u96 96),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2252,Z6060,Z2252,Z2252⟩,⟨(R u63 Z3266 63),(R (R Z7123 u74 74) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z694,(R Z4588 u126 126),Z694,Z694⟩,⟨Z1553,(R Z5353 u86 86),Z1553,Z1553⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6340 u116 116),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3578,(R Z7385 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R Z7647 u108 108),(R u65 Z30 65)⟩,⟨Z1031,Z4862,Z1031,Z1031⟩,⟨Z1905,(R Z5580 u126 126),Z1905,Z1905⟩,⟨(R (R Z2882 u24 24) u54 54),(R Z6708 u116 116),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z270,Z4138,(R Z7750 u104 104),Z270⟩,⟨(R u18 Z1299 18),(R Z5009 u96 96),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2049,Z5766,Z2049,Z2049⟩,⟨Z3110,(R Z7011 u108 108),Z3110,Z3110⟩⟩,⟨⟨Z512,Z4430,Z512,Z512⟩,⟨Z1447,Z5152,Z1447,Z1447⟩,⟨(R Z2321 u47 47),(R Z6124 u74 74),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3326,(R (R Z7163 u74 74) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z727 15),Z4684,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5376 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,Z6460,Z2541,Z2541⟩,⟨Z3637,Z7433,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R Z7673 u108 108),(R u1 Z101 1)⟩,⟨Z1084,Z4889,Z1084,Z1084⟩,⟨Z1933,Z5620,Z1933,Z1933⟩,⟨(R u113 Z2947 113),Z6923,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4186 u126 126),(R Z7811 u108 108),(R u15 Z309 15)⟩,⟨Z1343,Z5033,Z1343,Z1343⟩,⟨(R u106 Z2170 106),(R Z5795 u126 126),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3165 127),(R Z7058 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z565,Z4492,Z565,Z565⟩,⟨Z1494,Z5184,Z1494,Z1494⟩,⟨Z2348,Z6234,Z2348,Z2348⟩,⟨Z3417,Z7320,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),Z4741,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1753 106),(R (R Z5407 u86 86) u126 126),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2634 113),(R Z6522 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3683,(R (R Z7471 u104 104) u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4020,(R Z7698 u104 104),(R u68 Z180 68)⟩,⟨(R u88 Z1218 88),(R Z4939 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z1972 u104 104),(R Z5708 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u106 Z3007 106),Z6960,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z353,(R Z4294 u86 86),Z353,Z353⟩,⟨Z1390,(R Z5082 u86 86),Z1390,Z1390⟩,⟨(R Z2212 u47 47),(R Z5862 u126 126),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3248 127),(R Z7106 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4544 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1511,(R Z5331 u86 86),Z1511,Z1511⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6276 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3493,(R Z7346 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4793 u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1800,(R Z5510 u96 96),Z1800,Z1800⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6588,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3739,(R Z7583 u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3828,Z7633,(R (R u1 Z18 1) u17 17)⟩,⟨(R Z965 u84 84),Z4836,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u68 Z1848 68),Z5554,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u127 Z2837 127),(R Z6664 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4088,(R Z7726 u108 108),(R u65 Z237 65)⟩,⟨Z1282,Z4982,Z1282,Z1282⟩,⟨(R u48 Z2035 48),(R Z5750 u96 96),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3083,(R Z6989 u116 116),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z449 65),Z4384,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1412 20),Z5136,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2262,(R Z6076 u104 104),Z2262,Z2262⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7128 u74 74),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z707,Z4604,Z707,Z707⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5361 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z6420,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3595,(R Z7392 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3864,(R Z7655 u108 108),Z35⟩,⟨(R Z1048 u17 17),(R Z4867 u126 126),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1917,(R Z5599 u96 96),Z1917,Z1917⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6890 u74 74),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z277,Z4150,(R Z7762 u108 108),Z277⟩,⟨(R u18 Z1306 18),Z5013,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2095,Z5777,Z2095,Z2095⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7017 u104 104) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z524 15),Z4450,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,Z5157,Z1470,Z1470⟩,⟨Z2329,(R Z6138 u74 74),Z2329,Z2329⟩,⟨Z3373,(R Z7169 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z735 15),Z4700,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5382 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6474 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3644,Z7440,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3986 u86 86),(R Z7681 u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1150 u24 24),(R Z4897 u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1942,(R Z5653 u96 96),Z1942,Z1942⟩,⟨(R u113 Z2956 113),(R Z6927 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4260 u86 86),(R (R (R Z7824 u104 104) u108 108) u116 116),(R u15 Z318 15)⟩,⟨Z1369,(R Z5046 u126 126),Z1369,Z1369⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5808,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3196,(R Z7069 u74 74),Z3196,Z3196⟩⟩,⟨⟨Z588,(R Z4510 u126 126),Z588,Z588⟩,⟨Z1499,(R Z5191 u126 126),Z1499,Z1499⟩,⟨Z2356,Z6246,Z2356,Z2356⟩,⟨Z3433,Z7331,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z755 79),(R Z4752 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,(R Z5415 u86 86),Z1765,Z1765⟩,⟨(R u20 Z2656 20),(R Z6544 u104 104),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3691,(R Z7482 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),Z4040,(R Z7702 u116 116),(R u68 Z189 68)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4943 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z1981,(R Z5715 u96 96),Z1981,Z1981⟩,⟨(R u63 Z3019 63),(R Z6968 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z4322,(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1395,(R (R Z5087 u86 86) u126 126),Z1395,Z1395⟩,⟨Z2231,Z5890,Z2231,Z2231⟩,⟨(R u127 Z3252 127),(R Z7110 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4551 u96 96) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1515,(R Z5337 u86 86),Z1515,Z1515⟩,⟨(R u48 Z2467 48),(R Z6284 u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3512,(R Z7350 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z4800,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1814,(R Z5532 u96 96),Z1814,Z1814⟩,⟨(R u113 Z2743 113),(R Z6604 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3759,Z7588,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R Z7638 u108 108),(R u65 Z22 65)⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z4850 u96 96),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1885,Z5561,Z1885,Z1885⟩,⟨(R u127 Z2847 127),(R Z6676 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,Z4104,(R Z7734 u104 104),Z247⟩,⟨Z1287,(R Z4991 u96 96),Z1287,Z1287⟩,⟨(R u48 Z2039 48),Z5755,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3088,(R Z6994 u104 104),Z3088,Z3088⟩⟩,⟨⟨Z460,Z4400,Z460,Z460⟩,⟨Z1424,(R Z5142 u96 96),Z1424,Z1424⟩,⟨Z2301,Z6088,Z2301,Z2301⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7136 u74 74),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z717,Z4630,Z717,Z717⟩,⟨(R Z1627 u24 24),(R (R Z5365 u86 86) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2532 113),(R Z6432 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3615,Z7417,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3874,Z7663,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1069,Z4873,Z1069,Z1069⟩,⟨Z1922,(R (R Z5607 u96 96) u126 126),Z1922,Z1922⟩,⟨(R u49 Z2920 49),(R Z6895 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z291,Z4158,(R (R Z7779 u104 104) u116 116),Z291⟩,⟨Z1318,Z5019,Z1318,Z1318⟩,⟨(R u106 Z2110 106),(R Z5782 u126 126),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3125 63),(R Z7027 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4466 u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1480,Z5163,Z1480,Z1480⟩,⟨Z2339,(R Z6148 u74 74),Z2339,Z2339⟩,⟨Z3380,Z7296,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R Z4708 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1734 u42 42),(R Z5388 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6492,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3656,(R Z7446 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,Z7688,(R u65 Z127 65)⟩,⟨(R u88 Z1156 88),(R Z4910 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1957,(R Z5661 u96 96),Z1957,Z1957⟩,⟨(R Z2989 u42 42),Z6936,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4272 u86 86) u96 96),(R (R Z7831 u104 104) u116 116),(R u79 Z334 79)⟩,⟨Z1376,(R Z5056 u126 126),Z1376,Z1376⟩,⟨Z2189,(R Z5816 u126 126),Z2189,Z2189⟩,⟨(R Z3201 u54 54),(R Z7081 u74 74),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u68 Z599 68),(R Z4518 u96 96),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1503,(R Z5317 u86 86),Z1503,Z1503⟩,⟨(R u48 Z2364 48),Z6256,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,Z7335,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),Z4759,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1782,Z5429,Z1782,Z1782⟩,⟨(R u20 Z2666 20),(R Z6558 u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3716,Z7569,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u84 84),(R Z4048 u126 126),Z7708,(R (R u68 Z193 68) u84 84)⟩,⟨Z1248,(R Z4949 u86 86),Z1248,Z1248⟩,⟨(R Z2001 u47 47),(R Z5720 u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z3045 127),Z6974,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4332,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1400,Z5106,Z1400,Z1400⟩,⟨(R Z2238 u108 108),Z5950,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7114 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z669,Z4566,Z669,Z669⟩,⟨Z1519,(R (R Z5341 u86 86) u96 96),Z1519,Z1519⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6312,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3538,Z7358,Z3538,Z3538⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),Z4817,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨Z1819,(R Z5537 u96 96),Z1819,Z1819⟩,⟨(R u118 Z2791 118),(R Z6620 u116 116),(R u118 Z2791 118),(R u118 Z2791 118)⟩,⟨Z3763,Z7597,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,Z7643,(R u65 Z26 65)⟩,⟨Z1023,(R Z4857 u96 96),Z1023,Z1023⟩,⟨Z1896,Z5575,Z1896,Z1896⟩,⟨Z2855,(R Z6688 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z263,(R Z4120 u126 126),(R Z7743 u108 108),Z263⟩,⟨(R u18 Z1293 18),(R Z5003 u96 96),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u48 Z2044 48),(R Z5760 u126 126),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3095,(R Z6998 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R Z482 u42 42),(R Z4420 u126 126),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5147 u96 96) u126 126),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2313,(R Z6106 u74 74),Z2313,Z2313⟩,⟨Z3318,(R (R (R Z7153 u74 74) u104 104) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z721,Z4644,Z721,Z721⟩,⟨(R Z1631 u24 24),(R (R Z5371 u86 86) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2536 113),Z6448,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3619,Z7426,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3880,(R (R Z7668 u104 104) u108 108),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1074 u86 86),Z4878,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1926,Z5612,Z1926,Z1926⟩,⟨(R u49 Z2932 49),Z6919,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z298 u86 86),Z4172,(R Z7795 u116 116),(R Z298 u86 86)⟩,⟨(R (R Z1338 u74 74) u82 82),Z5024,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u106 Z2116 106),Z5790,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3140 63),(R Z7053 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4474,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z5169,Z1490,Z1490⟩,⟨Z2343,(R (R Z6158 u74 74) u116 116),Z2343,Z2343⟩,⟨Z3397,Z7301,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),(R Z4732 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1749 106),(R Z5395 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2598 49),(R Z6514 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3668,Z7464,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4010,(R Z7692 u108 108),(R u68 Z172 68)⟩,⟨(R u88 Z1162 88),Z4919,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u118 Z1967 118),(R Z5686 u126 126),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2995,(R Z6941 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z343 79),(R Z4282 u86 86),(R (R Z7847 u108 108) u116 116),(R u79 Z343 79)⟩,⟨Z1383,(R (R Z5077 u86 86) u96 96),Z1383,Z1383⟩,⟨Z2197,(R Z5836 u126 126),Z2197,Z2197⟩,⟨(R u63 Z3237 63),(R (R Z7100 u74 74) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4532 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1507,(R Z5327 u86 86),Z1507,Z1507⟩,⟨Z2383,(R Z6268 u104 104),Z2383,Z2383⟩,⟨Z3465,Z7339,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4788 u86 86) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1796,Z5464,Z1796,Z1796⟩,⟨(R u49 Z2717 49),(R Z6576 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3730,(R Z7575 u116 116),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4062,(R Z7714 u104 104),(R u1 Z206 1)⟩,⟨(R Z1261 u17 17),Z4964,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2025 u104 104),(R Z5727 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3056 127),(R Z6979 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z4364,(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1404,(R Z5114 u126 126),Z1404,Z1404⟩,⟨(R u48 Z2248 48),Z6044,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3260 127),(R Z7119 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,Z4580,Z688,Z688⟩,⟨(R (R Z1549 u96 96) u126 126),(R Z5349 u86 86),(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨(R u49 Z2509 49),(R Z6330 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3560,(R (R Z7378 u104 104) u108 108),Z3560,Z3560⟩⟩,⟨⟨Z917,Z4823,Z917,Z917⟩,⟨Z1824,Z5542,Z1824,Z1824⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R Z6636 u104 104) u108 108),(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩,⟨Z3773,(R Z7617 u104 104),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R Z7627 u116 116),(R u1 Z5 1)⟩,⟨Z960,Z4828,Z960,Z960⟩,⟨Z1835,(R Z5550 u126 126),Z1835,Z1835⟩,⟨(R u63 Z2815 63),(R Z6654 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4082,(R Z7720 u116 116),(R u65 Z227 65)⟩,⟨Z1268,Z4977,Z1268,Z1268⟩,⟨(R u48 Z2032 48),(R (R Z5742 u96 96) u126 126),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3068,Z6986,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),(R Z4378 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1409 20),Z5128,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u48 Z2259 48),Z6064,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7124 u74 74),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z695,Z4590,Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5354 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z6404,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3589,(R Z7388 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,Z7648,(R u65 Z31 65)⟩,⟨Z1032,Z4863,Z1032,Z1032⟩,⟨Z1906,Z5584,Z1906,Z1906⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6885 u74 74),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z271,Z4142,(R (R Z7751 u104 104) u116 116),Z271⟩,⟨(R u18 Z1302 18),(R Z5010 u96 96),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u48 Z2050 48),(R Z5767 u126 126),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7012,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z513 15),Z4432,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1452,Z5154,Z1452,Z1452⟩,⟨Z2326,(R Z6128 u74 74),Z2326,Z2326⟩,⟨Z3327,(R (R (R Z7164 u74 74) u108 108) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),Z4686,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5379 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),Z6462,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3639,Z7434,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3976,(R Z7675 u116 116),(R u1 Z103 1)⟩,⟨(R u18 Z1093 18),Z4892,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1935,Z5623,Z1935,Z1935⟩,⟨(R u113 Z2952 113),Z6924,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4188 u126 126),(R Z7812 u116 116),(R u15 Z314 15)⟩,⟨Z1356,Z5034,Z1356,Z1356⟩,⟨(R u106 Z2179 106),Z5802,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3166 127),(R (R Z7061 u74 74) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z569,Z4494,Z569,Z569⟩,⟨Z1495,Z5185,Z1495,Z1495⟩,⟨(R u48 Z2350 48),Z6236,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3418,Z7321,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z752 79),Z4742,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z1755 106),(R Z5409 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2635 113),(R Z6524 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3684,(R Z7473 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4028,Z7699,(R u68 Z182 68)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4940 u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1977,(R Z5709 u96 96),Z1977,Z1977⟩,⟨(R u106 Z3011 106),Z6962,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4306 u86 86),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1392,(R Z5083 u86 86),Z1392,Z1392⟩,⟨(R Z2214 u47 47),(R Z5867 u126 126),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3249 127),(R Z7107 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4546 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,(R Z5332 u86 86),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6278,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3495,Z7347,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z785 79),(R Z4796 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1808,(R Z5521 u96 96),Z1808,Z1808⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6592 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3741,Z7584,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,Z7634,(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z4838 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5557,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2840 127),Z6670,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4092,(R Z7727 u116 116),(R u65 Z238 65)⟩,⟨Z1283,Z4985,Z1283,Z1283⟩,⟨Z2036,(R (R Z5751 u96 96) u126 126),Z2036,Z2036⟩,⟨Z3085,Z6991,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z450 65),Z4388,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,(R Z5137 u126 126),Z1413,Z1413⟩,⟨(R Z2266 u42 42),Z6080,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3271 63),(R Z7131 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z711,Z4616,Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5362 u86 86) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6424 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3596,(R Z7396 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7657 u116 116),(R u1 Z40 1)⟩,⟨(R Z1049 u17 17),Z4868,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1918,(R Z5600 u96 96),Z1918,Z1918⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6891 u74 74),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨Z282,Z4152,(R Z7763 u116 116),Z282⟩,⟨Z1307,Z5015,Z1307,Z1307⟩,⟨(R Z2105 u42 42),(R Z5778 u126 126),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7018 u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4460,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z5159,Z1471,Z1471⟩,⟨Z2330,(R Z6140 u74 74),Z2330,Z2330⟩,⟨Z3375,(R (R Z7171 u74 74) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z736 15),Z4702,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5384 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6476 u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3645,(R Z7441 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3990,(R Z7682 u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1151 u24 24),Z4901,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1948 u54 54),(R Z5654 u96 96),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2958 113),(R Z6929 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4262 u86 86),(R (R Z7826 u104 104) u108 108),(R u15 Z320 15)⟩,⟨Z1370,Z5049,Z1370,Z1370⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5809,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R Z3198 u54 54),(R Z7070 u74 74),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R Z589 u4 4),(R Z4512 u126 126),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1500,(R Z5192 u126 126),Z1500,Z1500⟩,⟨Z2358,Z6248,Z2358,Z2358⟩,⟨Z3434,Z7332,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z757 79),Z4756,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1770,(R (R Z5416 u86 86) u126 126),Z1770,Z1770⟩,⟨(R u20 Z2657 20),Z6548,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3697,(R Z7483 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),Z4042,(R Z7705 u104 104),(R (R u68 Z190 68) u84 84)⟩,⟨Z1235,(R Z4944 u86 86),Z1235,Z1235⟩,⟨Z1983,(R (R Z5716 u96 96) u126 126),Z1983,Z1983⟩,⟨(R u63 Z3024 63),Z6970,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R Z4326 u96 96),(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R u20 Z1396 20),Z5103,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2235,Z5902,Z2235,Z2235⟩,⟨(R u127 Z3253 127),(R (R Z7111 u74 74) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4552 u96 96) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,(R Z5338 u86 86),Z1516,Z1516⟩,⟨(R u48 Z2471 48),Z6290,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3517,Z7352,Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4802 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1815,(R Z5533 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2744 113),(R Z6610 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3760,Z7591,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,Z7639,(R u65 Z23 65)⟩,⟨(R u20 Z979 20),(R Z4851 u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1891,Z5563,Z1891,Z1891⟩,⟨(R u127 Z2849 127),(R (R Z6678 u108 108) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z255,Z4112,(R Z7736 u108 108),Z255⟩,⟨Z1288,Z4996,Z1288,Z1288⟩,⟨Z2040,Z5756,Z2040,Z2040⟩,⟨Z3091,Z6995,Z3091,Z3091⟩⟩,⟨⟨Z471,Z4404,Z471,Z471⟩,⟨Z1430,(R Z5143 u96 96),Z1430,Z1430⟩,⟨Z2303,(R Z6090 u116 116),Z2303,Z2303⟩,⟨(R u127 Z3295 127),(R (R Z7140 u74 74) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4632,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1628 u24 24),(R (R Z5367 u86 86) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2533 113),Z6436,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3616,Z7422,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R Z7664 u116 116),(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),Z4874,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1923,Z5608,Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R (R Z6896 u74 74) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4160,(R (R Z7788 u108 108) u116 116),(R Z294 u86 86)⟩,⟨Z1321,(R Z5020 u126 126),Z1321,Z1321⟩,⟨(R u106 Z2112 106),Z5786,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3127 63),(R (R Z7028 u108 108) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4468 u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1481,(R Z5164 u126 126),Z1481,Z1481⟩,⟨Z2340,(R (R Z6150 u74 74) u108 108),Z2340,Z2340⟩,⟨Z3392,Z7298,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),Z4724,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1735,(R (R Z5389 u86 86) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2575 113),Z6496,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3658,(R Z7448 u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4006 u96 96),Z7689,(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),Z4912,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u118 Z1958 118),(R (R Z5662 u96 96) u126 126),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2990 u42 42),Z6937,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4274 u86 86),(R Z7833 u108 108),(R u79 Z335 79)⟩,⟨Z1377,(R Z5073 u86 86),Z1377,Z1377⟩,⟨Z2191,Z5825,Z2191,Z2191⟩,⟨(R Z3203 u54 54),(R Z7095 u74 74),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u68 Z608 68),(R Z4520 u96 96),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1504,(R Z5318 u86 86),Z1504,Z1504⟩,⟨Z2368,Z6260,Z2368,Z2368⟩,⟨Z3458,(R Z7336 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z761 15),Z4762,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1786,(R Z5432 u96 96),Z1786,Z1786⟩,⟨(R u20 Z2667 20),(R Z6560 u116 116),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3719,(R Z7571 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,Z4052,(R Z7709 u116 116),Z194⟩,⟨(R Z1257 u17 17),(R Z4950 u86 86),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z2002 u47 47),(R Z5723 u96 96),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z3049 127),(R Z6975 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u68 Z390 68),Z4338,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1401,Z5109,Z1401,Z1401⟩,⟨(R Z2240 u108 108),(R Z6032 u74 74),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3257 127),(R (R Z7115 u74 74) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,Z4568,Z671,Z671⟩,⟨Z1520,(R Z5342 u86 86),Z1520,Z1520⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6316,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3540,(R Z7359 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u20 (R u18 Z876 18) 20),Z4818,(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨Z1820,(R Z5539 u96 96),Z1820,Z1820⟩,⟨(R (R u118 Z2800 118) u126 126),Z6628,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩,⟨Z3764,Z7599,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3849,Z7644,(R u65 Z27 65)⟩,⟨Z1025,(R (R Z4858 u96 96) u126 126),Z1025,Z1025⟩,⟨Z1899,(R Z5576 u126 126),Z1899,Z1899⟩,⟨Z2859,(R Z6690 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z267,(R Z4126 u86 86),Z7744,Z267⟩,⟨(R u18 Z1296 18),(R Z5004 u96 96),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u48 Z2045 48),Z5762,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3096,(R Z7004 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R Z483 u42 42),Z4422,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1443 u96 96),Z5148,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2316 u47 47),(R Z6108 u74 74),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3320,(R (R Z7154 u74 74) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z722 u74 74),(R Z4646 u126 126),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1659,(R (R (R Z5372 u86 86) u96 96) u126 126),Z1659,Z1659⟩,⟨(R u113 Z2537 113),Z6450,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3620,(R Z7427 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7669 u104 104),(R u65 Z68 65)⟩,⟨Z1075,Z4880,Z1075,Z1075⟩,⟨Z1928,Z5614,Z1928,Z1928⟩,⟨(R u113 Z2940 113),Z6920,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z299 u86 86),Z4178,(R (R Z7798 u104 104) u108 108),(R Z299 u86 86)⟩,⟨(R (R Z1339 u74 74) u82 82),Z5027,(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2135,Z5791,Z2135,Z2135⟩,⟨(R u127 Z3162 127),(R Z7055 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4476,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R Z5171 u126 126),Z1491,Z1491⟩,⟨Z2344,(R (R Z6160 u74 74) u116 116),Z2344,Z2344⟩,⟨Z3399,(R Z7302 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z748 79),Z4737,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1750,(R (R Z5396 u86 86) u126 126),Z1750,Z1750⟩,⟨(R u49 Z2610 49),(R Z6516 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3672,(R Z7465 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4012,Z7693,(R u68 Z174 68)⟩,⟨(R u88 Z1165 88),(R Z4920 u126 126),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1968,Z5696,Z1968,Z1968⟩,⟨(R u106 Z3001 106),Z6942,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4284 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1387,(R Z5078 u86 86),Z1387,Z1387⟩,⟨Z2198,Z5855,Z2198,Z2198⟩,⟨(R u63 Z3240 63),(R Z7101 u74 74),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4534 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1508,(R Z5328 u86 86),Z1508,Z1508⟩,⟨(R u106 Z2392 106),Z6270,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3467,(R Z7340 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4789 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1797,Z5467,Z1797,Z1797⟩,⟨(R u49 Z2719 49),Z6580,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3733,Z7577,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4064,(R (R Z7715 u104 104) u116 116),(R u1 Z213 1)⟩,⟨Z1262,Z4966,Z1262,Z1262⟩,⟨(R Z2027 u104 104),(R Z5729 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3057 127),Z6981,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R Z4366 u126 126),Z406,Z406⟩,⟨(R u20 Z1405 20),(R Z5116 u96 96),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u48 Z2249 48),Z6052,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3261 127),(R Z7120 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,Z4582,Z689,Z689⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),(R Z5350 u86 86),(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨(R u49 Z2510 49),(R Z6332 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3572,(R Z7379 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u20 Z922 20),Z4824,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1826,Z5543,Z1826,Z1826⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),(R Z6640 u104 104),(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩,⟨Z3774,(R Z7620 u116 116),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,Z7629,(R u1 Z8 1)⟩,⟨Z961,Z4829,Z961,Z961⟩,⟨(R Z1843 u4 4),Z5551,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u63 Z2826 63),(R Z6656 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4084,(R Z7723 u108 108),(R u65 Z232 65)⟩,⟨Z1273,(R Z4980 u96 96),Z1273,Z1273⟩,⟨Z2033,(R Z5745 u96 96),Z2033,Z2033⟩,⟨Z3071,(R Z6987 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),(R Z4380 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z5129,Z1410,Z1410⟩,⟨(R u48 Z2260 48),Z6068,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3268 63),(R (R Z7125 u74 74) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z705,Z4592,Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5355 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6412,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3591,(R (R Z7389 u108 108) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R Z7649 u116 116),(R u65 Z32 65)⟩,⟨(R Z1044 u17 17),Z4865,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1912,(R Z5586 u126 126),Z1912,Z1912⟩,⟨(R Z2884 u24 24),(R Z6888 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z272,(R Z4146 u96 96),(R Z7754 u108 108),Z272⟩,⟨(R u18 Z1303 18),(R (R Z5011 u96 96) u126 126),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2053,Z5774,Z2053,Z2053⟩,⟨(R Z3119 u116 116),(R Z7013 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4438,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1455,Z5155,Z1455,Z1455⟩,⟨Z2327,(R Z6132 u74 74),Z2327,Z2327⟩,⟨Z3335,(R (R Z7166 u74 74) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z731 15),Z4688,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5380 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6466 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3641,(R Z7437 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R Z7678 u108 108),(R u1 Z104 1)⟩,⟨Z1129,(R Z4893 u126 126),Z1129,Z1129⟩,⟨Z1937,Z5629,Z1937,Z1937⟩,⟨(R u113 Z2953 113),(R Z6925 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4254 u86 86),(R (R Z7818 u104 104) u108 108),(R u15 Z315 15)⟩,⟨Z1364,Z5042,Z1364,Z1364⟩,⟨(R (R u106 Z2183 106) u108 108),Z5805,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3175 u126 126),(R (R Z7065 u74 74) u116 116),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z578,Z4506,Z578,Z578⟩,⟨Z1496,(R Z5186 u126 126),Z1496,Z1496⟩,⟨(R u48 Z2351 48),Z6242,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3420,Z7323,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z753 79),Z4745,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z1756 106),(R Z5410 u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2636 113),Z6536,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3686,(R Z7476 u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4030,(R Z7700 u108 108),(R u68 Z185 68)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4941 u86 86) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1978,(R Z5711 u96 96),Z1978,Z1978⟩,⟨(R Z3013 u126 126),(R Z6964 u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R Z4308 u86 86),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1393,(R Z5085 u86 86),Z1393,Z1393⟩,⟨Z2229,(R Z5868 u126 126),Z2229,Z2229⟩,⟨(R u127 Z3250 127),(R Z7108 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4548 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,(R Z5334 u86 86),Z1513,Z1513⟩,⟨(R u48 Z2465 48),Z6280,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3496,(R Z7348 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z786 79),(R Z4797 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1812,Z5522,Z1812,Z1812⟩,⟨(R u113 Z2738 113),Z6600,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3756,(R Z7585 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7635,(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R Z4848 u126 126),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z5558 u126 126),Z1871,Z1871⟩,⟨(R u127 Z2841 127),Z6672,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4098,Z7729,(R u65 Z239 65)⟩,⟨Z1285,Z4988,Z1285,Z1285⟩,⟨Z2037,(R (R Z5752 u96 96) u126 126),Z2037,Z2037⟩,⟨Z3086,Z6992,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),Z4390,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1414 20),(R Z5138 u96 96),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2295,(R Z6082 u108 108),Z2295,Z2295⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7132 u74 74) u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z712,(R Z4620 u126 126),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5363 u86 86) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),Z6428,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3613,Z7411,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3868,(R Z7660 u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1063,Z4870,Z1063,Z1063⟩,⟨Z1919,(R Z5605 u96 96),Z1919,Z1919⟩,⟨Z2912,(R Z6892 u74 74),Z2912,Z2912⟩⟩,⟨⟨Z284,Z4154,(R Z7767 u116 116),Z284⟩,⟨(R u18 Z1308 18),Z5016,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2107 u42 42),Z5780,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7019 u104 104) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z539 79),Z4462,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1478,Z5160,Z1478,Z1478⟩,⟨Z2331,(R (R Z6142 u74 74) u104 104),Z2331,Z2331⟩,⟨Z3376,Z7294,Z3376,Z3376⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4704,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1712,(R Z5385 u86 86),Z1712,Z1712⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6482 u116 116),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3647,Z7443,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3992,Z7684,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1153 u24 24),(R Z4903 u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1955,(R Z5655 u96 96),Z1955,Z1955⟩,⟨Z2965,Z6931,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R Z4266 u86 86),(R (R Z7827 u104 104) u116 116),(R u79 Z328 79)⟩,⟨Z1371,(R Z5050 u126 126),Z1371,Z1371⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z5810 u126 126),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R Z3199 u54 54),(R Z7071 u74 74),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4514 u96 96),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1501,(R Z5315 u86 86),Z1501,Z1501⟩,⟨(R u48 Z2362 48),Z6250,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3437,Z7333,Z3437,Z3437⟩⟩,⟨⟨Z758,(R Z4757 u96 96),Z758,Z758⟩,⟨Z1773,(R (R Z5417 u86 86) u126 126),Z1773,Z1773⟩,⟨Z2664,(R Z6552 u108 108),Z2664,Z2664⟩,⟨Z3703,Z7567,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z4044,Z7706,(R (R u68 Z191 68) u84 84)⟩,⟨Z1236,(R Z4946 u86 86),Z1236,Z1236⟩,⟨Z1989,(R Z5717 u96 96),Z1989,Z1989⟩,⟨(R u63 Z3025 63),Z6971,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4328 u96 96),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1398,(R Z5104 u96 96),Z1398,Z1398⟩,⟨(R Z2236 u108 108),Z5914,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7112 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4556,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1517,(R (R Z5339 u86 86) u126 126),Z1517,Z1517⟩,⟨(R u48 Z2472 48),Z6292,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3524,(R Z7355 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4815 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R Z5534 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z6612 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3761,(R Z7592 u108 108),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R Z7640 u116 116),(R u65 Z24 65)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z4853 u96 96),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1893,Z5564,Z1893,Z1893⟩,⟨(R u127 Z2850 127),(R (R Z6680 u108 108) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z261,Z4114,(R Z7738 u116 116),Z261⟩,⟨(R u18 Z1290 18),Z5000,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u48 Z2041 48),Z5758,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3092,(R Z6996 u108 108),Z3092,Z3092⟩⟩,⟨⟨Z480,Z4414,Z480,Z480⟩,⟨Z1436,(R Z5145 u96 96),Z1436,Z1436⟩,⟨Z2304,(R Z6092 u116 116),Z2304,Z2304⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z7144 u74 74),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R Z719 u74 74),Z4640,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1629,(R (R Z5368 u86 86) u96 96),Z1629,Z1629⟩,⟨(R u113 Z2534 113),(R Z6440 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3617,Z7423,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3878,Z7666,(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1071 u86 86),(R Z4875 u126 126),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1924,Z5609,Z1924,Z1924⟩,⟨(R u49 Z2926 49),(R Z6900 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z296 u86 86),Z4168,(R Z7790 u108 108),(R Z296 u86 86)⟩,⟨Z1327,Z5021,Z1327,Z1327⟩,⟨(R u106 Z2113 106),(R Z5787 u126 126),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3128 63),(R Z7031 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4470 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,Z5166,Z1482,Z1482⟩,⟨Z2341,(R (R Z6152 u74 74) u108 108),Z2341,Z2341⟩,⟨Z3393,Z7299,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z745 79),(R Z4728 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1736 u42 42),(R Z5391 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2594,Z6500,Z2594,Z2594⟩,⟨Z3661,(R Z7450 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4007 u96 96),(R Z7690 u104 104),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),Z4915,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1959,(R Z5671 u126 126),Z1959,Z1959⟩,⟨(R Z2991 u42 42),(R Z6939 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4276 u86 86),(R Z7836 u108 108),(R u79 Z340 79)⟩,⟨Z1381,(R Z5074 u86 86),Z1381,Z1381⟩,⟨Z2192,Z5826,Z2192,Z2192⟩,⟨(R u63 Z3233 63),(R Z7096 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4522 u96 96),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1505,(R Z5325 u86 86),Z1505,Z1505⟩,⟨(R u106 Z2379 106),Z6264,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3460,Z7337,Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4767 u126 126),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1788,(R Z5462 u96 96),Z1788,Z1788⟩,⟨Z2668,Z6568,Z2668,Z2668⟩,⟨Z3722,Z7572,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4058 u86 86),(R Z7712 u104 104),(R u1 Z200 1)⟩,⟨(R Z1259 u17 17),(R (R Z4951 u86 86) u126 126),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2016,(R (R Z5724 u96 96) u126 126),Z2016,Z2016⟩,⟨(R u127 Z3050 127),(R Z6977 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z4350,(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨(R u20 Z1402 20),Z5110,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨(R u127 Z3258 127),(R Z7117 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z677,Z4570,Z677,Z677⟩,⟨Z1532,(R Z5343 u86 86),Z1532,Z1532⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6320,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3542,Z7361,Z3542,Z3542⟩⟩,⟨⟨(R u20 (R u18 Z877 18) 20),Z4820,(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨Z1821,(R Z5540 u96 96),Z1821,Z1821⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),(R Z6632 u104 104),(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩,⟨Z3765,(R Z7602 u116 116),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R Z7645 u104 104),(R u65 Z28 65)⟩,⟨Z1026,Z4859,Z1026,Z1026⟩,⟨Z1900,Z5578,Z1900,Z1900⟩,⟨Z2876,(R Z6692 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z268,Z4130,(R Z7745 u116 116),Z268⟩,⟨(R u18 Z1297 18),(R Z5006 u96 96),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u48 Z2047 48),Z5763,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3097,(R Z7006 u116 116),Z3097,Z3097⟩⟩,⟨⟨(R Z484 u42 42),(R Z4426 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5149,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2318 u47 47),(R Z6112 u74 74),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3324,(R (R (R Z7155 u74 74) u104 104) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z723 u74 74),(R Z4648 u126 126),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5373 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),Z6456,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3632,(R Z7429 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R (R Z7670 u104 104) u116 116),Z88⟩,⟨(R u18 Z1081 18),Z4881,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1929,Z5615,Z1929,Z1929⟩,⟨(R u113 Z2943 113),Z6921,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,Z4180,(R Z7799 u104 104),Z300⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5028 u126 126),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R u106 Z2167 106),Z5793,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3163 127),(R Z7056 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4480,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,Z5178,Z1492,Z1492⟩,⟨Z2345,(R Z6166 u74 74),Z2345,Z2345⟩,⟨Z3412,(R Z7304 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z749 79),Z4738,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1751,(R Z5405 u86 86),Z1751,Z1751⟩,⟨(R u113 Z2632 113),Z6518,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3680,(R (R Z7469 u104 104) u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4014,(R Z7694 u116 116),(R u68 Z176 68)⟩,⟨Z1171,(R Z4937 u86 86),Z1171,Z1171⟩,⟨(R u118 Z1969 118),Z5700,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u106 Z3005 106),(R Z6943 u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4290 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R Z5079 u86 86),Z1388,Z1388⟩,⟨(R Z2210 u47 47),(R Z5856 u126 126),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3241 63),(R (R Z7102 u74 74) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4536 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,(R (R Z5329 u86 86) u96 96),Z1509,Z1509⟩,⟨(R (R Z2398 u112 112) u126 126),Z6272,(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,⟨Z3488,Z7342,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z766 15),(R Z4790 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1798,(R Z5472 u126 126),Z1798,Z1798⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6582 u108 108),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3735,(R Z7581 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4068,(R Z7717 u104 104),(R u65 Z221 65)⟩,⟨Z1264,(R Z4968 u96 96),Z1264,Z1264⟩,⟨(R Z2028 u104 104),(R Z5730 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3061 127),Z6982,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4368 u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1406,Z5118,Z1406,Z1406⟩,⟨Z2250,Z6056,Z2250,Z2250⟩,⟨(R u127 Z3263 127),(R (R Z7121 u74 74) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z690,Z4584,Z690,Z690⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5351 u86 86) u126 126),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u49 Z2515 49),Z6336,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3575,(R (R Z7380 u104 104) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u20 Z925 20),(R Z4825 u126 126),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1829,Z5545,Z1829,Z1829⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R Z6642 u104 104) u116 116),(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩,⟨Z3793,(R Z7623 u108 108),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35150 ok35150)
