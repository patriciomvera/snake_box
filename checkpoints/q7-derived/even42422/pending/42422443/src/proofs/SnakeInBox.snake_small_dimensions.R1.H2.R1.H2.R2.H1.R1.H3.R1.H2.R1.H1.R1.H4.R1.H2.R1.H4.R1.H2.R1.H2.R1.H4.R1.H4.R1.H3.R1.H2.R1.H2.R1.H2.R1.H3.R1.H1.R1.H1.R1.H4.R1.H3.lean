import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s21512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8265069165716397735952) (lf 90117) (lf 90117)) (node (lf 6715398561535624495238) (lf 882795693293994020) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9076798002144061571270) (lf 7748371182666264117268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105585)) (node (node (lf 756683911430455428) (lf 8855446047466539712540) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133603213598867) (lf 122609640030256) (lf 133603213598867) (lf 133603213598867)) (node (lf 843877) (lf 801730897383931940) (lf 843877) (lf 843877)) (lf 3178821)) (node (node (lf 10403094675) (lf 8265105211006091182126) (lf 10403094675) (lf 10403094675)) (node (lf 96718788228421268288241696) (lf 1004423676739420234) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 891820483057057840) (lf 15906726059) (lf 15906726059)) (lf 3449251)) (node (node (lf 8117288054694580748428) (lf 990866691188293640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129757137682572) (lf 990866690986672136) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577781975) (lf 8117513257211776352326) (lf 16577781975) (lf 16577781975)) (lf 16107462768))) (node (node (node (lf 1335435) (lf 1008898681950502936) (lf 1335435) (lf 1335435)) (node (lf 92919941079177) (lf 1062954526426628132) (lf 92919941079177) (lf 92919941079177)) (node (lf 104575551798932480008470554) (lf 882786895388868628) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3260685)) (node (node (lf 13624500363) (lf 7084387486198430908456) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220161190) (lf 105015977410616) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892515) (lf 7969903257133114802212) (lf 1892515) (lf 1892515)) (lf 3342667)) (node (node (lf 1220755) (lf 8855446067257749012544) (lf 1220755) (lf 1220755)) (node (lf 1613893) (lf 120954064461916) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 1062970465587003440) (lf 16175177957) (lf 16175177957)) (lf 878301992559493136)) (node (node (lf 1826971) (lf 860285394758287372) (lf 1826971) (lf 1826971)) (node (lf 925775) (lf 8707836055084459556872) (lf 925775) (lf 925775)) (lf 16846119099) (lf 1080971125838446656))) (node (node (node (lf 9463472261) (lf 1008919572671741976) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 909832139229970470) (lf 1433647) (lf 1433647)) (node (lf 1567305453124927516) (lf 846758101591228436) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3473695)) (node (node (lf 3154255887) (lf 117659421818926) (lf 3154255887) (lf 3154255887)) (node (lf 138001394393243) (lf 990896933999181884) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876133) (lf 972868784883171366) (lf 1876133) (lf 1876133)) (lf 3490139)) (node (node (lf 48932092846089) (lf 9298167939321234718810) (lf 48932092846089) (lf 48932092846089)) (node (lf 5973270537) (lf 738665108900970504) (lf 5973270537) (lf 5973270537)) (node (lf 16040714415) (lf 945863679390810168) (lf 16040714415) (lf 16040714415)) (lf 123158389325848)) (node (node (lf 12953329809) (lf 122604942688268) (lf 12953329809) (lf 12953329809)) (node (lf 14698602707) (lf 666609718449569804) (lf 14698602707) (lf 14698602707)) (lf 141304224522429) (lf 1135026965952036954))) (node (node (node (lf 11208302727) (lf 95667980976156) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688721) (lf 1004421475568648234) (lf 62125695688721) (lf 62125695688721)) (node (lf 778331) (lf 747687701318516772) (lf 778331) (lf 778331)) (lf 3211569)) (node (node (lf 3288473613) (lf 131955220676686) (lf 3288473613) (lf 3288473613)) (node (lf 139100906021021) (lf 1062957271447494724) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175128745) (lf 891810587452260400) (lf 16175128745) (lf 16175128745)) (lf 3309923)) (node (node (lf 1286173) (lf 105012487716872) (lf 1286173) (lf 1286173)) (node (lf 15772246155) (lf 882780298319101960) (lf 15772246155) (lf 15772246155)) (node (lf 16309182643) (lf 1062964968028782648) (lf 16309182643) (lf 16309182643)) (lf 13087604776)) (node (node (lf 1315106069256880132) (lf 1004413777510744084) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14832836757) (lf 76973599031308) (lf 14832836757) (lf 14832836757)) (lf 2056383) (lf 9297915697060171284496)))) (node (node (node (node (lf 155659) (lf 8265123208911926280208) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 891802892548751396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798001593970114710) (lf 738671710534139924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248952513)) (node (node (lf 1138699) (lf 100066832859176) (lf 1138699) (lf 1138699)) (node (lf 12013838485) (lf 12818743344) (lf 12013838485) (lf 12013838485)) (node (lf 876647) (lf 945846087204667428) (lf 876647) (lf 876647)) (lf 3293509)) (node (node (lf 14161207443) (lf 9298023804341949300790) (lf 14161207443) (lf 14161207443)) (node (lf 140750441922748) (lf 972892974609006674) (lf 140750441922748) (lf 140750441922748)) (node (lf 15772246187) (lf 1062957271447273520) (lf 15772246187) (lf 15772246187)) (lf 3391869)) (node (node (lf 8117414157133615890572) (lf 1062972116733624328) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5302214727) (lf 7305757404690416893960) (lf 5302214727) (lf 5302214727)) (node (lf 2105561) (lf 990900777458040902) (lf 2105561) (lf 2105561)) (lf 927848737299611694))) (node (node (node (lf 7158066364012550996100) (lf 12885426200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919873962120) (lf 90167738884132) (lf 92919873962120) (lf 92919873962120)) (node (lf 120410684874907) (lf 972858889278455828) (lf 120410684874907) (lf 120410684874907)) (lf 3195157)) (node (node (lf 1206973497100812292) (lf 9298023796645367906344) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 35737953558569) (lf 122609103093816) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990851) (lf 972867687250853924) (lf 1990851) (lf 1990851)) (lf 3260753)) (node (node (lf 1237015) (lf 9298122896727891165262) (lf 1237015) (lf 1237015)) (node (lf 5839118407) (lf 129757338304620) (lf 5839118407) (lf 5839118407)) (node (lf 1957999) (lf 97864319959090) (lf 1957999) (lf 1957999)) (lf 981891930814890000)) (node (node (lf 1826959) (lf 882810539720867852) (lf 1826959) (lf 1826959)) (node (lf 7583948817) (lf 6051198665889813790732) (lf 7583948817) (lf 7583948817)) (lf 70926889558109) (lf 1008919579315667022))) (node (node (node (lf 10000375941) (lf 1135024762163740696) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 990896932522786854) (lf 131403384971431) (lf 131403384971431)) (node (lf 16980353243) (lf 891794097865015316) (lf 16980353243) (lf 16980353243)) (lf 3260709)) (node (node (lf 9731956871) (lf 102266795671606) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150620029082) (lf 891820491177246788) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 8707836071577133973542) (lf 1892455) (lf 1892455)) (lf 3293533)) (node (node (lf 1269787) (lf 860264503768612872) (lf 1269787) (lf 1269787)) (node (lf 729097) (lf 8707601867903835865096) (lf 729097) (lf 729097)) (node (lf 13577380161132323242032) (lf 909835981346619448) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 927848736091652124)) (node (node (lf 303139) (lf 860278798225293332) (lf 303139) (lf 303139)) (node (lf 14698569875) (lf 7969732107153134878732) (lf 14698569875) (lf 14698569875)) (lf 1153060609606779068) (lf 1135030264486920288))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446929) (lf 105014769909802) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827035) (lf 8707610890496253411364) (lf 1827035) (lf 1827035)) (lf 3359031)) (node (node (lf 720655664502898824) (lf 123159932829786) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1135012671898730652) (lf 122608700784708) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876137) (lf 108856349229104) (lf 1876137) (lf 1876137)) (lf 3260781)) (node (node (lf 51131384569877) (lf 882780300131205128) (lf 51131384569877) (lf 51131384569877)) (node (lf 15906463941) (lf 972852292208689160) (lf 15906463941) (lf 15906463941)) (node (lf 1675407238955417700) (lf 118755041148984) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 1008913530189774888)) (node (node (lf 1368103) (lf 1004421474092253204) (lf 1368103) (lf 1368103)) (node (lf 120960776290452) (lf 7969903243938975268876) (lf 120960776290452) (lf 120960776290452)) (lf 1958111) (lf 105562780467216)))) (node (node (node (node (lf 1204357) (lf 837755296490422296) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 1004413778584485924) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973401625) (lf 7969741118750436147220) (lf 5973401625) (lf 5973401625)) (lf 3285391)) (node (node (lf 5033271307) (lf 117659019165736) (lf 5033271307) (lf 5033271307)) (node (lf 11946721428) (lf 860290894866645042) (lf 11946721428) (lf 11946721428)) (node (lf 1892581) (lf 90167738564644) (lf 1892581) (lf 1892581)) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 8855419040162426601526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 115461539659858) (lf 565315) (lf 565315)) (node (lf 1639371844329750628) (lf 990900775847247920) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3441023)) (node (node (lf 1319067) (lf 860268902083624972) (lf 1319067) (lf 1319067)) (node (lf 131405532717255) (lf 7969876220142187741192) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980599027) (lf 972888577971781706) (lf 16980599027) (lf 16980599027)) (lf 927848737836482614))) (node (node (node (lf 2483101701) (lf 16912449560) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649227) (lf 860285396503117862) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956933029609626) (lf 882786895388934164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375385)) (node (node (lf 86321394720907) (lf 9298086847040151207976) (lf 86321394720907) (lf 86321394720907)) (node (lf 1531963) (lf 129755190755384) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 891803990382477350) (lf 7852630117) (lf 7852630117)) (lf 3227987)) (node (node (lf 12282159251) (lf 9298167932724164952142) (lf 12282159251) (lf 12282159251)) (node (lf 963883583311200390) (lf 6124985639985762959368) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194347) (lf 909824989048946738) (lf 16175194347) (lf 16175194347)) (lf 1135014318145765392)) (node (node (lf 4362346525) (lf 945860934504169484) (lf 4362346525) (lf 4362346525)) (node (lf 7584096273) (lf 6567707499954620760076) (lf 7584096273) (lf 7584096273)) (lf 68726792364093) (lf 981902379597906006))) (node (node (node (lf 13221666949) (lf 1080987063388209176) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260750) (lf 860285396771553322) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16980386013) (lf 7969939277134040809492) (lf 16980386013) (lf 16980386013)) (lf 3211559)) (node (node (lf 13892706443) (lf 105565599039546) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026781) (lf 1004413780731969604) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892551) (lf 846770192460939306) (lf 1892551) (lf 1892551)) (lf 3408225)) (node (node (lf 10537361547) (lf 1004384089891045384) (lf 10537361547) (lf 10537361547)) (node (lf 12175256455500754599946) (lf 7231871349203642138632) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 1062958370958917688) (lf 1990771) (lf 1990771)) (lf 1008913529384468508)) (node (node (lf 1351843) (lf 105013292957716) (lf 1351843) (lf 1351843)) (node (lf 8929206034056095482002) (lf 801717707270930444) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105595) (lf 9663873040))) (node (node (node (lf 1677860873) (lf 8264979100320919928860) (lf 1677860873) (lf 1677860873)) (node (lf 11289920813158002606098) (lf 105015977410608) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510321753) (lf 882795691481890852) (lf 6510321753) (lf 6510321753)) (lf 3309885)) (node (node (lf 87970662170760) (lf 138553498501216) (lf 87970662170760) (lf 87970662170760)) (node (lf 516143) (lf 1004421477447696454) (lf 516143) (lf 516143)) (node (lf 7449976939) (lf 120952453529648) (lf 7449976939) (lf 7449976939)) (lf 3482023)) (node (node (lf 85837127663780156267462668) (lf 909832137216704520) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15906463885) (lf 7231925392399170682888) (lf 15906463885) (lf 15906463885)) (node (lf 7986798647) (lf 7305793462074738245692) (lf 7986798647) (lf 7986798647)) (lf 13087719478)) (node (node (lf 88859811084653856798556166) (lf 122605479559188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48934106587207) (lf 6125057704176870785044) (lf 48934106587207) (lf 48934106587207)) (lf 8658067553) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 1134992876326060056) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 972882533879054372) (lf 31339370061861) (lf 31339370061861)) (node (lf 15101272279) (lf 8117333085738890510356) (lf 15101272279) (lf 15101272279)) (lf 3211529)) (node (node (lf 11476770955) (lf 138549740404776) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407757334) (lf 945860937054306354) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876131) (lf 7969885242734605287460) (lf 1876131) (lf 1876131)) (lf 3195211)) (node (node (lf 1243008891726479364) (lf 9298167921729048674362) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1614019) (lf 1062972122102333528) (lf 1614019) (lf 1614019)) (node (lf 139104396091627) (lf 972892974139195440) (lf 139104396091627) (lf 139104396091627)) (lf 878294295977984016)) (node (node (lf 1826977) (lf 1004392886252634124) (lf 1826977) (lf 1826977)) (node (lf 1071978770998050958) (lf 909801899304763400) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315739) (lf 8707854113463434182744) (lf 16846315739) (lf 16846315739)) (lf 927848738507571264))) (node (node (node (lf 4630618117) (lf 864793387331960856) (lf 4630618117) (lf 4630618117)) (node (lf 1053944579064422562) (lf 882796792805621798) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53332555816989) (lf 972858889278521364) (lf 53332555816989) (lf 53332555816989)) (lf 3490077)) (node (node (lf 9731940485) (lf 100067235512366) (lf 9731940485) (lf 9731940485)) (node (lf 103916399648939) (lf 882810542942093372) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564517) (lf 801732000922091558) (lf 7852564517) (lf 7852564517)) (lf 3359063)) (node (node (lf 14429905047) (lf 9298140915524447191126) (lf 14429905047) (lf 14429905047)) (node (lf 5973270597) (lf 8117233999950018412552) (lf 5973270597) (lf 5973270597)) (node (lf 16040943823) (lf 990895278289027128) (lf 16040943823) (lf 16040943823)) (lf 113262784528408)) (node (node (lf 6510092321) (lf 1062954524816015372) (lf 6510092321) (lf 6510092321)) (node (lf 12470404365078690807826) (lf 7453151215494289850380) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 139105067180221) (lf 1008926176385433690))) (node (node (node (lf 4764803079) (lf 7084306414808068325404) (lf 4764803079) (lf 4764803079)) (node (lf 26941189333009) (lf 882810541734133802) (lf 26941189333009) (lf 26941189333009)) (node (lf 16980353181) (lf 8707836061681529323540) (lf 16980353181) (lf 16980353181)) (lf 3195179)) (node (node (lf 7600842263877932630150) (lf 123158187999296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1423205656265465884) (lf 972885278027612228) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16577781959) (lf 891806192492920874) (lf 16577781959) (lf 16577781959)) (lf 3539297)) (node (node (lf 12550627467) (lf 860280996443275272) (lf 12550627467) (lf 12550627467)) (node (lf 15772278987) (lf 765686706665242632) (lf 15772278987) (lf 15772278987)) (node (lf 16577880275) (lf 1062960569982206008) (lf 16577880275) (lf 16577880275)) (lf 1135014318951071772)) (node (node (lf 1315073083908046852) (lf 882786897200971796) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14832787653) (lf 945832893065134092) (lf 14832787653) (lf 14832787653)) (lf 2105535) (lf 7084306408210998558736))) (node (node (node (lf 92918464454791) (lf 8855364982673246896156) (lf 92918464454791) (lf 92918464454791)) (node (lf 16308953267) (lf 108864469516336) (lf 16308953267) (lf 16308953267)) (node (lf 1013431976714764448) (lf 972867685371478052) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440961)) (node (node (lf 5570207763) (lf 8855256906177794457646) (lf 5570207763) (lf 5570207763)) (node (lf 1564847) (lf 122608835002438) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 909830483788398640) (lf 7181262891) (lf 7181262891)) (lf 3277173)) (node (node (lf 103914654638221) (lf 1004418174752014344) (lf 103914654638221) (lf 103914654638221)) (node (lf 15906611341) (lf 891787497708126216) (lf 15906611341) (lf 15906611341)) (node (lf 2023639) (lf 7969939303522319876164) (lf 2023639) (lf 2023639)) (lf 13826023502)) (node (node (lf 127005338443943) (lf 860285396368900132) (lf 127005338443943) (lf 127005338443943)) (node (lf 103367511432038939215052822) (lf 738671706507608084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105597) (lf 7084369458605781860368))))) (node (node (node (node (node (lf 155653) (lf 8855364976076177129488) (lf 155653) (lf 155653)) (node (lf 8486322024707362447522) (lf 1004410480049553444) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8191327264458147414166) (lf 7969732111551181389844) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105569)) (node (node (lf 92368171745412) (lf 9298167905236374257692) (lf 92368171745412) (lf 92368171745412)) (node (lf 8929061901273685835922) (lf 120959097602096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876645) (lf 882795691481956388) (lf 876645) (lf 876645)) (lf 3195205)) (node (node (lf 12013707411) (lf 8855446057362144362542) (lf 12013707411) (lf 12013707411)) (node (lf 96718788228421268288176160) (lf 1062972121162809418) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943819) (lf 945863679390810160) (lf 16040943819) (lf 16040943819)) (lf 3187075)) (node (node (lf 8117414157133615939732) (lf 1004423672310235144) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1062970471896088716) (lf 1062924286098341896) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577781943) (lf 8707809067571555745862) (lf 16577781943) (lf 16577781943)) (lf 16107724912))) (node (node (node (lf 1597579) (lf 11677319192) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 1062939679261450276) (lf 11342766245) (lf 11342766245)) (node (lf 104576584825608357357961242) (lf 891794094777827348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293453)) (node (node (lf 7453250302387237781643) (lf 9297996775047603634216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220161174) (lf 107764957872184) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990891) (lf 7969939285930133831716) (lf 1990891) (lf 1990891)) (lf 3490127)) (node (node (lf 10537312389) (lf 9298167925027583557696) (lf 10537312389) (lf 10537312389)) (node (lf 1459221259480481796) (lf 122610311397468) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980517101) (lf 120954064437296) (lf 16980517101) (lf 16980517101)) (lf 878307490117713936)) (node (node (lf 1237135) (lf 105012756152332) (lf 1237135) (lf 1237135)) (node (lf 647185) (lf 972852294088065032) (lf 647185) (lf 647185)) (lf 9298289549712696230074) (lf 981897979403911246))) (node (node (node (lf 10000343173) (lf 1080977167783411736) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349415) (lf 945860936248999974) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101305051) (lf 882786898610257940) (lf 15101305051) (lf 15101305051)) (lf 3490079)) (node (node (lf 5301739535) (lf 123156980039726) (lf 5301739535) (lf 5301739535)) (node (lf 138001260109995) (lf 1062954528037240892) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 1062940778772758566) (lf 15906676933) (lf 15906676933)) (lf 3178845)) (node (node (lf 84628054252196339615170568) (lf 9298239996915272777818) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 729157) (lf 738665109437841416) (lf 729157) (lf 729157)) (node (lf 8855513644349823500462) (lf 972885277557686328) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 131952334995480)) (node (node (lf 15100813457) (lf 860277698713649172) (lf 15100813457) (lf 15100813457)) (node (lf 16309215443) (lf 738667307924226060) (lf 16309215443) (lf 16309215443)) (lf 139104127525053) (lf 1080987066810892384))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (node (lf 35737416572945) (lf 990896932791222314) (lf 35737416572945) (lf 35737416572945)) (node (lf 778327) (lf 747687701855387684) (lf 778327) (lf 778327)) (lf 3244337)) (node (node (lf 3288473609) (lf 123159664394326) (lf 3288473609) (lf 3288473609)) (node (lf 12953559197) (lf 1062972120760156228) (lf 12953559197) (lf 12953559197)) (node (lf 1892521) (lf 97864319909936) (lf 1892521) (lf 1892521)) (lf 3342691)) (node (node (lf 51129505521677) (lf 122604673761288) (lf 51129505521677) (lf 51129505521677)) (node (lf 120410416439435) (lf 891787497708060680) (lf 120410416439435) (lf 120410416439435)) (node (lf 1126035163082014898) (lf 115456506216504) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 878297596123529256)) (node (node (lf 11342749829) (lf 945837291984273428) (lf 11342749829) (lf 11342749829)) (node (lf 14564237461) (lf 7748524300655548481548) (lf 14564237461) (lf 14564237461)) (lf 2023663) (lf 95667175669776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855446040869469945872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1004411579561197604) (lf 1384489) (lf 1384489)) (node (lf 1777753) (lf 747678905225494548) (lf 1777753) (lf 1777753)) (lf 17248821441)) (node (node (lf 1006739467) (lf 102265856147496) (lf 1006739467) (lf 1006739467)) (node (lf 12684927125) (lf 7785406512) (lf 12684927125) (lf 12684927125)) (node (lf 942183) (lf 972867685371543588) (lf 942183) (lf 942183)) (lf 3342661)) (node (node (lf 12013756563) (lf 8265069186607118663734) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620231151776) (lf 1004421478253002834) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9224444023324234301610) (lf 107759924707376) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3416479)) (node (node (lf 270363) (lf 105012488208392) (lf 270363) (lf 270363)) (node (lf 7449731147) (lf 8707709954294892953608) (lf 7449731147) (lf 7449731147)) (node (lf 17181884632) (lf 1062958371496099910) (lf 17181884632) (lf 17181884632)) (lf 1008913530592428078))) (node (node (node (lf 1089541) (lf 14362001432) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 122606553301028) (lf 1400875) (lf 1400875)) (node (lf 9224371956933029675210) (lf 1062930883168043028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277077)) (node (node (lf 1206980094371930122) (lf 7896134297435675148328) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35737953558553) (lf 115461539381304) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990819) (lf 765703199876530214) (lf 1990819) (lf 1990819)) (lf 3293521)) (node (node (lf 3691192343) (lf 8265123242996786741326) (lf 3691192343) (lf 3691192343)) (node (lf 98531217821735768159698950) (lf 630578718380752904) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210991) (lf 846774594265645106) (lf 7584210991) (lf 7584210991)) (lf 1008895936393117712)) (node (node (lf 8191210140627507527822) (lf 882782499154460684) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 925793) (lf 6124985642184786214924) (lf 925793) (lf 925793)) (lf 68727329366109) (lf 1080977171206242382))) (node (node (node (lf 11074117765) (lf 1008926169741606936) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 1062954526560845862) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843421) (lf 7748542319452104507412) (lf 1843421) (lf 1843421)) (lf 3309861)) (node (node (lf 11745239183) (lf 105565330604086) (lf 11745239183) (lf 11745239183)) (node (lf 9224227824150619963546) (lf 891820484734795844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6912794663) (lf 972868786762481702) (lf 6912794663) (lf 6912794663)) (lf 3342685)) (node (node (lf 3959660571) (lf 1004379691844468744) (lf 3959660571) (lf 3959660571)) (node (lf 1477229060987322376) (lf 738665113464373256) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16175194349) (lf 945864778902454328) (lf 16175194349) (lf 16175194349)) (lf 981874339434151964)) (node (node (lf 319523) (lf 1004393986301149204) (lf 319523) (lf 319523)) (node (lf 16309182611) (lf 747674507715854348) (lf 16309182611) (lf 16309182611)) (lf 1139548160517701820) (lf 1135039058432458864))) (node (node (node (lf 13355901063) (lf 131951865233436) (lf 13355901063) (lf 13355901063)) (node (lf 11216124826914795094032) (lf 122606955954218) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1827031) (lf 765702099828031524) (lf 1827031) (lf 1827031)) (lf 3424567)) (node (node (lf 720655664502898824) (lf 131956025983066) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 532543) (lf 1004418178912763974) (lf 532543) (lf 532543)) (node (lf 1974441) (lf 111055640920112) (lf 1974441) (lf 1974441)) (lf 3309933)) (node (node (lf 51131384569869) (lf 1004410478170505224) (lf 51131384569869) (lf 51131384569869)) (node (lf 13624713357) (lf 990866690986606600) (lf 13624713357) (lf 13624713357)) (node (lf 204517485224036) (lf 1062970465587003448) (lf 204517485224036) (lf 204517485224036)) (lf 1080971124227833896)) (node (node (lf 30239724216359) (lf 1062972117538930708) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960373522580) (lf 7969939272735994298380) (lf 120960373522580) (lf 120960373522580)) (lf 1958079) (lf 113259361976336)))) (node (node (node (node (lf 1335429) (lf 864776894657298456) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 945860936114782244) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510288921) (lf 747678909788897300) (lf 6510288921) (lf 6510288921)) (lf 3293443)) (node (node (lf 5033517067) (lf 119858042454056) (lf 5033517067) (lf 5033517067)) (node (lf 12617810068) (lf 882810542271004722) (lf 12617810068) (lf 12617810068)) (node (lf 1925349) (lf 7969876235535350530084) (lf 1925349) (lf 1925349)) (lf 3375433)) (node (node (lf 1220629) (lf 9298140897932261146678) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 115456506323026) (lf 581699) (lf 581699)) (node (lf 1639378441600868458) (lf 1062958370958917680) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3506559)) (node (node (lf 1319063) (lf 1004384090159480844) (lf 1319063) (lf 1319063)) (node (lf 113813078204559) (lf 7969885227341442498568) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980599019) (lf 990902976481296458) (lf 16980599019) (lf 16980599019)) (lf 1008906383028650038))) (node (node (node (lf 4630585349) (lf 819750793317302296) (lf 4630585349) (lf 4630585349)) (node (lf 129205167055019) (lf 105014500982822) (lf 129205167055019) (lf 129205167055019)) (node (lf 9224371956382669815962) (lf 891794094777892884) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424537)) (node (node (lf 9731940491) (lf 8265105207707556298792) (lf 9731940491) (lf 9731940491)) (node (lf 33539064487979) (lf 129757338239032) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 972868784883105830) (lf 7315693637) (lf 7315693637)) (lf 3277139)) (node (node (lf 14429642899) (lf 9298239990318203011150) (lf 14429642899) (lf 14429642899)) (node (lf 1035941177349128326) (lf 666607514862911496) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194343) (lf 972875383832248370) (lf 16175194343) (lf 16175194343)) (lf 1335320)) (node (node (lf 6509830173) (lf 945832893937762316) (lf 6509830173) (lf 6509830173)) (node (lf 1513271053890732048) (lf 666609714423037964) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 114852675792889672658288700) (lf 1008923975214694486))) (node (node (node (lf 13221798021) (lf 1135030259721961496) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664227982) (lf 105014769418282) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101304989) (lf 8117513229723985657876) (lf 15101304989) (lf 15101304989)) (lf 3227943)) (node (node (lf 11745222791) (lf 131953878499386) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311931) (lf 945863686705791044) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892519) (lf 801734199945347114) (lf 1892519) (lf 1892519)) (lf 3440993)) (node (node (lf 12550643867) (lf 860277697908342792) (lf 12550643867) (lf 12550643867)) (node (lf 12175328513094792527882) (lf 7305658325498614562824) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 108859436351544) (lf 7852679251) (lf 7852679251)) (lf 1080953531236483100)) (node (node (lf 1368227) (lf 105013293023252) (lf 1368227) (lf 1368227)) (node (lf 14832836819) (lf 882782497342423052) (lf 14832836819) (lf 14832836819)) (lf 2105591) (lf 85771570872336))) (node (node (node (lf 2751602697) (lf 8265006121918684200988) (lf 2751602697) (lf 2751602697)) (node (lf 11289920815357025861650) (lf 107764957872176) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 106390194929471084095537184) (lf 891802890870849572) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3350935)) (node (node (lf 87970662154376) (lf 138554572243056) (lf 87970662154376) (lf 87970662154376)) (node (lf 1581247) (lf 1004423676470984774) (lf 1581247) (lf 1581247)) (node (lf 7315742795) (lf 129749620293680) (lf 7315742795) (lf 7315742795)) (lf 3539313)) (node (node (lf 85837127663781805736230924) (lf 1004413776705437704) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15906611397) (lf 7305712368694143107080) (lf 15906611397) (lf 15906611397)) (node (lf 7986667575) (lf 972880881390387260) (lf 7986667575) (lf 7986667575)) (lf 12886237248)) (node (node (lf 88859811120682653817520134) (lf 860278799299035172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 65426915254355) (lf 6272631656766815633428) (lf 65426915254355) (lf 65426915254355)) (lf 8658067521) (lf 131951059927056)))) (node (node (node (node (lf 1335431) (lf 11274616856) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 972867685841567780) (lf 26940786647049) (lf 26940786647049)) (node (lf 1843417) (lf 8707628896098669903892) (lf 1843417) (lf 1843417)) (lf 3178765)) (node (node (lf 13624254603) (lf 8264925063722461151272) (lf 13624254603) (lf 13624254603)) (node (lf 100617327796375) (lf 972882534818578482) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 8117459195324550135844) (lf 1925351) (lf 1925351)) (lf 3244363)) (node (node (lf 1243008891927830532) (lf 8265069192104676802624) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1630403) (lf 118755041206360) (lf 1630403) (lf 1630403)) (node (lf 16175177963) (lf 990910671452045360) (lf 16175177963) (lf 16175177963)) (lf 10939924496)) (node (node (lf 1269911) (lf 860278797688422412) (lf 1269911) (lf 1269911)) (node (lf 1071978770998018190) (lf 8117513223126915891208) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315707) (lf 990910673062690904) (lf 16846315707) (lf 16846315707)) (lf 1008911880586788928))) (node (node (node (lf 2483200005) (lf 1135009369000722456) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981793255562) (lf 1004410480183771174) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 68725718605853) (lf 990873288056438804) (lf 68725718605853) (lf 68725718605853)) (lf 3359007)) (node (node (lf 10537279629) (lf 102266258800686) (lf 10537279629) (lf 10537279629)) (node (lf 138001394393267) (lf 1004410481660166204) (lf 138001394393267) (lf 138001394393267)) (node (lf 6778560549) (lf 882796790993584166) (lf 6778560549) (lf 6778560549)) (lf 3424599)) (node (node (lf 963870385950048390) (lf 8855446079352376918102) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4765294601) (lf 8707529810309797806088) (lf 4765294601) (lf 4765294601)) (node (lf 16040943791) (lf 1062952873400696888) (lf 16040943791) (lf 16040943791)) (lf 117658683621400)) (node (node (lf 10805813393) (lf 1062972117002059788) (lf 10805813393) (lf 10805813393)) (node (lf 12470512451469747699730) (lf 7748299120674179547148) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 139105067049149) (lf 1080983768276009050))) (node (node (node (lf 4765048839) (lf 7600815248872875294748) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688745) (lf 882798991828877354) (lf 62125695688745) (lf 62125695688745)) (node (lf 16980353181) (lf 972858891157831700) (lf 16980353181) (lf 16980353181)) (lf 3326251)) (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (node (lf 12953559227) (lf 990899676537126980) (lf 12953559227) (lf 12953559227)) (node (lf 16577781927) (lf 8707836073776157229098) (lf 16577781927) (lf 16577781927)) (lf 3162467)) (node (node (lf 14698111115) (lf 1004396184519131144) (lf 14698111115) (lf 14698111115)) (node (lf 13893197963) (lf 801715503818473480) (lf 13893197963) (lf 13893197963)) (node (lf 16577880243) (lf 111058459639864) (lf 16577880243) (lf 16577880243)) (lf 11274616867)) (node (node (lf 1315106069458231330) (lf 1004410478975811604) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 14832787605) (lf 972854491232010252) (lf 14832787605) (lf 14832787605)) (lf 2056439) (lf 7600815242275805528080))) (node (node (node (lf 92918464454789) (lf 9298086840443081441308) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550824083) (lf 111063492804656) (lf 12550824083) (lf 12550824083)) (node (lf 9445746397716005191840) (lf 990882084149395492) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3506497)) (node (node (lf 5570256915) (lf 9297996778346138517550) (lf 5570256915) (lf 5570256915)) (node (lf 1581121) (lf 1004418179181199434) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 990895278289027120) (lf 16040960235) (lf 16040960235)) (lf 3309941)) (node (node (lf 103914386137229) (lf 972882532000006152) (lf 103914386137229) (lf 103914386137229)) (node (lf 129757137682628) (lf 909801896486043656) (lf 129757137682628) (lf 129757137682628)) (node (lf 2023607) (lf 972885279436898372) (lf 2023607) (lf 2023607)) (lf 14631067738)) (node (node (lf 100616656707719) (lf 105014366765092) (lf 100616656707719) (lf 100616656707719)) (node (lf 119311441748167) (lf 6936714443421567451156) (lf 119311441748167) (lf 119311441748167)) (lf 17249050865) (lf 8855256889685120040976))))) (node (node (node (node (node (lf 286725) (lf 9298086833846011674640) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 891802890870972452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9076798002144061571222) (lf 8117306064141126238228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105537)) (node (node (lf 92368641532038) (lf 9298239962830412316700) (lf 92368641532038) (lf 92368641532038)) (node (lf 12685041829) (lf 122610311200816) (lf 12685041829) (lf 12685041829)) (node (lf 942181) (lf 891802890870915108) (lf 942181) (lf 942181)) (lf 3227973)) (node (node (lf 14161191059) (lf 9297996782744185028662) (lf 14161191059) (lf 14161191059)) (node (lf 96718788228421268019740704) (lf 111058459811914) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943787) (lf 972885277557686320) (lf 16040943787) (lf 16040943787)) (lf 3219847)) (node (node (lf 8117414157133615939724) (lf 1062954524547579912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129757137633420) (lf 74774575775752) (lf 129757137633420) (lf 129757137633420)) (node (lf 16577650871) (lf 945864781184254022) (lf 16577650871) (lf 16577650871)) (lf 878301994572759086))) (node (node (node (lf 1335443) (lf 12214255640) (lf 1335443) (lf 1335443)) (node (lf 11342766217) (lf 1062972118612672548) (lf 11342766217) (lf 11342766217)) (node (lf 104576584825608357357895706) (lf 909808493555744788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326221)) (node (node (lf 1155085) (lf 7600923341861002149928) (lf 1155085) (lf 1155085)) (node (lf 1107989974220062870) (lf 122608700391480) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925315) (lf 8117540260117842952228) (lf 1925315) (lf 1925315)) (lf 3178833)) (node (node (lf 1286293) (lf 8265105228598277226574) (lf 1286293) (lf 1286293)) (node (lf 1876165) (lf 129755190820972) (lf 1876165) (lf 1876165)) (node (lf 16980484325) (lf 129750157590576) (lf 16980484325) (lf 16980484325)) (lf 927831143100301328)) (node (node (lf 1826967) (lf 122604942196748) (lf 1826967) (lf 1826967)) (node (lf 7584096335) (lf 990866692597579784) (lf 7584096335) (lf 7584096335)) (lf 2072701) (lf 981897981551394894))) (node (node (node (lf 11074084997) (lf 1135020364117164056) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169894) (lf 1004418176765280294) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101305051) (lf 7453376399873705295892) (lf 15101305051) (lf 15101305051)) (lf 3178789)) (node (node (lf 5301985295) (lf 131953073193006) (lf 5301985295) (lf 5301985295)) (node (lf 7010609527555859234970) (lf 105015977869372) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676901) (lf 891803993469665318) (lf 15906676901) (lf 15906676901)) (lf 3244381)) (node (node (lf 84628054252200188107210760) (lf 9298240000213807661152) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 565257) (lf 7969732104954111623176) (lf 565257) (lf 565257)) (node (lf 1974385) (lf 1062957271447273528) (lf 1974385) (lf 1974385)) (lf 10940022812)) (node (node (lf 15101075617) (lf 738671709124853780) (lf 15101075617) (lf 15101075617)) (node (lf 14430134419) (lf 738667308461096972) (lf 14430134419) (lf 14430134419)) (lf 1153060609606910172) (lf 1080987068958376032))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446953) (lf 1004423674591936554) (lf 62126769446953) (lf 62126769446953)) (node (lf 778319) (lf 7969741127546529169444) (lf 778319) (lf 778319)) (lf 3162419)) (node (node (lf 79724190736521) (lf 131955757547606) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980123837) (lf 107764958265412) (lf 16980123837) (lf 16980123837)) (node (lf 1974501) (lf 103358120001584) (lf 1974501) (lf 1974501)) (lf 3178861)) (node (node (lf 33537050976269) (lf 860290892048072712) (lf 33537050976269) (lf 33537050976269)) (node (lf 8634058124478159274122) (lf 909801896485978120) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 204517485224050) (lf 990910671452045368) (lf 204517485224050) (lf 204517485224050)) (lf 878301994170105896)) (node (node (lf 15369314469) (lf 1004418175557320724) (lf 15369314469) (lf 15369314469)) (node (lf 14832672917) (lf 8117459182130410602508) (lf 14832672917) (lf 14832672917)) (lf 2023647) (lf 100065222246416)))) (node (node (node (node (lf 1106053) (lf 9298167898639304491024) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 909832139095752740) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510288983) (lf 747678905762365460) (lf 6510288983) (lf 6510288983)) (lf 3162371)) (node (node (lf 1812045835) (lf 105564391079976) (lf 1812045835) (lf 1812045835)) (node (lf 12617924772) (lf 14966226992) (lf 12617924772) (lf 12617924772)) (node (lf 942187) (lf 990882084149461028) (lf 942187) (lf 942187)) (lf 3162439)) (node (node (lf 14161240211) (lf 8855364996966898057270) (lf 14161240211) (lf 14161240211)) (node (lf 140750441922720) (lf 1062964968028889170) (lf 140750441922720) (lf 140750441922720)) (node (lf 1941613) (lf 945864778902454320) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 270359) (lf 74774576095240) (lf 270359) (lf 270359)) (node (lf 5302214671) (lf 846751504521461768) (lf 5302214671) (lf 5302214671)) (node (lf 8389615707) (lf 7969939306820854759498) (lf 8389615707) (lf 8389615707)) (lf 1080971124630487086))) (node (node (node (lf 872488965) (lf 15033171992) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 860280998456541222) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8191345281055680184474) (lf 81371645476884) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293461)) (node (node (lf 1206980094170578948) (lf 8265069178910537269288) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339772715033) (lf 122609640030264) (lf 31339772715033) (lf 31339772715033)) (node (lf 8929278100447367282850) (lf 91263223595046) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342673)) (node (node (lf 5838675991) (lf 9298140911126400680014) (lf 5838675991) (lf 5838675991)) (node (lf 118211393151111) (lf 7231754255613330292744) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 882803391284674610) (lf 7449927727) (lf 7449927727)) (lf 1080953530431176720)) (node (node (lf 1318945) (lf 1004410478438940684) (lf 1318945) (lf 1318945)) (node (lf 794641) (lf 6272559594774731063308) (lf 794641) (lf 794641)) (lf 68727329366077) (lf 1080977173353726030))) (node (node (node (lf 13221601413) (lf 1080983764853276696) (lf 13221601413) (lf 13221601413)) (node (lf 855780147877691534) (lf 105014501474342) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16980386013) (lf 7969903248337021779988) (lf 16980386013) (lf 16980386013)) (lf 3326245)) (node (node (lf 13892722831) (lf 123157516910646) (lf 13892722831) (lf 13892722831)) (node (lf 9224227823600260169882) (lf 1004411581708681284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1958119) (lf 1062940779310055462) (lf 1958119) (lf 1958119)) (lf 3318163)) (node (node (lf 6107144219) (lf 860268901815189512) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 747672308155727880) (lf 1663051) (lf 1663051)) (node (lf 17248952557) (lf 972886377069330488) (lf 17248952557) (lf 17248952557)) (lf 981891931620196380)) (node (node (lf 352291) (lf 860280997248581652) (lf 352291) (lf 352291)) (node (lf 133605361377491) (lf 76969572433932) (lf 133605361377491) (lf 133605361377491)) (lf 1153060608667254972) (lf 702640708586242064))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333628944) (lf 105015306240048) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1827023) (lf 765702100364902436) (lf 1827023) (lf 1827023)) (lf 3359035)) (node (node (lf 79724123619464) (lf 138553095848026) (lf 79724123619464) (lf 79724123619464)) (node (lf 516155) (lf 972886383981690950) (lf 516155) (lf 516155)) (node (lf 131956832239784) (lf 115454224302128) (lf 131956832239784) (lf 131956832239784)) (lf 3342701)) (node (node (lf 85837127663781805736280084) (lf 891817738707189768) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906611403) (lf 1062924286098276360) (lf 15906611403) (lf 15906611403)) (node (lf 7986896983) (lf 120954064437304) (lf 7986896983) (lf 7986896983)) (lf 11678277678)) (node (node (lf 88858040197222780681601030) (lf 105013293514772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120960776175764) (lf 8117540246923703418892) (lf 120960776175764) (lf 120960776175764)) (lf 9445859000902036996286) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 981870486713761816) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 945846088077295652) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101272279) (lf 765693304271880212) (lf 15101272279) (lf 15101272279)) (lf 3318163)) (node (node (lf 9597722763) (lf 123156577386536) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 1004410480989077554) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990885) (lf 7453376408669798318116) (lf 1990885) (lf 1990885)) (lf 3424585)) (node (node (lf 1243008891927830546) (lf 8855446061760190873654) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 614467) (lf 122609640308818) (lf 614467) (lf 614467)) (node (lf 1639378441399517284) (lf 108859436351536) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 123158389325859)) (node (node (lf 1319055) (lf 860277698176778252) (lf 1319055) (lf 1319055)) (node (lf 1071978770998051014) (lf 891787500795248648) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980599003) (lf 8707836095766389784658) (lf 16980599003) (lf 16980599003)) (lf 1080963977066709046))) (node (node (node (lf 1409392645) (lf 1008901980485435416) (lf 1409392645) (lf 1409392645)) (node (lf 129205167022219) (lf 860290894061338662) (lf 129205167022219) (lf 129205167022219)) (node (lf 1810525) (lf 909808493555810324) (lf 1810525) (lf 1810525)) (lf 3490073)) (node (node (lf 10537246859) (lf 8265123222106065813544) (lf 10537246859) (lf 10537246859)) (node (lf 94905178124558541550665754) (lf 12818743352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 990883183661023270) (lf 7315693605) (lf 7315693605)) (lf 3293523)) (node (node (lf 12282159239) (lf 8265123247394833252438) (lf 12282159239) (lf 12282159239)) (node (lf 1035945575395639430) (lf 666607515399782408) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194319) (lf 990889782341763122) (lf 16175194319) (lf 16175194319)) (lf 1597464)) (node (node (lf 4362346521) (lf 1004418175020449804) (lf 4362346521) (lf 4362346521)) (node (lf 1728595) (lf 6936642381429482881036) (lf 1728595) (lf 1728595)) (lf 114852675792889672121417788) (lf 1008923977362178134))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 122606955462698) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2072797) (lf 8707809040083765051412) (lf 2072797) (lf 2072797)) (lf 3309863)) (node (node (lf 13892706439) (lf 138550948364346) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860061) (lf 945863680263340100) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 972870983906426922) (lf 16040911047) (lf 16040911047)) (lf 3490145)) (node (node (lf 14698127515) (lf 738665112055087112) (lf 14698127515) (lf 14698127515)) (node (lf 12175328519691862294538) (lf 8707610875103090622472) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 972888576092618808) (lf 7852679219) (lf 7852679219)) (lf 1080971123422527516)) (node (node (lf 1400995) (lf 860290892853379092) (lf 1400995) (lf 1400995)) (node (lf 14564352197) (lf 891789696731381772) (lf 14564352197) (lf 14564352197)) (lf 2105583) (lf 92368640737296))) (node (node (node (lf 2751668233) (lf 8043708243428550230044) (lf 2751668233) (lf 2751668233)) (node (lf 12550856883) (lf 107758515421232) (lf 12550856883) (lf 12550856883)) (node (lf 141302345474265) (lf 909817289648767012) (lf 141302345474265) (lf 141302345474265)) (lf 3375425)) (node (node (lf 1204243) (lf 7084369475098456277038) (lf 1204243) (lf 1204243)) (node (lf 1564859) (lf 1062958370959122502) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 7785087024) (lf 7315742763) (lf 7315742763)) (lf 3178869)) (node (node (lf 103914386186381) (lf 945860934235734024) (lf 103914386186381) (lf 103914386186381)) (node (lf 14832672909) (lf 801715508247674888) (lf 14832672909) (lf 14832672909)) (node (lf 2023667) (lf 1062952873937961020) (lf 2023667) (lf 2023667)) (lf 13087801408)) (node (node (lf 100617059377319) (lf 860280998322323492) (lf 100617059377319) (lf 100617059377319)) (node (lf 48934106587159) (lf 738671705970737172) (lf 48934106587159) (lf 48934106587159)) (lf 8657969217) (lf 138548129792016)))) (node (node (node (node (lf 1597575) (lf 927833887449874456) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 990896932388569124) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794139) (lf 765693308298412052) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 11476787339) (lf 7600878305864728363048) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 105015306780722) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 8707755005684329529380) (lf 1990887) (lf 1990887)) (lf 3260747)) (node (node (lf 10537312403) (lf 8855365002464456196160) (lf 10537312403) (lf 10537312403)) (node (lf 1663171) (lf 122610042962008) (lf 1663171) (lf 1663171)) (node (lf 16980484331) (lf 1062968266563715120) (lf 16980484331) (lf 16980484331)) (lf 13087408144)) (node (node (lf 1269903) (lf 860280996711710732) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 8707809033486695284744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250203) (lf 1062968267100749912) (lf 16846250203) (lf 16846250203)) (lf 1008913531800387648))) (node (node (node (lf 4630683653) (lf 1008911876090232856) (lf 4630683653) (lf 4630683653)) (node (lf 1053944578863022218) (lf 891817740720455718) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 68725987057693) (lf 1062930883168108564) (lf 68725987057693) (lf 68725987057693)) (lf 3408159)) (node (node (lf 702640716170477700) (lf 105564793733166) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916399583387) (lf 1004411581171810364) (lf 103916399583387) (lf 103916399583387)) (node (lf 1941733) (lf 891803990382542886) (lf 1941733) (lf 1941733)) (lf 3359067)) (node (node (lf 31337759285257) (lf 9298167937122211463254) (lf 31337759285257) (lf 31337759285257)) (node (lf 729159) (lf 666607519426314248) (lf 729159) (lf 729159)) (node (lf 16040911055) (lf 103361878130744) (lf 16040911055) (lf 16040911055)) (lf 117660831105048)) (node (node (lf 12953329821) (lf 105012756643852) (lf 12953329821) (lf 12953329821)) (node (lf 12470512453668770955282) (lf 8117234002149041668108) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 141304224653533) (lf 1080983770423492698))) (node (node (node (lf 9597689991) (lf 8264898035527627112476) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622097) (lf 1004410480452206634) (lf 35737416622097) (lf 35737416622097)) (node (lf 1826911) (lf 990873289667346452) (lf 1826911) (lf 1826911)) (lf 3359023)) (node (node (lf 26939175837705) (lf 138551351017536) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685107357) (lf 1004423676336767044) (lf 12685107357) (lf 12685107357)) (node (lf 15503777959) (lf 972870985785737258) (lf 15503777959) (lf 15503777959)) (lf 3228003)) (node (node (lf 14698373275) (lf 105012487651336) (lf 14698373275) (lf 14698373275)) (node (lf 15772377291) (lf 74770549178376) (lf 15772377291) (lf 15772377291)) (node (lf 16846315731) (lf 972892974139195448) (lf 16846315731) (lf 16846315731)) (lf 11275624488)) (node (node (lf 10773348921001831055364) (lf 891817739512496148) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14161584277) (lf 990868890009927692) (lf 14161584277) (lf 14161584277)) (lf 2056431) (lf 8264898028930557345808))) (node (node (node (lf 756683911430455428) (lf 9298122869240100470812) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16308986035) (lf 115461539381296) (lf 16308986035) (lf 16308986035)) (node (lf 1153045214564941984) (lf 1062939679261065252) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522881)) (node (node (lf 5570453523) (lf 8265006131814288850990) (lf 5570453523) (lf 5570453523)) (node (lf 35738222010417) (lf 972888576562495562) (lf 35738222010417) (lf 35738222010417)) (node (lf 16846266603) (lf 1062952873400696880) (lf 16846266603) (lf 16846266603)) (lf 3342709)) (node (node (lf 121508719730829) (lf 972852292678778888) (lf 121508719730829) (lf 121508719730829)) (node (lf 120959836651660) (lf 945830694041878536) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577880279) (lf 7748542346939895201862) (lf 16577880279) (lf 16577880279)) (lf 15033720928)) (node (node (lf 127005875314855) (lf 860290893927120932) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311441649815) (lf 7305649324896429572116) (lf 119311441649815) (lf 119311441649815)) (lf 17249050849) (lf 7896134284241535614992))))) (node (node (node (node (node (lf 90119) (lf 8265105194513416765456) (lf 90119) (lf 90119)) (node (lf 8486322021408760414342) (lf 891817740586237988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076798002144061472918) (lf 8707601874500905631764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248952545)) (node (node (lf 92368641532036) (lf 95668786282536) (lf 92368641532036) (lf 92368641532036)) (node (lf 12685041813) (lf 129755190755376) (lf 12685041813) (lf 12685041813)) (node (lf 827459) (lf 909817289648832548) (lf 827459) (lf 827459)) (lf 3260741)) (node (node (lf 12013723795) (lf 8855301946572114755638) (lf 12013723795) (lf 12013723795)) (node (lf 106115624304800) (lf 122609103437898) (lf 106115624304800) (lf 106115624304800)) (node (lf 16846250155) (lf 990899676335603760) (lf 16846250155) (lf 16846250155)) (lf 3375485)) (node (node (lf 8117414155484147122316) (lf 1062924286098661384) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1695823) (lf 7231970428395444469768) (lf 1695823) (lf 1695823)) (node (lf 2023641) (lf 8707854103567829532742) (lf 2023641) (lf 2023641)) (lf 878307492130979886))) (node (node (node (lf 1597587) (lf 12482723864) (lf 1597587) (lf 1597587)) (node (lf 11342749833) (lf 105014367256612) (lf 11342749833) (lf 11342749833)) (node (lf 138003542139083) (lf 945837291111579668) (lf 138003542139083) (lf 138003542139083)) (lf 3178773)) (node (node (lf 9887580933094851559428) (lf 8265006128515753967656) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 122608834625592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 8707836070477622345764) (lf 1925283) (lf 1925283)) (lf 3211601)) (node (node (lf 1220741) (lf 8855401038958056620110) (lf 1220741) (lf 1220741)) (node (lf 1613957) (lf 129750157590623) (lf 1613957) (lf 1613957)) (node (lf 1135039063399416036) (lf 945853783786061874) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 927848735286345744)) (node (node (lf 1564815) (lf 860290892316508172) (lf 1564815) (lf 1564815)) (node (lf 6510206993) (lf 1062924286635638792) (lf 6510206993) (lf 6510206993)) (lf 68727731888189) (lf 1008919577168183374))) (node (node (node (lf 13221568645) (lf 1080981565829988376) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943849737030778894) (lf 1004421475300212774) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1810651) (lf 7969885233938512265236) (lf 1810651) (lf 1810651)) (lf 3227941)) (node (node (lf 9731956875) (lf 138550143057966) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150620029098) (lf 103361878417468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369543845) (lf 8707809049979369701414) (lf 15369543845) (lf 15369543845)) (lf 3277149)) (node (node (lf 84628054252200188107194376) (lf 107764958093380) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 5973254153) (lf 8117306057544056471560) (lf 5973254153) (lf 5973254153)) (node (lf 7584194609) (lf 107759924707384) (lf 7584194609) (lf 7584194609)) (lf 13087506460)) (node (node (lf 1008911880453062800) (lf 1004392886789505044) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 16309248211) (lf 7305649320498383061004) (lf 16309248211) (lf 16309248211)) (lf 1153060609606910140) (lf 1135030262339436640))) (node (node (node (lf 13355835527) (lf 119857237147676) (lf 13355835527) (lf 13355835527)) (node (lf 62125695639569) (lf 1062954526829281322) (lf 62125695639569) (lf 62125695639569)) (node (lf 1843423) (lf 8117315080136474017828) (lf 1843423) (lf 1843423)) (lf 3195187)) (node (node (lf 88520417976457) (lf 138552827412566) (lf 88520417976457) (lf 88520417976457)) (node (lf 16980091037) (lf 107759924928580) (lf 16980091037) (lf 16980091037)) (node (lf 16175112361) (lf 107756703383600) (lf 16175112361) (lf 16175112361)) (lf 3244397)) (node (node (lf 51129237020685) (lf 882810539452432392) (lf 51129237020685) (lf 51129237020685)) (node (lf 14832722117) (lf 945830694041813000) (lf 14832722117) (lf 14832722117)) (node (lf 204517015437412) (lf 1062968266563715128) (lf 204517015437412) (lf 204517015437412)) (lf 927848736896958504)) (node (node (lf 1026913085091496068) (lf 972858889748545556) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 120960776290500) (lf 891789699818504204) (lf 120960776290500) (lf 120960776290500)) (lf 2023615) (lf 102264245534736)))) (node (node (node (node (lf 1138821) (lf 10469212184) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 909817291058266148) (lf 31338833174565) (lf 31338833174565)) (node (lf 53332287348761) (lf 7453232284685629177876) (lf 53332287348761) (lf 53332287348761)) (lf 3187075)) (node (node (lf 2885787659) (lf 113260972589096) (lf 2885787659) (lf 2885787659)) (node (lf 12617924756) (lf 105015306289202) (lf 12617924756) (lf 12617924756)) (node (lf 106994141370981130044981282) (lf 1062939679261130788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260743)) (node (node (lf 14161436819) (lf 8265105215404137693238) (lf 14161436819) (lf 14161436819)) (node (lf 1597507) (lf 1062972121699680338) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314408036) (lf 972886377069330480) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3383707)) (node (node (lf 86441664369572614215221262) (lf 122604674252808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100949364644899552838074382) (lf 7305793433487435923464) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389615675) (lf 8707836091368343273546) (lf 8389615675) (lf 8389615675)) (lf 1135014320159031342))) (node (node (node (lf 1409359877) (lf 16107044888) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 105014500917286) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9224371956933029675162) (lf 801722105317441556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326229)) (node (node (lf 1206980094371930116) (lf 8855364989270316662824) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35737953443865) (lf 120959097602104) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876069) (lf 882796790993518630) (lf 1876069) (lf 1876069)) (lf 3162451)) (node (node (lf 5838921751) (lf 8855446074954330406990) (lf 5838921751) (lf 5838921751)) (node (lf 1035945575865442498) (lf 7969624018563054534664) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449731119) (lf 891810590539431986) (lf 7449731119) (lf 7449731119)) (lf 1080971122617221136)) (node (node (lf 2214830105) (lf 1004413776973873164) (lf 2214830105) (lf 2214830105)) (node (lf 925713) (lf 666609713886167052) (lf 925713) (lf 925713)) (lf 68727329235005) (lf 1135020368882270286))) (node (node (node (lf 11074183301) (lf 1135026961187029016) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260774) (lf 105014769352746) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101304989) (lf 909808496374530068) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 11745222795) (lf 131953610063926) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 909834883244310596) (lf 1548349) (lf 1548349)) (node (lf 2023655) (lf 93462246850602) (lf 2023655) (lf 2023655)) (lf 3375457)) (node (node (lf 10537361555) (lf 666607518017028104) (lf 10537361555) (lf 10537361555)) (node (lf 12175328519692063694914) (lf 747672308692598792) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 140753663541484) (lf 990900775847247928) (lf 140753663541484) (lf 140753663541484)) (lf 1008895937198424092)) (node (node (lf 417827) (lf 1004396185324437524) (lf 417827) (lf 417827)) (node (lf 133605092909203) (lf 891789696731316236) (lf 133605092909203) (lf 133605092909203)) (lf 115457138689183988937637950) (lf 756683904919994384))) (node (node (node (lf 1122313) (lf 9297978754052024352796) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 12818251824) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 90163711967268) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 87970662170764) (lf 131956428636256) (lf 87970662170764) (lf 87970662170764)) (node (lf 516151) (lf 972886377539240006) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 118753161838640) (lf 1925227) (lf 1925227)) (lf 3285391)) (node (node (lf 85837127663781805736280076) (lf 1004411577682149384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14832722061) (lf 74774575710216) (lf 14832722061) (lf 14832722061)) (node (lf 7986798679) (lf 129750157590584) (lf 7986798679) (lf 7986798679)) (lf 13087653934)) (node (node (lf 88859811120685952419553314) (lf 81371645861908) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1761367) (lf 972854493111320588) (lf 1761367) (lf 1761367)) (lf 2105473) (lf 119856431841296)))) (node (node (node (node (lf 1138823) (lf 1008892084880637976) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 1004418176631062564) (lf 31338833174537) (lf 31338833174537)) (node (lf 1777879) (lf 7453250299084138692628) (lf 1777879) (lf 1777879)) (lf 3178761)) (node (node (lf 10403029131) (lf 131952670539816) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855638) (lf 1004411580500721714) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876163) (lf 7748524313849688014884) (lf 1876163) (lf 1876163)) (lf 3162443)) (node (node (lf 1243006692703223812) (lf 8265006138411358617658) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 680003) (lf 1062968266563772504) (lf 680003) (lf 680003)) (node (lf 1639378441600868452) (lf 972888576092618800) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 878287698908119056)) (node (node (lf 1564833) (lf 738667311078342668) (lf 1564833) (lf 1564833)) (node (lf 999912930287337614) (lf 7748542312855034740744) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980598971) (lf 972892976018292818) (lf 16980598971) (lf 16980598971)) (lf 1008908582051905594))) (node (node (node (lf 2483134469) (lf 1008906378532012056) (lf 2483134469) (lf 2483134469)) (node (lf 837765199679471754) (lf 882810541465698342) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 68725987057755) (lf 945837291111645204) (lf 68725987057755) (lf 68725987057755)) (lf 3391773)) (node (node (lf 86321394720901) (lf 8855446054063609479208) (lf 86321394720901) (lf 86321394720901)) (node (lf 94905178124558541550600218) (lf 14966227000) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 91267250126886) (lf 7852564549) (lf 7852564549)) (lf 3342675)) (node (node (lf 14429642887) (lf 8855419057754612645974) (lf 14429642887) (lf 14429642887)) (node (lf 581701) (lf 7453151213295266594824) (lf 581701) (lf 581701)) (node (lf 16175194287) (lf 1062947376379822130) (lf 16175194287) (lf 16175194287)) (lf 105564055535640)) (node (node (lf 6509830169) (lf 1004423672578670604) (lf 6509830169) (lf 6509830169)) (node (lf 12470512453668972421186) (lf 7305577262904345001996) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 139105067180253) (lf 1008926174237950042))) (node (node (node (lf 2617319431) (lf 6862945485923151052828) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622121) (lf 860290894329774122) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810589) (lf 945837293393559572) (lf 1810589) (lf 1810589)) (lf 3162411)) (node (node (lf 13892968591) (lf 113262583201856) (lf 13892968591) (lf 13892968591)) (node (lf 68723839311901) (lf 1004418178778546244) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 990885382684344362) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 12550627475) (lf 860278797419986952) (lf 12550627475) (lf 12550627475)) (node (lf 14698537163) (lf 747672312719130632) (lf 14698537163) (lf 14698537163)) (node (lf 7718199347) (lf 990902974870536248) (lf 7718199347) (lf 7718199347)) (lf 1134996726765027356)) (node (node (lf 1466531) (lf 882810540257738772) (lf 1466531) (lf 1466531)) (node (lf 14564352149) (lf 909804095509299212) (lf 14564352149) (lf 14564352149)) (lf 2105567) (lf 6715371526736136437776))) (node (node (node (lf 79790579942186610048679940) (lf 8265069172313467502620) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12282388627) (lf 122608700391472) (lf 12282388627) (lf 12282388627)) (node (lf 1153045214564942040) (lf 945846087204601892) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408193)) (node (node (lf 3422724115) (lf 8264961095818015064110) (lf 3422724115) (lf 3422724115)) (node (lf 1564855) (lf 108859436556358) (lf 1564855) (lf 1564855)) (node (lf 8255266891) (lf 882808885621522480) (lf 8255266891) (lf 8255266891)) (lf 3228021)) (node (node (lf 121508719730843) (lf 945830694914506760) (lf 121508719730843) (lf 121508719730843)) (node (lf 15906414733) (lf 882780298319167496) (lf 15906414733) (lf 15906414733)) (node (lf 2023655) (lf 7969885260326791331908) (lf 2023655) (lf 2023655)) (lf 13825761358)) (node (node (lf 96218610196615) (lf 105014366699556) (lf 96218610196615) (lf 96218610196615)) (node (lf 103367511432038939215151126) (lf 6567779561946705330196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8657838145) (lf 6715398548333900709904)))) (node (node (node (node (lf 1204363) (lf 963862685005709336) (lf 1204363) (lf 1204363)) (node (lf 31339370061833) (lf 1004423674189283364) (lf 31339370061833) (lf 31339370061833)) (node (lf 51133398278219) (lf 81367618945044) (lf 51133398278219) (lf 51133398278219)) (lf 3244301)) (node (node (lf 11476885643) (lf 8264961092519480180776) (lf 11476885643) (lf 11476885643)) (node (lf 855784546461073558) (lf 97864320278578) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1892547) (lf 891802893958037540) (lf 1892547) (lf 1892547)) (lf 3293515)) (node (node (lf 10537312403) (lf 8265105220901695832128) (lf 10537312403) (lf 10537312403)) (node (lf 1728707) (lf 1062972122370768988) (lf 1728707) (lf 1728707)) (node (lf 139104396091621) (lf 118755041148976) (lf 139104396091621) (lf 139104396091621)) (lf 878297594512916496)) (node (node (lf 1564827) (lf 105012756086796) (lf 1564827) (lf 1564827)) (node (lf 794703) (lf 945830696323792904) (lf 794703) (lf 794703)) (node (lf 16846250171) (lf 1062970466124005468) (lf 16846250171) (lf 16846250171)) (lf 1080969474624847936))) (node (node (node (lf 4630814725) (lf 1135012667535654936) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 1004411579695415334) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1567320846489067610) (lf 81371645542420) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3440927)) (node (node (lf 1171471) (lf 113261375242286) (lf 1171471) (lf 1171471)) (node (lf 138001394393259) (lf 945860937725395004) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876165) (lf 909818389160460326) (lf 1876165) (lf 1876165)) (lf 3391835)) (node (node (lf 48932092846101) (lf 8855446081551400173658) (lf 48932092846101) (lf 48932092846101)) (node (lf 581641) (lf 6125057697579801018376) (lf 581641) (lf 581641)) (node (lf 16040911023) (lf 891820483057057848) (lf 16040911023) (lf 16040911023)) (lf 123156241842200)) (node (node (lf 15100813469) (lf 76973599350796) (lf 15100813469) (lf 15100813469)) (node (lf 102158438020456222074355730) (lf 8707529812508821061644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 141304224653501) (lf 1135026963804553306))) (node (node (node (lf 10134560903) (lf 9297915703657241051164) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446959) (lf 945860936517435434) (lf 62126769446959) (lf 62126769446959)) (node (lf 794719) (lf 1062930883705405460) (lf 794719) (lf 794719)) (lf 3457327)) (node (node (lf 1140957193) (lf 123159127523406) (lf 1140957193) (lf 1140957193)) (node (lf 16980091067) (lf 1062957277017636932) (lf 16980091067) (lf 16980091067)) (node (lf 1974503) (lf 882803388063301680) (lf 1974503) (lf 1974503)) (lf 3260771)) (node (node (lf 8043618171440365453450) (lf 860285394489851912) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14698504331) (lf 846751500763267080) (lf 14698504331) (lf 14698504331)) (node (lf 16846315699) (lf 990907372917112888) (lf 16846315699) (lf 16846315699)) (lf 11274838056)) (node (node (lf 10773348921001831055364) (lf 1004411578487455764) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832836805) (lf 1062926485121597452) (lf 14832836805) (lf 14832836805)) (lf 2056415) (lf 8855193839290336739344))) (node (node (node (lf 79174032212100) (lf 8855419025868775440412) (lf 79174032212100) (lf 79174032212100)) (node (lf 16308920467) (lf 115455096930352) (lf 16308920467) (lf 16308920467)) (node (lf 1153045214564909216) (lf 90167738499108) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3547567)) (node (node (lf 10134659219) (lf 8855364992568851546158) (lf 10134659219) (lf 10134659219)) (node (lf 96716463925156082222497824) (lf 1004421477716131914) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906726091) (lf 103361878130736) (lf 15906726091) (lf 15906726091)) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 990896930509520904) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129755929673868) (lf 972852292208754696) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577880247) (lf 909835984165224518) (lf 16577880247) (lf 16577880247)) (lf 15033983072)) (node (node (lf 127005875364007) (lf 882810541331480612) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211661586583) (lf 7453223277486374420500) (lf 118211661586583) (lf 118211661586583)) (lf 17249050817) (lf 8043708236831480463376))))))
set_option maxRecDepth 524288 in
private def p21512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7240ec422f85d60c120e6c1cd045d08b60e6822c85330bbc14c41f3839607ca0f7c1cb03dd07c60e581f083db072c0f64353862a0d4a123c2f1048d0916178824484e7073c13943bb85d63682180c2eb06010bfe17582fe862f0c5c1dd432b86260caa1dbc317076d0efe18b83be87730c5c1dc442188c21082212c461084919f633f867c8cdf19fc337418f8dae063a31cc6d70c711a8e36b86a28ce71b5c36046358dae18d2326c6730c991896339862480171b3400546c98d9a1b22355c6cd0d55188e36686228d6b1b3435a465f8de2197a35dc7010d751a5638086948ddf1c2c38446bf8e161afa36fc70f0dbd184e38786128d7b1c3c35e46b98e1e1ae2336c70f0cd919a638786688dc71bbc37c46c78dde1b1a362c6ff0d891a6e37f869a8cc71bfc331461f8dfe187a353c7050d4d198638286608db71c0c36d460d8e061832357c7030d5d173e38985ce8dc31c442e746df8e1a173a247c6df091d1b7636e848e8db71b6c24746438dc6123a320c6e1091d063e321818e8c7f19040c7463b8c7e063a309c63b031d002e309800a8c1b183400542b585da0ad215bc2ed056d108e230842287ef118c1fb43f988c60fe21c7c465071d0d4618a835086ab0c541aa434f862a0d3a1dec317077911ce22f84729c8b06e47224e418442390271fc2231c7d38f617a8e3c9c6b088471a430d838a0c32719c1d31c6538de0ea8e369c5f0bd47174de38bee378a70ec4f91c39381e2b08e069b9b0c446e64dcf896a373a6f9c4691be536ee17c8dba849f0be4127425585f209521cec46d073908de0ea82368477075411d423983aa08e2215c46908550d9618e8364872f11b41cb439588da0e521cdc46d07350a8617b82a0854b0bdc15242a785ee0a9a166c2f505990b1e17a82c6858b0bd4162420783a6081a101c1d3040508260e98208847b075411e43d1863e0f42100c1d304010cd618d8334881311ac204440788d6101a202c46b08090a7e17b829e85470bdc151428383ae0a0a11fc1d5047d0cce18d8332865f0c6c197433186360cc2200c46b0801100e235840286130bcc184430785e60c1a23dc46708f51e1e29a8786886711a4219442f88d210ba216c469085910c6234843088f3119c23c447788ce11da23ec46708f939462628e009c4707547114dc788d6371a6ebc2f71bad18ce38086328c7b18f40c7466b8e0219aa727c5670d121bea726c62d0df5392e0eb85970b220a0a724c0d3019e00a2723c49f003a0812722c45f0bee11ca721c2f9019636ea720c1d1008a38cc24881e69c7f07442698e05001a081a71cc1b91c7138f62cb82c69c7714cc29884ac9c2f131c70b4e3988be17dc23986d5060538de18e850909590b2617a82c89c6b0114030807c8cb719cc32d4e3380c2081a718c4db09ae17b2138c1cf04e138be2cb82c88e731d9c39c82af0f3138b602180829c570a9409a80829c530c6c26883329c4f074c269820285970bd41654e2585ea165c1654e238a12028411e425385f2094a710c24f0c1714fc29d84ac861b182c1864e1f80720c8a70ec1cd012608ba191c4b306451a2636686888c5b1b343164e1b89721abc3818e198dea159a317c6730c5d385e02981e68b47126c24e85a29b4b13746d24e158c1611f2709c0cb01dd38462f983009c1f023c6f34db3896236ca706c0f30c4d382e6fe85f90bd919960e18dfa81e71c0c33240ed81e606540764e09819a03aa703c10f07a10a5e17782969c0b13040f34de385d6378a701c4c11c03012c0f3465d8e1e19726ffc6d10c6f1c2c31b4dfd8b2616442564dfb819603c20f3c1d103cd08160e982049b4b074c6d24df985e618141864df785e60c326fac14d08490e6623680d7073137ce2cc83c7085d1b5633d86d70da937c60e080f09bc706e41824189809204040144187830e06440c44dd5891e378c28a46198e0a186230ac5370a9d078625784c1097e322c6a181c9007e078432586150d1212fc6a183110982322c01f8dd483bf072432281de9bdf17ec2e24ded8dce191a6f5c6b90e1e18c26f4c5ab0a29379e01680df015137962478de38dca1c0c36d4de18b5615a20edc1c903b5373e0e48dce9bbf13cc2884ddd86220c8a6edc4f50a211a1634286e78dfe1b9a6ecc5ad0ad1184630886f90ad1375e2c281390545375625783229ba707240f04dd196fe03746774dcf806e07826e6c4b7007a0c8a6e5c0f90231372625c81e09b8f161409c84049b8b06cc0c784730c761c3c3674dc3862e154c07c83bc9b830464324862b8dde18aa34bc6970e06186a6dfc167015d36f629a854e9b7714dc1294087813202f2042c087001a021223fc46708fd145e2c385890bd9144e28b84830a2536e627985148b9b0a146174101820203fc0d543998a820e62128c2f904a1172e2e585d10b9936de23683989b6b1bd4346c7030d2d183e307868c8caf1c0c32b4005800a000427a822c9b6716b428a46b38c221aca6d8c69b0dfe1ac2328c6510e0a199a6d7c5151b5b1a5c38186e49b571c14328424d85f2093234fc6150d3d193e381864e9b5304d4098802886170bcc1854da7897a153a6d2c06d040d1e1e234835707310c0e17583028e5f01e403d802883bb07240ee47238e5e1e8439182610f0d1cbe6d2878d04ba1cba6d2c25f04d21c7a6d1c06500d206aa6d0c1b90601) (ReplayFast.packedGroup 6 0x3be451b886313e628bc01b899b06ee292c25a8a2d149a36bc77c8a3710c627cc517803713360ddc5258a2d12ae0dac5208001149228c44e48355083e0f745214a2f9df228dc77f8a4b06ee0da44cd8a41012228cc3258623015203845174a33946628ba77fcef9146e218c4f98eff13360dac5208a4d1e0312d46e98ded1b7129364ab8a490b56293277fca2d10c627cc4ab8a491b9e191c37386f114993be643189f31def00fc25d8ddd0d1619346e9495790c627cc4ab8a3706e60d9c1ba8a4b1482266c25a8a2d006e373c0488a3d8c8a192c323868d0c461b9c1a980a9075214424abca31139217ac0d38197066e0d1451e895709a2010c031833300fe36dc1b780ee9dd7018c19a4a319462292477b86490dc63be47758a4c9df3218c4f98a311df2292277bc86313e600ec77c8dd2946b05f41744a3190c627cc0e48a4d0cfe2934518886313e612e477b803b0c96192431686e314693bf63448ddc946b04642b485a502c20bd4179816905d228d277dc37703013be625d8a37096a0dcc52548d185aa2342775c567146315547758a309def03e407b8a4314623bd617a82f71de7043c2b082829dd70bd417b85510aa60a0c0878a429db312e476c4ee18dc6159a516c4f51dc228b2519c86313e6076410c8a329dcf076430f80a890c70bd4179886300963b745168e05044e3b9c77589c905120a2c5188a3505662342773c863009638141138957145e28cc17e8a35050a0a2c51889c9149a00bc7734ef185e620a2775ca3305e6255c09e88289dbb0bd417c8edc9dcf3bc477548639336218c14589c9006a0a1451880f7149a155451982f31de2159c7758ee70df622343168227022e04f44ab4ef1949a0a2c4e48a33034e065c25b8a371c2e089c0788957145e038c777c13d0fa1218e4cd8a351466065c0cf82f31dde27240bf816510c60bf45174eef809e266c51981a7032e0bcc7028227145e255c07482fd01ba1fa2776c2f505f239aa775c55501ee3864774c2ab1dc93b9e2aa80f71dce386613880f31c313b9e1568ee5822e39342b34ee3811e02b2770c2f505f213bc279823f0142290230fc61f0c8d3b7e76b81dc9dbb026411b4edb89a20cd276ccdd31daf159c76ac6e30c913b4e2aa85668abf07540e9824e8ab7157c2ad45b58b1e16d2768c27f05213b3e3038df49d9b070c303847e9d9706546db4ec98c4e045a763c0bb03760612762c15d0b4210ba761c5f90b1516ce2f885b29d83180c2c540c9818e032401442b5889e06fe30181be8297052c2c782b4838b071436b41bf837e11ea75fcda9005209dc1514189813207540c44dff838237e2476c3ab10d521e61d5839f10f121b61d5894288e706cc0a684391bfe11ca433c86711da10e44364867886e10f443344098272102275ec437103104360db81448213043408481aa9d77011c0414eb98782100275bc00f002e020a689c1c10c1237da5b6cb6d0676344a172c2e506113a1611d85391d093ad605d80ec9d67150406b839a9cb3034472c4297825e0a5a758c0991d5f140411d4e7f85c239fa70ac1b91c293ab61e084049d57015c0f94e9f8a823a7a754c5070479047e0a7811f0301371609c84068b6711cc6e285b29d4f0f441f54ea583ee18da751ce4904a53a8618f831d08593a7e06b8252852f15cc14b435f8732388c6f0415b86be056c2184e9d86ae17442ea8e9b88623a660ce8db69d2f01240434e95809202f2749c1f504a6068c1524e9189ba01b419a4de181ae3782747c6250d1539b60df8e6c9c1302ec7044e7985ea39e2746c0430c8200a2745cdc508e53a260ce80f09d0f18cc33c822e9d0b14246db4e5f8b2a397a0b7c30302de18e433d4e8384560ade0a582b69d03053c0a88028856f0b5415b4e7f82a6389273ec6250dd939ee2be85ec9cf3166c164855b8ab617b20dec1bd0c120c2a73bc039015939d6031807e9ce719146e94e7185ae17cc181416d85aa05b2737c5dd05950ade2c782b69cdb181c23e4e6b8a0208e236fc60708a519de18185b50dde19da228c5fd08a237d231bc24d04a614ec11e4571860218d40a244338b4210ca296c40d07f30ca42b982ed825e0fe20b6c58f02960bb421e85f10366117c36786d10cda18dc37782b7056a05b40b785b50b661c2404784f50aaa03dc28886e50cae03cc36d822d04e215c429686de846708cc1274e698b36055c14082cc9ccf03340784e6584760b32731c4d30409114e0df84529cc306740754425829a10ec2c684249cbf0d5c2184e5d896a373c6f685149cb702ec0dd8e2a9cb30d6c0514e5786ae0e6272ac0cd017603ba729c5f5060538ae06680ee9c43032c1284e158bee0c0a708c5250b8937fe6ff816e8de7032c6f4467d8cfa1bca6fac1c308f918d631a867a9bd314dc1284de18a8209426e4c6b30d0d371637786d0861b0bcc186445388a611f2321c65b0c8536fe0de8df68c83017402f81aa8017002c3204da1831e173a389c53507351c4602080bd002e01f2360c58d0d811c3e63884b718fd1c362f8843d08e51b6629b824e8cdf19bc36c470b814a03b2384c5b3096216d2382c45f1b891c0e17b8e2a8e030be471046ff806a36fa37cc4b11bc11bc62588de88daf119c70a46cd85d63842191c31106451b062308df48cff00ec6e445cd8972374a182c5f90b910bbe14585cc83b3)) (q (ReplayFast.packedGroup 6 0x18b46e5462f8d6e18bc08b44098b0a10224b6c03700622cb2329c1f104d6198c3294651841a0772240c64b0d1200fc25d8ddc83df07bc41984bb130907be419845900aa2a4c4d489d71dba00ec07b8a59136212044b681ee890328c402a41ef92ea19140ee8485090209c432881ee92eb193c0798974936311645498055052a2a8a33ace710c2619d20b7c1b102dd267607e85570779173e4f985ce9337002413949958dc61ba24c8c2d711a920ce22c89ff106627ea315c1190c561a1c6ee451589ea1452419c833096e289a4bfc41f077920ce4fc88331386289c4c8897f142526462aa8055052a03f470c497f8bb2179c1eb858a92eb07bc245c48b04e120ce089829088b325d422c8a2712ea11644ff8ac9132a20cc52189c31dea284c2a9896592ca159a419cef51426154c251897f13ea20cc510899106f20dc450e8a0d012613e420f83bd1b620d524c8cef51426154c00189599c9e3772419c4a312fe27d427a8ef51426154c41989c3050e27f42d685690dee1b9c6d948339dea284c2a98a4d0df615a42d282f505e616b42d589fd146a287222cc45905122b2477a82851066256455189d315562674550495990660a1422c828915923bd44ac89a915723b744cd8a5892b325644c889d51dba273456989d092b3176428685e10b8e25644d8899d134d26c61798edd1362295c52785ad05fa23724d8c0f90aa600f402a82f905e62674538824313463ba445e49a385ee0be445c499d940e259652686fa92b326c455f8edd14fa2b4c52f4833850a26f45628ab51dba20cc534445992ea1164520483395a62a2222ccadf08b226e4558828515863b745338ad3150d1166564845913460a144d38eed133a2b4c4cf44599dda3bd47288289050a11644e68a5f14a600f407c8833022e04f41138958906718ac3438dcc88b3015417a82f905e620cc5508a6f048622f445d83eb05a60b44463845910c120ce7288ae513aa2afc01e855301f229c44ea805505ee0be4121822712ca04f47788ee910652b967288ad313a229f401e855301f2089c4e882f712ba04f47788ee910492b7e56f8eed14b20a1455c899b15452b4e02a82f905e6262a564c97500aa0be41798ac9096e12c44ff8adf050a3bb45398ab91546262c52c4ac992ea2b942598a4180aa0be41798a27164a0a147768ac5156a2a244c58a6892eb25d425d84b915c92616525898500a91a166ee86850a2125ee03f822892eb29044ba8055007e25ea54cc1a7032e03ba520c9751482292a526c6891b99292e01f8970948301541068a6e92eb25d477a805515a6275c01d8ae5145a0774518c20d14e528b62a98ed69433015c09e8076940f154c6ec49759486128c143897513522a8c4bf8a591572266e02a82f905e629cc4c5c24305fa22f24bac055007e25d437e864d03ba2616106820f14dd25fe17a82f9148125d601f805512ea25ee107897192e207724baca430aa2159c55a49719dfa192a4b6c24314e5259e27a86f092bf024420f835492a7007c141494d83b625266f6851090c7038c3f944878a8e1fca0bdc61b0d1a0d4a02ac86313360bdc17c8e270446089402a8a07067e254a02ac17b10c60bdc17c8e2704160894111899b12fe25b425d84b903b2192c02a89d7129a25d44e9405590c605ec17b82f91c4e25b425c8ab5096a12ec2438223044a25fc0e484d3041201544cd86450c9625ec4af8967130a18341bb8369129202444b8496d85ee218c17c8e27044608940bd897f041625b40ee497f807628b44a6496d92da218c17b82f91c4e08944bf898a92bf03dc07c8a4d12bd25fe1a2886302f625b43258ab505ee0be47138223145a266c4bdcac912eb18b452583d513da2c4409e80f9022d25b60bd82f710c60be4713820b044625b451681dd02f625b4325868912ea218c4cd8dcd067627724bac6490dc625d4576896c92eb17642f3897507be162a4bac2f710c60be4713817b044625d41488ef507d125d617b886305f2134c104801905ea102c2b38551050628c24b6c17b10c60bdc17c8e27041608944a6803b03ba191432586490d5e18b434486e31b9a259c4b683d507be25d44bf855301f2372c2b4843b077905ee17b886305f2389c112899b12f605ec54c896682f705ec50c84b905ee218c17c8e27041600c40ee8a19006225ec0bd84b90c961a246ee8aed90c6266c564c33f159125ee431899b07c6292c4b6c2f710c60be47138225133625b419e897a953716ac7804a4b867e0d245764a1990c60bdc17c8e27044a088c4cd8a0712a6292c4ff83e3068228620bdc86305ee0be47138223144e0bdc43182f91c4e065c1128a9b034e3be41ba836b06ee03c417b82f909a6082400b800d1c4e089405e817b1b5e25745418a7b150e29c401885b11e013be654482f710c60be47138225034e065c0748daf956a0bdc6d78ef904ba1f4477fc2ab0fc93be617b82f91046387615588b89b5f0be417988bd0fd2098427588da95372b941a2886305ee0be4713822513362a6619b896c949b3bd45884a4b8676254a16cc5af05b1190e27c86431c392926443825d1119290e17a82f702060a0a520c099047d28de04780a894671424050823e946315542a98a9b07aa2a62517c4f906a528b6018802f138527ce23280c5031d272623e83df08fd266e17b82f912af1374036820890c7) (q (ReplayFast.packedGroup 6 0x235a123c643048d3e667cc88949f4f0e7c3f54f9f813a08ea745c8c71132095c46e45b59d1616d27bbc8c304ae2362273c2d710d10b8e27382e31eee3e7c7d1c44b1d9d3e7e7bb85350a6e3e7c7d182571f4b22fc1cf88c29f4714d47d0c88f073e22527cfcf770a6a3e7c46c839f11ad3e7e0c582e29f3b0e7c44742e385c6139e2738f7694930ae411c42e39eee14dc171826384c629243f482570fc529263ea82639492098c12c88bc9f3709d46eb42e39eee14dc29a82e31f3a1fac1cf8f9a9f3b3ddc29b853504b20e8c45f4f9b861a3e62171c7d50a6a0e8c44741bd85c606f27ccc7f104b2230a7cbc7d104b2208a793cf270fe53e5614182909f27018c1cb4f91888a11da7c7c191085d37ae6f581449f1b10f416b86d49f17112c23b4df59c1a0de46fa4f5d84ea27ca78fcf2b0fe63c7c46d4f359eba3cd446d825711893e26414882304be20ba7c3c1010275246e1d0891a9f0b02e46d44f83821606aa7bfc0cd1efd3e061d083ab11bd3dfe04b809b0e7a0ff41cb4f7d8b6216b46b64f7b8756230c2a08f798742237a7bbc4e9028d3dd646c8f6984be230a244c08f091208b27b3cf671ec21fcc2a088c504ba3da446d4f7382720a927b8c4f312993d9e7b08f670fe53d961d587f09ec33d947b04f6f807e07727b6c01900fd3d8679585411ec13dae7b287f31ed30c341d688ee9ecf0e8c4704f65861a0eac1d787f09ec70c34401400589ea144437286ed0cae193400281dc93ab132c4ea4f61875e0e843f54f5f9eb223ba7aecf35112d3d0e01b8267146d187e01b80ab04cf187c0ee418b8baa3cc20a3c5d503163cc40a3418b828e099c0c58f4311de236c12b88c51eb715047acc39f11c13d0e13288d904ca3cd42a083a511ad062e0a388970baa3cc40c582678baa06362258df483173cd42a08173911e0e9444a417182e2062c0b94147828e3c8c2a08f170fe6238418683a711dd051e7a18f230a823c5c13387eb061a0e943f84143828e06340a14f439e46150444b87d50752223a791cf43112e1fcc12c88c49e2f3c8c44b8f170fe53d5e19980d304993d560ab872e9ea70ae41484f5180d2081a59fc21f04262cfa7a7c8470652210a2b8c1b50ae1112622485c49e9b05741664f4b80da081248ec91d073e248279bc0cf1e6d0ff603583fd06693d261d687f29e8f03845e44f4580c2017c1534a31801a28c279ecc831e7a2d0a7a1cf4304b6099c3f14f438faa09844434f418faa01d43e84f3f87621f52349c6b90d253cf619d8c849e773cec44742bd857a08f279dc32911213ce603a888c9e6f02641264f359e6a097c13288869e6b223412d88bc9e67068c07446d59c8a1b541dd4f31838237da797c01f01793cb622a85c49e573cac130825f0fd13cae45e82690fc502be08483d0815702bc00080aa9e53018c7144f27874e2382791cf230fd209943ea4f258826206a791c26704d222320a9c15305913c86065824c9e3f09744624f1d837603c278dc06306653c6608c800901593c5e13188da9e2b027c11d47e78fa61f9c16a87f4929b12d44a64643862a190a77cc4131df1286610b8a1892eb12c44ba49b1805a26c2774c4cd1dd13c4e01b81dc9e2300ec0ee4f0f80723772738c4b31b71384622a8e1083f704d40fd496d807e25b20a5c2d50295397e0d88e709c3f112472f43118622387a36bc1c10dad19fe0e4867e877717dc1dd4809808a202215ac41b05691c4e06687129e1b06440ce80ee8eef1ddc1cf877c9e1709643ae4f09811e13d41164f078c6e08da782c35b01a20e5a6e2c5851b893c0e26684cf0bd93bf604c809504a120261138e048fff1ffc1d683a312551ffe404839f0ffd3be603a82ad021935de2f185dd0ac638ea5c9cb93068a0cfc6bb4b9397260cdc5c8480b8336064c0c048039006202c1d183af125d202e40188010742202a281c50306c93ba627d84bd0959200e1d683ab073e200a76ac4d5066507ee0fd82a48e7b11b406681aa8e771cec39e84ac8d8b1b143584ebd8a7212b2730c44506ae3a7423e8191032a10c42ee8db69c9b026411e4e198baa17742e24e0d838603ba704c1bb1c11381e2f485d70a9d37660d4819901dd212e01d884a94d72c1c51e8a6a9b831554138497f81f225fa6d9c03b1b8207724ccc99902ce287a6d7c04501052cb645b839f115d2c9676a81dc9623026411d4aed80c23aea572c1a9033203c24a1cb03083e2c3a442c94311092b7e12186529593154c2b34943928610e44a24ac581c228da55fc50104792ae614a8a3a845f06e42fb822f0daa3912558c0631c592aae28085269283107c4ce484b8aa6212c6e5486d90da250243ac46908da0e2420f887494cf13cc35886b30d361a1c1aa80010645297e249823c949b13cc20f834e948711ac23689f4948318443434a3d88d211b451ac0a10a120d92518c0170179213e235846913fd212e726856883fb0a8c152827903fa12b240ac8151462212c21e884e946310e421d8852942727fc1f54a0d80c2020a503c24303e127fe18f8e0693eb018c198483985ae0b5441c46778be6163433b468589661a124f9c2df1c5d205640a8ebd102d09ce07b8555022e383413949d7832239824eac05b03e1274e6e789bd812213cc51e49b98392193433f49b181be02ba4d4c0910151261604884f306a525d650381650df6) (ReplayFast.packedGroup 6 0x32c2ee85d5052e089409780230c6e056e16f8f26825f175429182970bc6162c20581511012150429f8f1b00f601e406583f70a4a1144798850d0bba182c0c58fb50532384c0d6847308aa17240ad82cf082e051c0978529923a0eac48d412f8a52152433e8e151c7221e421c812f0cf119f6488893b125e0ca4674429980f6032c1fb85eb0bba17a42f180b301ce1cbc14c81090ac50a5e0a880cb07ee1504292852308a21754798850d0bba14a42f18f1d01da03c4382837106f202cc05c81ad0862162c14b840b059e0b7c31b81f7044611cc3aa81470cf91d563cc87a1074a1e7233ec5490f8a1d543de84391c7111ce2ee85e30c1600a414c8563020a3b420a8c4730a4606ec17380bb08b63b1c72a8151029e275c74489230e5d11ce33e8473101203b233ec523122e19f478589231dd119f62398f0d0c62148c48b84fb01da149422885d51e6214342f585e30cfa387c39e81ad0b16102c42681d7051a0b3c3cb879f07561e6a3cbc529028e1e5c2a487ed1c7121362ea85e30b1614f429284fb095a105c29e807b00f20cd47828ea504fe1cba3f6c75308721eea239c7ed10121fb40e88523122e0de41b88377014a14942ea8f3109f614342f585dd0bc61c147ad843103fa13342a184ad019a0e5c39e8297035a0b3c142858b0ac6102c1fd884d08a214a449b88f7028e385433c85f70a521524239886a926f051c48ccb5d068a339a239c473025d23de47b854912211fb6291837109f617542f187ed00f2039426685430b160e5c20b83348fdb148c05c80b306e213ec2668543019a0e5c11481d30fd923de7b38911055623da488c915055621423cbc74f0f2e1f0c16885488cfb0b7c48c867d03ae3af2426c84d0756236a426c45111b119f616f827d123104be49b8911109a0aac09745498bea152433e8e529c7b0b444694e2f81663e120fecfc303f9246671e8fcd1c5d220e1688826902f3e640da81b1102d21c644182d305ae21c2441c91905a2220a211c58d029a10ec2114f83970a03745f0490780b607ca3fdc125030d1fde225838084bb1fdc3fd826904b923e67c1802891eb2e1419d8d468ff723d448346d384ea1b4c16447f9808201fa3fbc7f90fee1fea47ac26111e9097612e88f88fef097c3fb4805873e20127e9c2790ac50a9e31882a69fa3350c7e5c3371a9921061d583a1108116d621e85b491ef097c47b4f838bd617a40838f829eab05647aa43018bea0c027e4c1d702161cba491c4a1094e150a48bc31b1f9121ce439891705aa248a7e4c31d1d123f1606683969f7f090c4ea43c5878a10123f6c31b0bc608a475f806d0fd93e660dc81b3036e204a75fc1fb1d7d336e664824319b53dde26a832e9e67064c7994f6790a220f412f88349eb7064c7e54ef9907a06bc4394ea58bba178c2548563079600a2744c49f1f891fb62f585dd0bd217543f64e31812e02540d548d7809a02f23edc7dd073e1f6a462c06706652306282823a917f027c0d547ed9c6208223f2c28505991c160c88e888dc309d44f986d383360a8a35cc1bb1e1a0602334c27d1e99190e223842a8c63064c7e4453388720534382452d802e034c31b43bb8106010407742e38096021a14cc4ab095209fc13e8ea500510a5e2ee85d50b8e0de42e4415385ba054a0c5c2e71fa1054e13e8152828f051c2758147052e17540c582991f463cc47bb42998316051c29a82970baa3cc4321418b852e062c7cc830d04c5062e0a388c1052e235c29985350bc611bc0c587e502563ec43f68fa10ae63be415686310cd21ae414c852d03d622fa0c5c297028e230429985e304f204d20a3c29703160b8c2ea882f1ece051c7e983bb1f7d169e20d847e87771e0c3c0853d0a7212b46ff88db118a0bc42ea85290bc6117c20985f71fae233c155858b082e23942b9812f0dc219e436983bb1c8a0b3c2d38f5b11e53f5e3c187810a7a14e425685d50bc6162c2ee85e304f20a842b182231fab0f5c1484fd38baa3d647df46a38d4619ea7e3c4cd09d93e761d68fa68c87190c7ce47e59172222412c87e49f53074c0e882289e171274251854291830b8c29885331f520a5c7e38f0a8fdb1fb4448825911813c2e2998531052e0b8c7d48f0b1c753f4605d845b1d8e05440a7872f13ad3f3e70081e7008a03b209ac2a3054204d41024f15858e3c541644fcd82b208ea7e5c1a301e1047e05d845701da03bc786811f0302010c0644fc9834603ba1e1c3c308093f1e3b782590ec13c2e785876c9f2f148c2e248d79f2e206a0c6c18d11ad3f1625285429eeb0f1c1ab842a9ec313ec293418d84be22fa0c5cf610baa063414b818b07563dd27e1c1d303ae0a827e0c50516213d6e2ee85d51e4f11542e4418b83163d8275ec53d1d790a5e14b8f270a6e17547ad8fbf831a23ba7adc5371eb53c9e14b85370bc63c9c4778fbd88363b02793c5370a823c9a7ddc27d05913ee643582d711e50a5e14b841b0bc63b027d8c4171f613ede20b858a9f6b07d47d9c27905413ec61e18faf880a100409b83329f5b0c7c18d84009f570de40764f7b8e661cd4256477f8efa1dfc25646bb84f20a8a335c04101050a5e1208f7a825f15cc09785dd0bc61aec335829687ef07540e98f20852f0fdc14b83b504de158a7d4c71d0e3612b27d2c2db06113dde7bb88948c8711bc7d2839f04ae)))) (q (q (ReplayFast.packedGroup 6 0x1a2e0188553095e01243638e7288bb154c25e8ae1098228044a38499092e118422e84631e52018c021868b13561fe401480f5077e1ac434d834f159e0e4c35481008ff3018c05987f88d8f126424b846108c61a34357834f077e2b3c07a809b00511a2e2a9846108c6373c32283fb8d5e0eda082c4bd00562b842608a01128e126424b84af092211747e183fb15b20d244b480630d16276402181050052022436389ab006e373c4de864b0c8e2b3c31186e7014202a452d83af1bb51b1e71886a981ce1fe2345c02b0982280433f84c10056280401d86470dce3b6401584bd15c212bc24685110d03151c53a43fb895e1244230845f07ae0fec4ec8eeb1d2200ec4b48a3904220f4c0ee8adb0c9616ac364843e80571304257834506860cdc4b8802b12fa2bbc50d8f29007e1aa45848ddd00c6126424b86810d161a34326834f15fa19fc4f38043020a0d6c014402b8982118422f802b12aa00fc354897707ae253c6e686870d8e0f4c34189808d53118423186a8805713040158ef714111aa62a986a906451a0e2d5843e805713042488f291dd60fec0158a15007e124477583fb00c60c8c34586830c9a1a9c4c389b31d1219fc1058e2d13c5261e020807f08ca117c06d83b30a8e29fa015c0630932125c257846108ba118c2a983b70d66299c3438ddd1b9a0c44015803f138a265c4198a0f01360e4c03f802901ce04024b8c4c1097a12bc248846108c62bd45118987162e3bac01f83fb161a154c6ee86a99b920eda34cc095013636da1a7c46508c213cc1a745578aae27bc34c8ae7007a0d141a18337131a2c6c57b84d100c63bac1fd8b130d861acc3438ddd097628a4352c2271b5d1a662ab89ef0d3226341a48b1b08c2117c35283d507be2a2c4df46998aae27bc35489bf0d322c6c352c6a5164e1194230836b07aa2c1458984f3069e36c436146998d5226fc2ab89ef008e1a94593846508c2117c19e8af71fd20dac58284f3069e1a8434c864d0d4e0ecc06d8ec70416089c51486ad896a3c42354c55713de25c435486ac95172c8458981670d861b1422046ad8aae27bc3528b2708ca117c356497188c2117c35986c70d862c4c1ec8b2102ce1102361c46108c603e41dc46a588ca118422f8377137e0dcc1b48b21160a059c048844106a21a34361455792e22b9c02886a5160a3fac30d83e316362a7c5938557067a0ddc4c68af7137e384c0488227151628a4070803701512a7e4b88ae70d4a2c14232846109e60d3c34e86b31fd61b0c22f83e507ba2c84589843f128216c454f8287158d3fae23284610d1a0d3c1a884f301222c9c1bb89be9563041401446a592e22b9c1ee8b1315622c9c232845f06d626fc35286ad9fd21ab41d94fe98a8e2a2a356c0e115151a9623086a50d5a1abc326899d153e0a246e78a28956325c41b48ae692e325c42ab898c92e33fa4514803f09760cdc57b8ab1041625c27f4c557131a0cdc57b82271561155e1a2834915ce0f8c58d42718aae09c21aac4f306a9194625d86508e7b0bdc2bd85ec87ff0ffc39e433380da0cca7f3c2e70b953f9627284df0959368e6d182088667137419944078b02101a15fc2bf1d513f7e29b8dbb1fbe093a7f1c017019e081c6dd4fe1865224b243dc32910f515662ae85590bd93f7e067823c918b38a426888c500da36ea7eec4d3040d3dd62cc8f749fb7180430a4fd98aee15d42564fd78c0a36fa226c44d08ed3f364d4869713090d8e1b1839c8157144c73e80aa9f870ffc03583349f6b15e42034f9989fe0d927c2c4d90bd923d647a8d529ee70cec6854f6799e233cc2d58cf49e973a4412985411eed3cb62af80291c920184129425583a60952792c4a909563b440144f1d80ce0cd278dc49d11893c4e248849b0a4d3c2e040805d00c60e6a77cc33500ce36da763c0630101286627e852688ff17742e8854e8237180c23f41158236000c08a48a989a213b2450c21b1d11215e169885690e70abc154883690e3216445482d51141205e438887284b7096c40b484b8972212a4bac02f143117fe01a8974878715f41e142e58bfe0b9235dc57f0d7519a62cd86689d1312d478941538b36054a2c2c5851ee5395626e8f4a9ca7083c79d484d8a96213271ec01d0105387e02289029c2b0cdc6874e1380c6020a684c4cd097e13b2634c0130036020a31ac0631d750bfe0318ed4828b051431a82fe96db018448e442f833610ba5aace1312392d260b381190012029a481c4c503cd135e26b820284b7096c12b82651205205e40b88a6945f133426084ec926f28bc6478937169128be5178937041e2d52517cb830422330a49bc21d042e31a20b9c1731659248e0498a2e8317062c46d400b80b6002a490c21d1699247626b82048e1f1c3c25c84bb1a15246e37189178aa615a247ec91711fa2d8248bc8fd066e2d8a47ec33f068a340247cccad16ba084463748f7969a2d041078b5c8a7f0d241a18b60825f14fc291812f109b133425e84ec84b7248412d88fc902f22dc12f889a8f7b3d6c38280f10e7a23123d0cf2511291e765b48d050676343a3ccc24911811e5e5b483451a091d560eb88f8825f04bc29f467d811e3b9a29fc5dd0baa3cb2239cce719d20cec5ae429996da34220dcc81703710a5e0e881e3005106e67cc8ef8831738f44354151837206d439f412f82a2) (q (ReplayFast.packedGroup 6 0xc7c18c8d790aa612e46a185670dfa193413481da95171a344af4a858976292a134c2191a09098638e878304d209843bc876e94eb00c453a4a7f89e629d625a894903b925a618c831b1725241e2ed85d10b151f0626589068e2f10d421e84370e2d1de63bc8dff0ee91d6629b89688e9b1d343e08758944704bc71047798eea1c7452d87790952125c252849f061a0e9c3bf472985b624d238bc71714461ca23e0c7c10f9129ce18c831f07cd299e0c885d106151f0621c87c08e9b1d3421d843d0f711d363a884370e9929962bc8fac94b7150418d831d01ae0e7252cc19b0326060a51cc31b063a14d41ce4a298a6a0e52511c1551d41287e2ee839c943715ec15181931bf1053e0a7811d030516f66d28e9e8abb3d4c14942ff85fe16f42ae83331b4a28567cd835e941f018c33545bd9d223a7c4fa45b78b7a16dc2f64a0184ea1fe22aec2ff00c63a7c76a82530196021217fc2ff010913661d58896877713642bc8eea85ff290c031831b1c5a0eec30082ff0a9e3ca4066867f09fe19ac63486a51fca03bc0cb855b05210eee031855d019a3cd40e083ba8abb15744fa84191bfe28022aec55d141337fc79a455d80c60c6c30082ff0a9e13447948eeb019a19fc27f855c85ff14d417f455d8c0219ac634863101de3f944ec81970aba25da500c25b073e14a41d588ff04ae2cb227dc4fb09fa17b24f7c1471389279e30584ad0a020942351c36d07d915ce27d85011c410e3e351838e85db15cc0968deb05d9278e09989d8878b15e41e2422d848608b24ecc57908090276280809c933733041218cd4839b0acc4cd81cc813b2afc11c809d04a5274e070803701223b9a4e2c0cb04a519fe066867e937f140472649b99e8201cc038881a8cb31964330826a936f13947ec49b3840e389c03282509357010c506499780c20894041498d8a6a0cb41cd4005896a083412185470009261e1218f0893071bf432681da930317642f3858a92fb1554727497788d639ea4b8c55b050525a60658e0d0c0e3b3c1bc854e92ab154c07c8ee492a7010c558494f8be6053421d816e928f181418449358c120c22490c59b1f7522fe11b809d117d0846107821116b9201e4908cac84e312d44034143828606d474340fd81fa09c235bc2570d6d249e27184e9095924967c381aa91730df47cc8384900f00dc4e9425583aa09523fecdc51caa16123fcc57b05451ece06e80a88d8f12d44a48e888d8b1ecc2f585d90d8e153c5398aa30d8a0bdc12f87eb919e0aac41746c580aa0bd417b82f905e622f446586c5052a08e411b8a930946254a3d9ca731dda1b14363c2f705f20bcc45e88b915460aac41146c580aa090c52c46c38c02153a35bc2a903d632b2341c1a908ce066423686828d53013c702464381de190a2d9c5b3143e1a2c579833f1012260a341c0ef1005190e2a788028017072c00545b38d06190c2d98add06d62c04236868b15e60e241bb8b1f150a151c470468b88d611b422f46838b662b7432183771c0d190e3218ef715b9190e236864313063ca45798683136e2c040d4819907121a2c07786a88d6b0eac47046a988da1faa345c0e115091a0e4db8037147a0da45328b1f096a373c047846708da192c32386230dce02a46ed80db0a8a200a340c22515d9190e4db8b2309721a045808683147a29943218f428d032c8c25c89b70d021a0e10d8a848d03024401b81dd0c96188c054864381ba2a122d9c46d066e0d145798f291305167625c8b25122d15f62a983bc88f310f40d985b288cb064c6fb445f89a20cba1e6c1c1060d0f1e225835d838611e2192c3571d35019e2688eea80571674192802b1f221674192802b00ce174c2218ead032611e2033c59d00560c94232846300ce110c23b84790c0e070c49383af0ff9019e0158e61064900ae192859d00561194231845f00ce24943d387a9078e111c1e085810b320f34256835d08550f1e2ce845f08ca019c1e38463124a3ae419243cd879a15f21e3c45f08ca019c23189250b3a13441e386430afb15f47d7464388be119403387a90f4e118c49283250056166425683c706ba190a1e3c3c10649019e340832507820c941ab806708c6117c34140678056134419a8067078d1a0619283570d010f1e1e38db68d030c9422386808bfb17542c5444d8bfa1132192c68b0b3a112c192468b88be11844744683872a3f1429a8807075e24ea340c42b085a177474c443382ba10ca2cec41708c6117c20d88e2878f118c22f87b308ca249423089350f6a177475e83c70c8516662cc859d095919fe29a8db68aaf17ec7cb44af896e3c3a22ec0cd07350fee267857d09590efe02580bc869f010c73a43258c0611da0efc6b50df500ae192802b0aad041607b82951b8100ae25e802b15c20414565833d15b2077c322864b0c8e1a3435586e7069e2b3c1df89ab07f60ebc28985ab0d510fee232845f07f50efe232845f077e0fee34083b2877f038453a41df897a2b842608a010cfe27641f08adb03be0f5c56a41df88c2118c2a981df0d8a0eda0efc46108be1a0a082c02b098228040828ad503be276436189b90d6d077e015810515aa12f457084c1140212bc22e896900620efc4d5868b00da28e410881df0aa6118423183fa8d530dbc56d43bf8062154c230846301be373c322864b0d5e188c1df80090151) (ReplayFast.packedGroup 6 0x3d52328c00b1d7d18fe0058fc88c7b002c75e411f8016047a309c00b1aed182e0058ee88193002c064418980160622301c00b0c1517d60058e8c8be7002c71d45cf80161c022e6c00b1c1516d60058dfc8b4f002c6d4458d80161cba014c00b005112b600584ac8adf16ac289456d8dfe16ac31086250dc61bb42b4848d0de114ce4b389950df114be0db87570f7e10e43e34145836a05121ffc3ff1c5112ae75a820b18d112a60eb84a583a60a7a230c1b308c1127e16b894e8423083410844498b2a112201fc03f0ca10ec62ba83b0861f180c18743c5882e0f1224cc0d51319125e01b85cc88ef111c7ba44658016090412a8e4888c700d45a444618be216d2219c4ab1d49102601b867c876312747d843a98aea3b021d3c02318c231bc10b8b40874b03346db431f83ae074414641b7863e10f40db431f8e9610dc3a741b788761eda0a8c1510f3606dc39b431d83ae074c4b4431b83a6004c4bd407380e61d72178c499094213b212ac76d03a6075436c876d04aa0fdc178831b0e5a0e9c3d542f18eda0fdc17887c306370bc43b68255063a0c6c395431d85e21db412a83b107521e9a18dc3a50e490c663f687c282df05bc3a987cb129e1eea0b7c5f506321d5c3df814d02dd0c663a2894f0ef50c3e225841b08ed095606b854104a90bc63b6855f03a6075412681950baa169a00ec01d05d10bb6150829f0ba611920aec1d703a20a4200ec15d003909a626982251c6509862838b10848f105c7da4081808e0202094cb93068604a20fac00b0b36167c7f2412986920cf45c7401d83ae07542d082cc8017002c39d82690952125c252849f08361dfa005c3ab05e2002a00ac34505d9002e094801d002a020c005831906362ddc19b8b7882530cfc005831906360d1469f4071844a13b2005c73504c2125c24f84ed04c204a4123800b0c061d647988e470eea07d4038426184c20bc6275878284c3002c0948247038637ec0058dff0eea04a4532831906360e843c4825f11f9091e12383ab08c5091e0058dff0eea091c15787c509d61da2123c31b00161dd415782470ed61c4c1cf8738848f13ac18d831d073e3f143d641f59eb62b2a094c12903ea12942548497093e1dfc1d5878283eb005400e84eb010504a600580bf8386106c08d407185560abc3b240278c0a0c241428a1a80470844403400b803a125c24f801500fe002c0118e470ec20abc156877509da0c6418d86011bee064c56587210f0a096447e40238016296c3bc82fb055e1ce41d18718801702fc005877905561dc401181f51596068c31b400b80e2009c00e801500fe008c05f84a5047e13ac105800b04c20c6418f8b6716c22dbc5a0870f0aa62a4a005c4eb061e0c6418d831d063e088c565896903260a246fc872316b22d8c5b38b6116ca2dbc5a68b330aa612dc01e809309f2132c07c800a818317742e4407180e21c72013c71d017e1dc400e849f0412009c2548283002a01fc0388319063603045a9833716a1030618c831b052a2dcc19b8b70817f173c15587710af602fc2e782af05d60c7c18e84330636280413a86e10252066c0d189690ec207d412382450be610241ce80c105e11026500819b04ea008c252871685e31cec3d287a90a661d22123c57b0b9e0abc05f87611f7a0c7c18e8433048e0e7c3dc42478af61b842f9827512d207d40f48a01033604a418f831d08660c6c2048461036a0bac158865d0f6a1e2c38a87c90a5e163406087510e9a053416b86130c7a18fc17887070d7e197c2b6856f0e12091c36040c180461294060465d8af61b842f98a0102520bac39d853304ea25a40fa8a010336008c252823b058a0b743a342458af63ef2060c2dd0181030e175814d0ce9030611d82c4817f173c15782ab017e296c06080c30f221d9c0fa827512d1030606085cf05561dc2115c59705be115418240c18b9e0aac15780bf002a280413a896903ea1c645068f5a817f2b3c2bd80bf0dc208aa05fc0bf0046129418d831d0182030c3c48a0104ea1c9a115cacf017e09141158a390cba031427587668cbb13ac3b1422b959e02fc01184a506360c7411586d30e3e280413a865d0e4f066c1ce87178bba3992369cacf0af6299432e8fbd0f1519762bd80c51f7a1ea2122c0230f1e1cc40628a0104ea1ebc0cd865d12d108ae5678023048a08ac3c68a0104ea03140cd89690f5a197653385dd0f320b32122c57b017e0bec39d831b063a1c8c38f87171c7203141678727143e1b4a115cacf0ede031412f852b063e0c74219873b140209d40cd896903d229943d284371c8a38e436782cf0cba0b141158244959f1e1406080c50e4229943c84acb8af60a922e7c77505b6251a178c2f10b9d2b1e2ed85c8956304bc2a74a73825e2712533c31b063a2ac23d8c6af0dea245a231c4a9092e129424f877e88c3118c23087b094cb0c6c18e8fc48e830b1453382c68b9f14bc2e7473b8e76102c53945f38bee17cc3e4473b8e8210343a08a650e752ac6066839c8e83112c53287410f6929962058a648e7712a424b84a5093e104c39d474188221d02551caa30432084c6324aa398f2083c6594a9f89763dba549ced71edd25a62bd82a09237246c3744269952609a41138968952725a400a8e3c84d309a44b4801d002a0c6c041820b15262a1464c4a93866e09a618c8c931af6))) (q (ReplayFast.packedGroup 6 0xdac4e78e0f132514ce139855301fa25cc51e853312b50c9e09e8aa9147a0dac52a8e0f134907ce55b81f313e10c2e0d280fd0e72024c1f18735056216ac55b813d13e10ac64f5813d1565069639c80930bae177c21a85c504e606641f183d508ce0684234846d102a060405d836b056206942d589430ffd0ac6233846d108a0e7c42942738e72024c1f180fd07aa1a2c21a85df0bae11ac2368aeb13ca2ab44bc813d04e60ac42e2884506522122158c73901260f8c1ea89e5155a03f44bc813d033210d40d481a106ee06044da80eb02ce037c3e642738e72024c1f183d513ca2ab407e8979027a2c540cc843508ce068423485a50b56205477d8b0e81fb1ce404983d504e603f44048a1681fb09cc07e82b103be0c2a139c73901260c9c4cb83d507c61a2c1398aa715f2277c5758a3f007603f4107859c84e7024c193899704e6189c33380fd0bca0ac2333c03b0e72024c1ea8aad162a291458784b9041e16ac0ee86490dc615aa313c27300761ce40498327132e0f541f1843508ce06640d0846d0a1a0ddc1b482b103022ab458a8a45136a2bec25c820f02ce02441c481dd10ee192c1d68623014d09ce39c8093064e265c1ea83e313ca09cc38f45e583be024c2eb85df086a14342e285e5160e29ac1b584f51cba27022f2c0f908ce11b42a9884b0df21bd4357857d062e10e439341df8e72024c2eb85df086a14342e283e30d1611ac234846d083e24b449c832915f2277c2a9897f03be1be2185c5d70bbe10d4158850d0b8a03f4404873901260f8c3458435033206845058a1106d60604391872e856303f404982b106d20c2c2f28497883e024c0cc83770352119c234846d01de1ffa139c0fd0616024c39c83e304e50c2e049836906ee1ce41f1868b0616277c4f8899313c212e41c4841f0122245c6da8350861710d40d0873901260f8c0cc837703020da4345830b02ce212c57c8875160d0c2e4e089af0aa612e43d8897e856303f439c809307c62ca44f585531012289425c884b122e059c37a89bb0d5e0dac4bf8b0281fb024c07e82b10b56125c1bb830a892f0ac42d580fd0e72024c1f1868b086a06640d08181092e17944048a0b0e4621d22f2c8091421125e04983690617202451242b1856203f607e873901260f8c1bb836b034a154c2d589eb1606386c4bf41a581260dac345846708d211b457c8b07083e0e243ff892b017610f443a40fd88ce11b407e84eb1bb2200a07ecdd90109024e39c80930c4e199c57483d715ae154c3a684350bbe175c234846d0616280c25c85670dea1bf437b80f30c9a1b9c07e82870b922aec2d784970e4a26b4571837115a2107c1c4892c81fb2a940d285e505462a541348ab901f9189e39c80930cce2ba41eb8ad70aa62a944b5830b140600c425c821d1dbd0c2e04981250cce2ba455284350bbe06942eb8467033206842f284690c4e0a2414582a514762a5418585c915760b2414a85af102e244c21c886e8e9f00c410e859c8ccf0cdc3a64627809e088c70240938e9a0cdc04942b1901228aa139c809138d07ce09e898e839f155425b8964812706942f2843507d6213c151874d062611a42368aa513b62ba454a81cf01ee15543a781f312d6016409e8273022e0ac4313862d0c1a1bec04486f915c63e645688091012626b44df8a5c83e703dc552874d04d228ec265805b052a37043338dab03e6084c53b474f93b600cc01d8809140500ce3a7803d006625423a7c9db005e25aa3a6c68b0e9a282c566843515f212dc3a783eb13be213c6e6897d152d1d3e25b87390d160f5c575874f1bba1a1c371828b122e16bc55e474f8d1600cc404896e8e9b1a2c56684bb14961a2c5538435034a11ac2f284690416083c10e8a3f12de09a403082a31c5a284a3a4c29501f91d1e233846d10051d1605d8f1e8e77086c53a47398bae17942c54737886a177c2eb8f968e6b263c2d589888e63134c276472f88d611b443d887c8e4b16c46dc85150e491cb601b8ed88e570d54004857c8e4b2b4451e8a5c8e3f1c7c4f583e3067a2c6238fc3130392175c2ef84350b8a11ac234846d096a1c7c1f183d513e2272c4f285ab0996154c3928fe112711c964f2841f13c228f439789ce8e3f175c2ef84350b8a1c94189846908da16ac3958a4713d2132c1ee8b0b0aa61cb47f0871f147a2984397c4f51ba91cb6233846b08da24f41cf89288e57119c235872b127a104c424472b88ce11b42068727865224c2392c33d163901f62aa807c8e4726644e3472192620e8c406471f95fe107c58545fd8bc617f238ec83910220b4c409471b8a361484256456988d204bc2fc85950b8a17b4191c51d0a4a1afa18dc3c31eed07362aa84b10b5a13d42b486f50cae03cc0e64259827a255203ec4b70b562904191407386361c6c105807304aa0c6c38d82590026082c00d81d103a601f447b431b8eba006c0e8831a8e3312f42934717837602ec22b86c103011c56050850904751c3e06a80288e0f39541cc83328103018c04046598cb23c22380c443082a11ec0c98eac80e3134c03844d589aa3e12005c00b13cd1bfe0058ea28de3002c4db46e18016254a36cc00b124d1666005859887f7002c1fd46d380163cb2360c00b1d011afe0058fd88cfb002c7f2467580161d5232fc00b1c5d07f600581fc852f002c14b465d8016) (q (ReplayFast.packedGroup 6 0x1904659833d196119061f1831507c60f741058641067a31cc6868d150972154c2b386f50dfa03cc326874903ba338401b81d702062f3c05980288c8331e468f8d190972150e2a9854283e3302c0f88c228a87260c2b341f183e20f5419e8c2883e32fd461684b90626132c02d81cb13a2082c25f83e9184e154c27184eb0b12159c37a82910c9e1b6c0eb81f109de0904256854307a50c5e348868f0c9a1acc18b46278af23eba18bc3170beb000c0ee446799d232b467981cb099633d43418cf0862b33bc19e8ce884cb018412dc30f09d6200a030c061010908ae6238c1118b2313462d8c510996072c18a40619e523aec02f824700ba018419480190036005c25f80db023e2024233837706ea0dac073825b06ba09941ee86f71bf217d432184ed1a1216dc26486930c4e0c9c1158acb120e10ac3208cb5041e33c22facd0f1966132c2fa46f79d76006c02e8061065212fc6fc86431e6909967948ebb00c20174194805f048e2024233837704b60dd41ae8dff04ca3cd4300863b8a9e178c2c542659852302c6118bf5183e083c132425b88ce0ddc75d80db1e52017c123805d00c20ca41f1863b1a120c3c2c485b71e622b2c12d8c230dee307a31dc80900c23ca42c4854f028e302c6118bf51ca6307a233c8091d76006c08f805f00ba018400c80ef032e070431d83e30b120a441498acb08ce068433e83d304fa125e09782e888cf12fc2768d0908ce0aec24b463b9d76017403083291e52017c1238e0d01de070400d872b0e6e3cd439a83e507ba18ea39bc4bf0c851cd619e8c22834314c40d0472f9d5e08ec460849b0d8613b2395cebb00ba018470688091f422a8c393ccef19160834660463b867a2f3c6868d111a2a154c238872d18e60a2414f863a8c8718042c585e303421afa31dc63b0c850ca66dd8d0904a5099613288b30826207a132c40d065222b212dc52904b6095c132839f11fd1c9616b871f8e3e24cc1d589308e472fbc19e8be68e4331545dd8271189508ae0cf80190036005c115471f87420e7c4a246fb874221da115c22b0ad2057a0d6c851127624bc48a841103591bde2948873055e0eac7a746dd8e420eb440246b785fa242234ac4b10b56246c2b7431589e60c5425885531bca377a349c05503962a1c53d8a831512123c53e468b85ea07d40ef468399d6123c67646678aa625fa321c83d106e208435b88348c8318ec40a45f59a3a346468b8cb31a3617d468f463b8822104c480890f11661adc48f462798fe31d463e8c6118f631dc2fac1cb091f12c42798315083e154c36e848f0d361acc39545ed98060cf45fe45e9978a32340b38bf88b9b03bc1ba80b307d20424014440382ae00a21fcc4bf0696011c2e6434b8a6a3f1a0d6c32907f21a4c1a5414d8bca006c08f806100be0c84037802b08aa0f641ba844707be100c07781ad038217a4456814d074236ec45b45e9873e2294458881d1156216c2088f8d05562b2c44e414d90ba229c44d8821115a22cc45a82eb082204b40628329029a0d2c34a863a8bcb1f6c1d183ad1159177e01687b28baf36f41b8867e8b9b117478545b78b6e0eac1d087dd08ba22b22dbc8b70fbe0e7c22e88ae8b6708c40ac8e6f04a116760348065035511e62c782d508f1156e64683751905135625a81da806700cc26a44fb806613ea2acc0330b6d14ce01989248a2f00cc45f4497806625c2236c0330ab111ae0198da288d300cc39e446780663c0a1e9c0330ab506260198188821300cc0844327806617d2185c0331cf10ac6019864084e700cc2e641f38066145a080c0330201077e01985ec835700cc0d5411f8376047a057c0330ab202ba075c5470e75024e0048003015100ce0ef80eb0066024c2d9846d1e520cdc1a183e115e1077e07581df006611b4794833713bd077e075803308d611a4236833713ea2be425b8dcd039e1a1c54b86e313fe2b2457541a99d1e37320ccc061044a398a075c0930b6603ac1b985e90bae153c04985b301d60dd434140fd9bda377a075c0eb15a203f44d6803314862b341c481a908ce066423680ef14ee03847ce880081fb03f42f485d70a9e2b8c0ef854714ed077e236803314862b340758ad107122382075c0eb012616cc1b685e90352175c233819908da190a0d2c49d092a13b2075c09306de16ca019c03312c6024c2d9873907be2a94345833b154d00ce04985b304e61ce41ef83d307c200cc34580eb043e2a340ef821f14ee087c25b8259150103ae39c868b03e6024c2d983e107be00cc1e981a508d611b440f881d01d60ca44ef8aeb159a12dc4aa41f3812616cc39c83e107be09cc09e81f284e71ce44c780930b660f4c4bc855307be25ac25b83e1006625620f9c68b03bf277c19d89da834b13ac57287468343146c2a740fd81260de42d940eb931e2ba419d8af8812710d40d4846703320684234846d0e72024c1f180fd034a0ddc0c080eb0562077c0f988150e6e200a0efc2b1086a068439c809307c606640d2837703020da413980fd0d1625bc4b981df12950ac639c809307c606941b48273092e27820f9c43503421ce404983e3033206941bb818106d209cc345813d154e2aa44d281df82ce21d20d2c0fd0e72024c1f181a503be0ac44c441df84e61ce404983e301fa06940f985530616077c37c86fb0c4614cc19389e1147a) (ReplayFast.packedGroup 6 0x24e2ad80931ad503d66428d51012700ec2a38a7e80c33ca40498061187e0f8c6b4833d1aa5018604981f100c2089c1058f2901ea099c11f83e506ce30d211fcc3b1a9e0f8c11f426784ce30d45fc836b06d22ecc3388c3c84cf0f8c133838b067a35241b5836917aa19c46a8438b9aaa0dac1b48bdb0ce2359a133c1c9190903d60498061044e3ca407a8c8517f20f8c0e4c33d191503d604981f100c2082c79484b904ca03d40e483e307ca353c11fc33d1ac907265d98375187503d60498f2901ea058c0e483dd1a960cf46ae41c998720cf4619416387c60f5461b40f580c2082c0f884b904ca072404982251e5203d41f18c0d18662ecc2658377091e30f207ac061041607c425c82650126089479480f506ee2f5407dc33d17b503d620f81c901ea0cf466081631acd03d625c8d4d1aa211c42a385ab1bbe10fc36486ea812707c4030820b1e52011c07a83e307ca0f7404980fb047e099c25c83c9071a0edc2a9841f07e60e2c37a86fd0d5e19342fa83bc87e7107c1a683810712241c12d842b00f202cc09087a300510ede6ca833d1b050e366c3833d1b31099e79482671b120cf46cd426784160e341338d84871b107c1c68547096a377c37286ed0d1a19341aa800103b90e366c5833d1b3908fe07d809301ea0f741f283e303e201841058f2906ee08fc391826501c21a4424186830712186c6c28a8b1b1108fe25c8265047e2f8c19e8bea847f12e42a985670dea1bf4357864d03ba000c2be841f17da0cf45f240fb812603d41ee83e500c2082c79480fb097208fc1c685431af90e3625c836903b61924371838b8ace15ac2a98d810b56360a11fc09301f603d41ee83e507c607c40308225041608fc1c5838d06ee0cf46c6869517d10e3619e8d8e871712e41b481db0c8a193c357838b067a332466d89d4871728d420e8ec5146609044ea8cc9198e154c1f883b6847f12e42a384d5129a19242468ee081f7024c07a83dd03e20184112820b1e5208fc6c28cc51afe0dac1b48be71b16038474480050a8e191432580fb19b108fe07a83dd07c608fc133c33d1b2d08fe04980f507c607c4030822504160cf46c88ccb06d60da45f78d9d01c23a2400285470c8a192c66e80fb84ce1b1a049c0f507c601841138f290d3e3ca4030822701ea0f8c1f280fb1e52018411380f507ba024c0f8823f192e32542a98369193a151c37c89950add08fe030822701ea0f8c1ee872100c2089c07a83e3012607c419e8ca106d21734653409381ea0f741f283e303e2018411282271e52024c34f80fb06ee08fc64e8c970a8e13cc25885ab0aa61be44ca850e847f0ddc390833d194e31940e581638996123a049c0f507c601841138f2901262f2419e8bc6812703d436d83dd07ca0f8c0f88061044e3ca404980fb994a0cf464d409380561bdc64c8c9701c211c411f838d0716154c04986b10d5e1a6c37a895f0906159a049c553083e28141db857d07ea0fcc07d80930d421b2c4af843f088213dc2d481631b41024e3128092847f107c0708091047d1bde37b8721867a328a37bc091083e0cf47a38389047f0d44350869d0c4a1acc11f46db87c601841138f290d3f327c19e8ca88d2b154c396469387121a46132848302f51a3e6ef8dad1499099e35786230142024c13346718a8e3a2432acded0add17b625a84b918bd17362a3869484cf123427783bd083a0d92132c0e1006e099c341417b81c202440bd868281eb03d413243c98a8e3dc216cc30f100508fe049857c8457075c14840f581b607c4030820b045617b416c823f097217341c081db0c8a191c37386af01ea0f245df8f4318350f262a38ddb0ade306207ac1d5014228d42c6841d01ea0f242be8c5318aa194e2a3856e8b9b17b411582d9047e12e403081f1044e082c79480e50166039c28481db0c8a193c2e686418522075c31f858d020e06aa2e6c05513ba3efc4e6450981ce02cc0728079044a12fc02381d51dba16342e68f070cba06ac0838509138a10cc30145099dba2c447e0850703e508fe06d81f100c20894113820b1e5230146038bfd17e2270c2a381cb00b6132c56f8bf303aa08fc5d480e501660dac073858d17fe04242478c00847f075406d820b014a0e0432980a1146a1424120858d0c8208fa16cc5ed0456018406d81f1044a089c1058f2906ee0da43478c0517fa2ea45f88bff01221a4432a86710f82275414a824117ee090c5f9850114922fec17e816b05b11a461c4869f06a20cf420f8c0307aa3002347c4b903b61914325864f0c461a3c6228bb9181e00dc7a180a913aa305c04482411d5d1a3e25c81db0c96188c3418bab176e2ef432486e30c8a1a3432784b90712248c5d687c113aa0a545d88501048229242b585af17691a0e01b89a88bdb036c030822704163ca46048c490bda0ddc1b48bc1189e00dc1c480910152186c311868d0c960d4c24181dc8bdb01841128c131e523124265805b044e302411580db03e2082c62f8547000a307432981d5048217b40508a3514661634320c3c91d8917b6030820b03e2317c2a3822718123dc4627422b80c207c4112822704163ca41b983d906ea0f7c1b385ed0456190419e8c488c8312e42a18720845731642a3822a83e3018411282271e52011c132807903e20dcc1f2837506ce30ac5fa8baf04e230920f8c1f107c6))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc67445bb81ce16ea2fdc5fb1561183e1e9867c8c1b3ebc0d18db68beb0fcc15145e98fca0ba215ec34512c1027e04f82bc804f18147028df705b6009c00781951c7e18da11ec23d1fbe134c7f145cd873600d22a1c4bd0a85170626f868b04e60ba22dfc3d3052116ee07281010b19118e166859b08c516a6269846a8b4309d4174459f910a10f421b887e8b07092411445818dc207bc084457d8b36167c36c456f89a2101a2b6c1210051156e2cd82cc8a93350c1a28b7e82b30564174454389f6149a29dcef307d5147e2d08f4c82b30a14166815902ae0a5a284cdd71d21140e1ad8db6830306ec0c044418b76110227cc3f303bd0aee2ed82bb054513de03282068033005c00c44d58bf211a2265c4cb0f9d133e29b824104aa0be430086bf03bd132e15587d68033003400c44a792ee1604256448d8a6e090412a82f90a3e099a233c46d07d5118e2cf84ac888317040ef443f85be0fd64df80ec87e7160c2bf84ac87df3d4c711409d813a093a1e4c50109590df624a8aab06fa0b7c71143b78b7216fc0ef438d871a2e2419b8b86871b0cfc1a28d70871714ec301815304790e265958bd306762f521b0c12f1ec10d4e0cb81a701e10d4627d8527025e0c52195c0f1034e1ef2194c3df070102f608e80c8812f025c05e4317898a2aaa18ac2670a4d0a760f4805507a60a7427d84ac803300643694313882e3a420c1c19d032a060a038c4bd00e10c2e18f80cb001614dc3798705061626fa15cc195029d0ac61b58db684e30be412484d304cf1afc139423f808e39d20f8c54b063e138425e854d061612b209fc4c11f9d01862d585b119fd017602e8f92806b08fc01a81f11bfe01e4271813f10120184089804705220a4c0eb871704ce0ba415c827b04fa197406480290db20d840514267897e11542fc82478b6a171211fc061022600d40f8850901660394073836b00f204fc40480470522075c31f86750b1a041c76881ab0db21784285422b8be6153a053c30d00b7029c02d413f827e07c612d8034827f37fc1bb803500f220240308113008e2a6425f84e3027e147411586bf035b04bc139413f897e04fc25384eb0a4d04fe7868369023e0a4414982e9057209ec06480a3005103d6270871a806b20243408061022612fc75d801b0032017402f803506ee2134042811f1bfe03bc0cb80f503e6161c2c48acb027e148c34582e9052504fe50c8e4b052103d607a84cf1d86137c7894035861e04fc1ea83df006a02146ff8ebb0036047c06d84bf002e1a04794805f0032162456581ad09be153c0d0823f095a17ac309838102f6039c158827d02bd06b67e381ac827f00d40428ebb01b63ca402f8247003620243408061008e01bc19080f5099a133c38183c709be04fc55185b6835b14a42db8873055203ee1d580fa82f71664215413f827e2104423840d035905362e985e30a9d04ee083813a8233097c2a440fb873e2432053cf9d0746237a02dcfa70fe100d63408f2900b6082c75d805d065200d41bb837506d6029c1ea8467010a28242c480ad828e153a053c80900b63ca43408093067a1c9a01acf2900b6082c75d868100ba0ca400d80351012029c05680f5897e190c27640ad899e137c2c586051e6a0c52053cebb0d02006400b80610226011c1ef83d5070208fc24d849d099e0d943818ec51f2900d6794805b04163aec340805d0652005c030837306d220240498eaf014e31bc5e28c8718da00d41c480ad1589029e01d80a7041a32fc5e58cab071213e40bd40a799d62f340538ccf07123b8c056c6971245024e6428cbd041a33a202dc05b06d60da41b3880900c2044c049822b008e1a04794829101f6051c07a803b039202b43258647021e18b431186e70dfe1c5408c8bdf0ca62f7208ccf1902ce2b1466b40f5991a2f1464784b101c215b2056c03b0392192c3168623015a03d42a98ed8815b04646e58009015a2f6207dcc6f014e0c5425c8db307aa03e467640f59abe059c5ec40a799e2059c5e6405b901203ec049868100c23ca407a805b190e355c67581c90c96191c31686230dce194c6ac837717ae0384231405b80b60ddc0538c6319860f2465640a780b60ddc0e584cb029a19140e4833d014d072625c8f10829b132c0e586af067a029c0a683d51ace0f24677414d88ce0f246b086671ad5029e6478c8d1916123c1ea8c8880b70e241898113029a318c5e285e918de072c02d84cb006a024407080a70c36183c346860d06560d4407c80f707de107464489ff190105361c484b90076077432286490d1a1b8c0a6809106a612342b3414d8d5e2f7419e8bdb07aa199c5ec40f59a92321467480f513a60ddc5ea40fb81261a040308f2906e60f641ba83df029a03ec6a48c8517aa09c46a840fb83e20e2413381c901f5099e6478d611ace330c25c855307e2016c2658317065507261c489850d42193435681c8829b3ca41138ebb00ba112c0a6409390120184049836b06ce0da46488d6d19ea2f846b780e102ce12d430f423f9d76006c00b836706d20dac25f84ed0c02153c28185f31be63c34042409380c2024c1b98375192235bc5f08d5b007612d44de8e88812733d40498d5a83e30cf46aa40939e52024c6a98c910d262f82049c0611e520c841bb80f50712024c0f883d5192235bc6b18547096a1a3a0f8c33d1ad1) (ReplayFast.packedGroup 6 0x15e42c586050c021e8406180230936380c26084ed09a2101c79989b91e2e2d72061c14309a604dc163810d142a030a011c3a7081a008c59f449b8af216142c5860504d1125625e81d503fd124e26989b2890b190c1bf4447897e1cc2201c403168d109e09a8e268807087410b8c6683ff083c0ff8718867315ac2428564864b111c1924127824e15b2164cb69043a31e2163cda51ea23ed210cc34706722de2100c219168904de3fe82011caa080c09b840682f312fc454408381963e7a031c63d0729017e16382c90462100a020c4a3092900660b580851bfe0064041808501ce19ac02f804100c628346fc8acb04d2184a00cc0850106005400c866a82eb00544f78f34821705e40ba81aa820f1164083810a8763051c7108f34870b2104421839f10a10d9631e845c8033051c00c8f34846701cc78b8f23028e0274179823306290ab617b857b09f507fe35f8ec283530bdc27c41998b7a3aca041c1ff01060bfc1fc819880fb00e403e41998b3e1564041820f0352161c2c48147010a0bfc75b82ac810705ac75b8085035215642cf8199008a020c0318589041e161c51782ac855f27440e78a6c855b2a641c2837f08ba077c2138364833306a42c382ad04d202143188eb70b3e06642fd8acb025e00340218b5503761682156c5d7008a020c031861284d30ab434a41a9835205ae31a83f8815716c40b580aa841f126c24984ec835317f40d481ff9bfe02120d4c59f010a3adc31881a91e6a066413489c4835306a43528063076106a6157859f010a18c406d8eb7033209a44e283b100c63ca404180cd1d0a010c0d4820f0d2906665658a01033207fc7108a5f09d90abe677834319cd0ab615788cb055a20a22d0c2930b420a4232ec5e30aef17742b1863c8ad321e437d888083533bdc5e18c7f18d62fd401c81a9146d15662cf84bd11520fe40428c691d6e3f1c2768a9908ba15dc78985590ad222e224ac4950a4d196642a88951132118444546338c7a0e6a30fc60304a5183e37085628bf7283438145cf825e0eda2cfc0150109157e237859e8a331804345400b87ee002a246c51909190d8600a836081eb17ec07a44458abe1bfa20cc3f70b9d0b2e22284188247166c091420d859608320d9c1b30e190fe61fc80348b67033c2d943c58bf61c6a099c133078917ee00a807287ef0fdc03944db89b6077a29fc53f0f2d083e657820f18e117d61bf8365088e0e12252c4a50be9175e6738ef718dd086610c8b688b8318040eb854b0c1d16762a5854d09a618fa2b9cfb309590d061a08d3e895711b4202410b821606aa222c055042e084c4ae441980aa29bc10a8960865f1804378858a85970154107821313ed0836106805484af1b5421a86b8847b08f443882d705a2228a11ec85f10ae2162096c7050595048e13e82c6818b090c32c401584ae00547218fdb09d6048c11e40c3866613442c2832e812709e42f940158c02344c049802b002a36f4275854f111a206c44c8887111e051c0da839f018a22547678ecd08321b7c222889110aa224c09680c2802b024c2758899002a048c444401589d6024c40d84ab1a2622340da84df055615cc44a8ecf1d9a070c20c83730cf20cbc4488f3b002a34fa2b9cd13012622341cf8f8d111e396c42a44ab81261a5a253c4a703bd12a6319882888c30b54230440d804631bc5a1821518c5084629b84d68047008c108821b04322d3a106ca6f041a27ea1d8c65d0c3d0c2e2ce8204828b051467742a78d3e20a2049c6010416024c091854f0a620a9c7ad84a90d7619f2153c20b0126048c300854f0c2a31a45b680930af607ae152865f0c61048e26f84e51bfe15ec30082f70a9613ec0f580ed1eb602ec25485c1024618fa0f5c6010af60bdc27d854b09be139475b8c690cfa199c1e98abf1e8a1bcc102866b054d04362058dc50285024e3008f31041613947e7823d1c86043441488bd11960ab40f5830b195a2d3c17f8713012600d419b8cba865b1df42098732821b043412bc5230bf505165bf821b191504367d1820b047a390c25582af05f60cb412b820b047a0abc196840d0b0e13947e784ab1c8623e475b8c690e5e051420b810c828b01bc53784e50c020bec67281450b82125c21a85310a6a152c2f9803506f619a41b2423d8c02074c71386f30a6e3f6c2b98da70cce08f212bc2571d1621847c688c2865b050c20584df09ca180410581a1065a0ec47bd84130efd0cb633f87131b7a175c196836901da38b4351440d841607847e78726828710340a1882c817b0c7c05e82928cf338ac3898a0f1ccd0abe15782a9104912ae255811e89cf0b444c84143881a1044471410d8d3e0abc2738143082201d4086463390620b4c41344e789ce23c20a1c86505ae239a086cde30cf218cc11785f702861a6c086469f90620b5c407440d881a104c415469b825a05a443246978816104c76688948d2b223440d82ab11111a4e1a1833d1a7d05161178145105a04ac466430b9e7220a20a2c22f028a20b2091c54d097a390c269830a817b048c05e40a38336028c2d341818176275c0c0468f82560512340c821114e0aac44f46718cbe3cca333c6bf0d1519761a1833d1a01096601782588ca7105c197464387ca0e0231fc2f7095a0fcc1e981348c6f1c7440c462d968231cc19d8c708c3f3854682461399ce)) (q (ReplayFast.packedGroup 6 0x3dfc2fe410784e6039c05280cd020e006411380cd00f209cc073801f014a15b403d84e9004a0c6422e83bb074a006403c80cd01ce007c0128227014a15b41e785e10ac60d621e7c019003e00942dd82908633178c33a857684e70064274807900f60c6400f802504e618f413f843284e7006454c80cd01de06ec18c802509d237fc271822708ba019c1dd82730a560f3c4f1858903e60f4c2cd857385d20a32295c3a506b30d6436c4319803202fc03c807b0cd200a43be83ab0add04662c2801502320c642b982ab0b010c6618f82cf0232167c18c86d489b7082c26d4119863e0b3c12a852b0231136e18f82cf03aa19ac2c284db0e7e0eac2b944db8556136c2af45858f360eac2c2466b8f260eac2c04669803201e403d80211e0a12440338667882e17f232fcd43150a322a299c5630db1032603d80c90b1a026470641c7838e14ca042c0850219196625e82668cab051c255826288f7110c1e0870108f6176c7c746538446089c013451788b6061a074cf3301d2032c28b46438b560ce44ca8db88c77116c2e5463781962714219850487070f841f183828c6b033474f85fa8c5f23647b488ee8c3f1dcc12f856e8c0f0ddc1ba85ca8bf70264742427b803e09ec55f455b9f72236a216c42d0ab501862d780611a4916b669085ad1a4517d646888dc8baf00547c445c784be218416888ba830b116c0c2403380660cd2157c2af15110ec600a83b08b7b18bc6e1406d83a601b4014453b8a760a3a2dac3a11215156e433855a8b67051c78f82f903bd168e22d83048b4337a427b824e81b3025406c44db97b6322c66a80e10811135e10184d70b46136a2b2c4e50ac90e2e0ea838a8a0b0fdc30f424b8a0a092a1e4c1d50791167e03980150f85161603980150f3d160603980150f2915ce03980150e8515be03980150f010d4600a83508adb00942c0427183a609c21ffc3ff1db515ae26886528acb1804333438b8716230214ec1d70539157e155868e80bf09f402f455b91e223a421d886880c7018c1cb827f09350c1e18483070baa3b2a2acc0c11ec1002e7898041001514fe27f8718893b126c6db424b84963e7a09ac49d0afe04d2104c2830b66082229ecdb7072e14f419a410f8ac2043c29f40d58732395406a453f893618f46db4531883209340ce855a802300447b6450389360e6a27cc3ab0abd13d663d8a851a0d132e3488c4e892300a424d8502866334547b98b6e81af255c6f0849081a73d2c06980d70661119620c8e6908c91246265833309223d5a232c465049913660ea81f90492099a06ac397072a035448e44cb9bc20ccc20c8f1b049912ae2328250894f0eb41d587de8937034438740c18baa030224ac5d3158d119e2da85c887f7174c2ed85e3094d0cbe00b8abe857b16d42e342ad80223cba03acdd117b5009e2758027055a01d426f830d097a152c303801500e6146c333809d0c7e09a203ac027055a0c3425e854b0c0e005403986df0a46146c333809d05d2098c03a42ad804e181c275854f09ca137c156801507f6005403981a1029a15ca10cc20f04310ab618680268287050c3e8423d9efa35bc2d78d6a845720b446c82ab1199050e77f87e8804f009c300801500e625a413c867d055a13941154027804e1b1416582f309d6005415e8681075a132c3ec411b99fe33f42d58cfa80eb33945ae823d00ea050a013c32f08ce152c275801500e6009c2c38519013a098c08d4467802a18042a784eb065e0fee0a3811a865f18046fb819509d6009c2c3893505b60b947eb832f002a01cc233854b09f619f424a86a907f51256275832f0929119e00a854f1b7a14c423384951c0a003c2fa44958a8a008c06144679c06008c2f2440d882e119c753440796d6344419d8d0687f7119c1b68db700b50e9e1a28b5c853f13d434240a385420a7c1f981a309fe028a1a0c3d3051d0cbe20584eb004d0c463038f8a859315bc25683fb095508ce25a89491ba508666a68b7f0676350a107c21906822dda100c4b50caa07720ffcef908bd050e38e8637107e0b4441d410d804e050c086820f089a1c6208dc9b904d22d72086c01500e6009c3038143097a137c426830d023626e40ca810d04a2098c5ae8269055a18fa0a2c04f1205050e01381431c2e12fc0a284ed09a6008c44b83c7075e1f520a2c0270c0e18ea0a1c143028905b6673834719dd0516013830d078e3c5c29f4143804e181c2a781470a7d04de29a80150d323a52086c501065d030e3ad88950ebe215444c888b02da06ca013c10d097a030c09b84950bfa050c0138e211e6a33bc134831d03fd009e09b8026828704dc061810d0bfa241c24a84bd0a1a37fc7eb82e50c0a251c789846905b6124c32c8233028904de4c0810d097a00542a5854d00e6137c197805b094613fc27d8db700c615e478e410d818608040a18dff021a385c26084ed09a613440ba879c821b030c09b82010219050e1008027818626e45b48f231e2e009c7eb82e5026e215444c8895028619bc0d942018186151400a807313722e841008e171c062e4459784b3065e13bc28886eb058f1a2418842018186005409b8895075a1f52013cf231e2e009c4a3414599de2da410b8cb28287051c78b8fd705ca251c6fc885511320b6c0ca888b1d06094209bc1450402051410f82c8821b136444a40c38286) (q (ReplayFast.packedGroup 6 0x2a746958ce3079a051c17e8829138a050c6698261000e2dd40f981411a65051604f8d37028a20245ba8ce302a7151c4314145813e0514147815305c628c4701865306ea338c23f80ad1bde18240ac4153828a0a3c6178545013e34dc16e81531a620dac7118d2d19a600f414f4153828a0a3c275834d02fa027c70b837a828b0494145893505163a5c05e804b012e0b1415681450caa338a0a2c09f1a6e0a2c695865306ea181c69a85b102a60b4446e41439a5634a467183cd1315027e04f8174814739d4697409f813e2f441a283771a59027e67181450286028c04f8d2902b634ac17e816701ba2dd4110804f128e3c7a0b3c7e90e820b947eb87e682b705140b38d28828b202438541439a52387c0a28b75185e04f440d821f19c5028e04f80a5098a07440a1815b008a387c11080a282b7338c0b980151a522dd406e87e905fa34ac0ad82ee82e7050c00a8d2919c624d417682ef1c6a056c5ba4143802a34a40a18ce3126a059e177817502b703747774143802a027c671814309d6098a0a1cce3028e34a41278e4116ea03740a1409f813e056c044816719c600542a2820b02e605d64048b7482e734a401680dd01521874330826d05fa34ac77782ee82cf1314555817305de0b9c2e180bd02ce34d20b9c4c515561154262809f0a02074454e855909c60c520adceaf013e088c027409f8a0213144818145001e0a3c7578abf057e027c4f984cf0a4d055e1a28d2c810302041fc41538a1a16c42e588d482a305d4131412b828e04ac7918f17029e09440ca8df8825704ac0a7c5010e3104ae00c80ed1ca20d4c3828f130762053c011812a829f051c1d88e2103820c2a095c14706e20de41d281c502e504460488e711cfa39da083c31f0bf2138c27482bc81f703ec2e241039dc639f428a40cf800e01141138ec680bf3a7c462405389d63c7a027c04f013a131408385dd0baa3c9c027809d0a5a014c14284c50a6e28bc12680cf07ee180c0f1843280a713141fb804f013a180c08385370082178c2ee82850ac6014c1ea85fc80a7170c1be404f898a017c0228053009e0a1416f8027062e14c2027c05f009e0a3c02f8053008a009c02784c5020609f420c8aab05860c12081c28f04fa106422a8aaa80bf131402f85d50bba056c083405f898a1194481844504a6055c13d81a313e60c5c02f828b0222040c1e583c482071114262846504f6055c48189f309c20c5a02fc4c508ca1404222815713e607c418b4041898a0fdc728804b0082040c4df85010132165c16f805f14e60efc1bc838b0255017e0fb81f900be12b2020c04b1ca213141fb81071dfa010400a83bf06f204ac0fb81f90d8200a41e2811d04fe054c4df825103460f2c088412b813a111412982dd057101062628e5100822aac1118418820f14dc7b0410394460de4728810301820b9c1df82231e6d040e0258efd04a212ac1df819505ce053a063c0fb09a902f606380bd10d103ee2c885930db1039600c810c818f106c063831110d5031e1d783c70fa502f647683ad002a1f4a046c01901d9019e00c80f0800f006403c8225000e00d404686311596019a046c0cd06d614f433383a480cf02f400c8dff017e01ec2748007006a033403c822700de3c343188067011a0cb426d4067806a396420b83e300ce3c9414881d70c6502f600c807b09d2001c01a80cd044a01e411381d50c6a18c4046841707c6019c3198f051e49023604680670bfa0e6a046c133078618f4248402b84e6097c70e400b828e0c52003c01909d2138c05f8225044e00540838f2901ca0c6400580bd070a0064309825f0a8e001c5e9833717a9001e0038039006e320a003c007190a0cdc6414007836a0bac015820b002a036c20481d90c8a192c32786230d0602a40038089011a022c08182cf060219ec0c7812b03da32fc6618cab1c6e0db41be40bd817e041c6ff80150a51002e00c8227044a02fc08380e509d237fc00a800b017a14a2005c01900f201ec00a83f70196271479086030bc6177409781510142002c1bf40bd817e041c00a836f070a0c640378019044e089405f81071e5203943188acb15323c342748dff09c6005434980bd018e0b3c2ad818b063e040c0978267046a3892063c5f70ae204ac07d40bd95323c340dd80ef018e02f416782570eee0474193436f8632041c7948dff017e005431786128633006411280bf020e03943188acb1bfe057a160c01511b609ce00a87ea82bf00541c28529055603ec00a8385055616d4488415180523c9413f860e82330e7c35a401d803a0c7a072c107003202fc113801900f202cc0728777024d039607380e5014a07bc3204103863e0a4c14681030b19041e08385eb1302117420b8066820f0eec00c8273019a01e4083836f082e14f2083c2731cb60eec20580bf003237fc083807b00f2138c07383190052054411283cf12d2089c105806f1faa057c1d2837b0bba1434215811882bf396c205831f063203341ab837107fe11740f983fd03560b040af43ff863e0b3c0a38e1909ea2054335855f0b090eee00c8dff09c609cc08383cf00f601e4073831900520c7c06680bf044e082c2fe890708ba0e9403383bb0b1617e42028fc307fe0dbc08584290a5e13d612a861f09e910160ea840503360b3405d82e9063d0f3e07380a503ae11642c683198d32) (ReplayFast.packedGroup 6 0x1404292871880cf023403c81c30306032c17c81d51556130c6fa866500ce032423a810902020faa046c45100f3053c2928183029e01e402081d505f2032c04c8377011a039c1bc81c1034a04620e0c1d50a021afc4df859703060be412483b70609039e2808229097a09c2046c01901ce16342dd837902120faa03cc18300f208c41af809e80f3060c0a78525011a0754076858d157e01e403d82f90a02136408c82810c6d06d600380ec8307001c0a6ceb101d904660658504818b18f41d240ab9f023d7a04fc0ab1ef2027a055c0150231027e00a88ee80bf115c0c1404b9d3e1374759404585221574779400b8982027a004c1c5008a2cf40f18045167a12fc02589ed187e017c0558c4909a215ac276800906d60e441b48bc103e6317c06f800b03a2088c2be8c13185a3a7c2a38a330189002e0228b3d00120dac5e080df06d227b425f8589015631242b5839109a230fc02f8c090bda3d0c60e85bf1c6d002625f80ab1892012c26884ed008a05341148009009612fc2c485870156312426889ed03a20ca461684fb00150026627814d182612fc0558c490ad60e641c384d106ee0dd462f8c5d07aa105c2798c571db607fc20f8a4d003618f429c86a10d3a154432d86b3077a00245888c2d045a30720a6c0ab06263122055c045067e2cf202fc045167a12fc025820b042e1cc4609404b808a2cf402583451885012e0228b3d185a012c5e080dd005a070462f854500be302410d85ed1142192c32386230cc609ac120873b1e8602a42778c1d011208ea02fc045167a30b40258bc101ba00b40e08c5f036a13440a6805f18ba0d9c1ec83df189e3f341c38faf08bd017e0da8045167a012c5e081c1086a0e040558e0f183a385c38a822300bd02ae0228b3d185a070462f81b500962f0406e85450156071c62084350702186c35781e503ce11c462d83d518ae267417741e7836a012c0228b3d185a2f0406e85450c3a1a9c1d98387069215ac62d41e58382317c2a28c2d0c4a1bb4289861d0d4e011459e804b1782037420e843707660e1c1998a35182603160628c1c836b011459e833f1891012e0228b3d00960dd40da83d503c70d2462d41b5838211fc62e8c2d008a2cf407181b5189e005462b842b083e1fba025c1e318121304025865303cd078e0228b3d185a086c0e085ed0062077432386e718be15140da8ddf189d06d60da836b1885070661681c1008a2cf40e3c21f187d07060e08bc106ee07160da8c42838300542758c2d01c21f520dac345008a2cf2040c1f3021901160da8c09044e020462180451c2607020dacc2d036a020462182ff03830cdc62441b5844a02046218c2d1826120401f4081800e00d404083870416089c1128c09185a3a7c60981c118be17b40da81da83830ddc1b484cb178106d632386e7185a302425a8547000a377c60e8715189d04de1d687f48237068c15184f68137049404d81370836016a04dc1251d2a026c20d8417012a28c429e8802812f0494024817d0236105c20d8e95012a28c404b828905161aa42c38223128e0a840e3412989d6162427184670285046e0928a31009201fc09281b51d2a026c1568049012e046c22583e7120e3b041d484310af20f4208dc125038206d4329811b024a0a2c0e081e514620ab40398049038a15642488128838b06d408d81251d2a026c1bd4129824a06d45188e290251046e0928289038207940da8e9507b6046a0e0c7110219046e0398e010382088c08d88028383197434c41b58512049474a809b06ee385c26383dd00e60b8c0da411b9012009a030c11b00c216b20dac5fd120e142c35f8532831f1b141068a8482fb05f41f0898082fb02940be81b51066063c54286c4836b06d476e80a502fa116402a85e105ea176417c828b0b9207045378ab51542294c54785af04860acc47d41c19dba015417a82f703822a245368a4f14e20a5415985af1209070676e805505ee0bcc0e082951346090c5348a570b5e1ada0e0ca9115a629420dacedd14c62a0c1458aaf15a62b020c7c20b00320b2a0bec3e3130105d6051854e82e70064013416780aa07a400c83e3004d056e11e8d3d1a7216ac69d403d807a18aa0abc5eb0baa178c2a5854281a7034c7594145872a092c1cb41438b12161c2a141418b8e062a09dc13b052103d613c813481470c440a18141130215342a584bd002a01cc07a851b08da05141fd80a3080105160a0854b028613840ff8a29002a016a0a1c4bd028226042a5854d002a01cc27084ff095a11b41b4836d07cd050600a808481af3f741978492814713440ff860d0591027e1118730808704e406b401180222dd40ab801116ea027c1f183491a65004604f80070086028c69683e3006a17f473a80730086004428140a3813e001c02183370145027e04f829081fb12d407e803e81d3089400c409f813e03a470b8d2c81d3050469780e906762dd20a0c0e9013e050470b8027098222a20a0c09f0a123692074c019013f13ac671809f028a34a40a3880904462dd465c815b138a03a414783cd0286175c66981410e2a0e0c69940e996ea05146948a9d05de04f42eb882303820b6c12180e919a5056e0a28bd110122dd406e809f090e34da0a2c14502b3088c701414582b20bbc0a28d2919c6051c4e2815b027a05d20adcdff0bad056665c81451a52)))) (q (q (ReplayFast.packedGroup 6 0x124c7f180810a323aa2049c4eb002a064c2728601024a0064032802709a601cc3fc82770d7617cc234859908ae0422032c12509d6006408685870c0236fc03284eb01260dd40f882688127019427580191c2e008c30080151cda024c0f38dbd0bc9024e03284eb0c0236fc4058acb04d1019626f860109d6010403280930406084430a85a11fc6028c1b983e3031e0afc0c340938c0215ec04980b587c6162a049c57b0c0212fc275801500e6024c30084eb1c2e065a049cfdb0a9e024c0e340658c0213ac00a807303ce0dd40268fdb0a9e36f415a80b500ca389c0a385a70dba042c03041f3901204320cbc0a30b0e0a440cb81c083e30a940f7c457101507b608d8de8823b047423940d989d60062032c06501b100ce2ed8579006501ae00a80730be614d4714806b063507167488228823b18b414c840706623bdc2d58d030e9e2d8207dc01500e617ca020c45b024a0104173829280833f9c092804105ce0712020c2e7024a03ec020853b1cfe0b84758818681f73f9c262812503da0b9c24a8a590a3a07f2060c5f901f5010622d82e71fce030402087fa818307b422d82e7018212547498293051a0474725830480ab01541d683af11dd078e28e84d103c507b609281ed05ce145a0f6c12505ce0a4c728863a81df187c12a403d807a03ba0f4ce5b013d079e300801500e613ac26f80a30a960ddc2c38519032e26fc0e08173023609440e3417589620022087c10f0ba617440ba41e5843607720a8c3b50845032e06589c502a20932057cc871912107c646401f803e02ba0a1c01f028504a600f812883c7007c32c4033803e00ca0efc01f0615073600f84d68213007c08441c9803e0d02085c01f021506b600f81ac8383007c2e041ab803e173a0d3c01f0881067e00f85a8833b007c1a84197803e13ea0c7c01f03e5061600f846a8307007c1e9417f803e077a0bec01f035505d675683c1085d059e25387dd075e22da0b2c0bd09ce17d20aac15503062cca0aac21f04262cc2040c01f010105460038582828b105c2bc8eac828317e4088c5791f6d04162bc8fbc809738dc025871482070cd4250802881f33acc38a8144811f3a44099806c80fb0e1c34840559eca1fca029c535019228a201ec0cd013d00e60668015017e02aa00fc01f034e065c01e803901de17ac158809e807b007c2ec8197139100e601c803d00aa07a4114801f0bd6069c11f85cc807b007c0a78039007a069c0cb82f905e603c40294039807200f65378a89003e17642f3858b07c6274401e814f07be0f544ae8a8314fa00bc09e8259038212c420f8a8706d229ea01eca89003e179c2ec858b07c6274402a89f7041a12e40e486450c9203cc3718ac914fa3bd40828a6c807301540f482f905e6054200fc01f033a001c1a9401f807200f4362805505ea0bdc17c8a71149e28cc53d8e6b1dba08e411b8a87133e128c00f828314da01f414a8a6e80fb0bd417b82f31192232c16882d3022100e601e803900fa023c53889d114de178417a82f31012257409e8ef10952220c2d180bc811f03e403ec039007a01540f48197033e0be417981ef014a05fc05e816502a22a640294039807200f436282f505e605f403e820d020629c44fb899f150e059c25d8a9f1e86023c32586231cee05841d7818a820705f402a82f5032e067c17c82f3048622ec45e810305a20b4c05e8185118d040e0be82f905e62b0c54c81671e3d01f601e807d02fa079203ec28900aa0bd417b8a7114da0acc0a08a6e807300f403e817d00720a240f28a71151207345364039807a01f40be86c500aa0bd417c820d031e090c45d803908b2269c15989a080730bd417c8055048622ec17988bd096600e40aa817513fa0b4c081418f8d8a27dc0aa899e80fb00f43628197033e01f40f780a502fe02f40ba816582ca27420bac05505ea0be41798243130e22f445d865705a2191401f89fc80fb00f403e89d114e229bc0ba8a6d1dea116453e85ff151105d6538805505ea0bdc1598141852a232203ec03d03ca015412182f505ee0be4179818f002a22f42eb874500560504550403d80fa00f40ba81e283cb2a640c741e383de029454c819d80aa07a417c82f300a605420c7c05503d20be417981510ca63c7a0bac03d01f301540f485e10bb2179c17c82f302a2202432983530b6500f603e89d102ea1b1417a82f31dea29f454480f9096e373434386e3007a245c0b085a505d105d615786c480fb05f403e8a990d8a0d1419b895d069e29e20aac4bb00720774163864a80fb0a2c0ba81670d8a0554143818f1066289c4fc807d1441059e2758167014505d617b82f302fa2a6417c825d050e063c02a89f9052a27ea0aac17d15320a1c02a85eb0bb20bdc17c82f3031e27e450e89fb052a09741f08174815f06740aa80ae838f134c213413583a617cc29b8135042101fe003807e838b0ddc0c341c181f216f20c4c4b10c8505960b28a708307085c605414f844e05aa046c31d011905362bf8fd2823305f40c4410f882a11ea068c0d106c5019e00a8066821310341f6410183a6167200bc0170411018e0eb806281cf075c08740c989a207fa04cc357074902362bd8650810700542f24079883611340a74067800e01e40a6850100ce043404180f1032202345558a7303f20f2449083f4811b01e421f8aaa80f3) (q (ReplayFast.packedGroup 6 0x25c24d805f05590006026836b00ca00241ba83770b96018401c830707320e1c0e88001097e0174187806300a60ce431e8fc10dea048c346808102ca23c408f8136810333e44918cd0807300e400a84eb11620e8c3f04065850a385c275805d00c901de70b84eb00cb0c3c055405d809a07441b584bf00ae0166029839480af17f41ea865c80a736dc064803b8266126a01cc30f0e3d00ce2be818e8013082c70b820b02d600242238022801312fc026837506d6082c0b580330072105c2c4830f07aa0ddc0ae80090002005426f805302f6091c36e87ff015e003446b8a31010e025401d89370b56100a01dcde9040900e6105810c8067082c0b5802e8013002410e820b02d600041bb836b06ea04341f183d5006600e401d8b3b03122cda01cc4b91ba619243718ac9172e2a6c5ce4033843a2e6c59c855300763b62004c20b02d600041bb836b06ea00245c18b8116f616ac25c8f011b7200ec37480570dc60f7448b8b7c8013082c0b58009005f0f8c08640098436082c0b5802306ea0ddc25f815d06d6134c06a8447061e180400a82471ece1b72000c05d00120004017821b043a33d2017cc91043e31fa000c02f09d60004004829105260dd41bb84bf02ba000c1b5830f018200cc0c08dff05d209f406280aa806713ac00080090522000c25f836b06ea013416c806301ce0fa420b81c4805f0dac187802f01b6005468481790b6d00be0b385e50c0228a4029849900663eda008c34b07290026000800900ba00bc1bb836b06ea00e46928d9f1ade038c10f813d002218a430c807712ea01646668d8b04461c1a008c117022a03dc0b48011050a35d201cc00100120174017800306d601940058085050a385c008820b01ee00e40a98cf5196e04f4040403981b61c147ad803902fa070c045814701230e94055408b81ee33d465b829512ea01f603e8616810b0194005805d0002000c004837706ea172c03f8f5b03020f34565808519ea33fc09e82a6810b172c2a388f30582056a03fc30f00a90176001837706ea2e9c02e8b6f0a8e01945c28ba7174a002c5ab807f0b962e342d888f280ff002c1428011052a25a4467405d86ee00040018ba706d62e642798009169600ec119854716dd000e1b5805c80030f741b5805d01162e7c1bb8ba717320dd45d2812507c600040428b4a8003107c1f18ba3096a01fc000800306aa1a8434e868d0c9a1acc37281db0772377c10583f10a8a05e45ca407f896a3c046e985b10c8a01fc5c6408b86d6017409283dd07c60ddc1ba808b006202441a48d971b3a364425a8f011ba616c43228d7300ff1abc03f40919b3e364c27980eb1a45022e04583491b35022e04283491951021614580970b961c141ae842c80ff2504143801080bb013401a805d00fd020614a8ec900fb193c079848b1d5501e627580e480af02046188057176601e41b58c3480f30204618807902c630e41a4833d166a30cc003823e80f3002403c8c3b083e0ed41a68081186212fc02b8bb30aa60fa41bb8c3d09e612c42d5807d02ba05ec04285450a1e1844374408589da030420d886c80fb015c5d980811862132426980930396303203cc0811862015c1ba8bb280af015c59a807d187a0204618816b000e307c27580e1090d015e0408c3100ae0da461e8c1f0a8e037c0408c3101162fe405281b51c2e13ac3f94057983e30d404885df0c4a1bb402b8c3d0a8e13cc0ba851080af022c5fc80811862015c032c4eb1c2d015e60f80910bbe186c327865701162fe405281b501be01bc0058c0d010a015c0328c15014e01e47b2408b811612e4004408b983e086c06f802d010230c40f2833f04ca192c3238c350c461aac33186e706d230f42a38de713621444289826d0692022c27881b105ae3e34366838f0765020604083451669029e04e85230fe5027618b84eb003d020660f832101020cdc10582ff1865024e1ba836b1876123c61a407d983e01f400c820b010101f603e820b02d5020661883371866033c5428bf880fb0ddc1b48bb3186a053c01a807d17f1019650382430911007e032801f01020c3444a408180ca007c0408dff1e7d0206032830d0102024c0328897003206f4086840b0e52030a049c2e500c9020600f806580ca005479a80e50102105c06980aa8103019400c80150cca3cd2032cf1704c603bc0a3860109be3f6c24680a3031e07d427e809d06be035c0e088c500b61fe4229801903260ba40b2847d06e60e3200fc01f04160064302806500e6051c6fb81950126029c27284df1b7a148c0d087870c7e15940e68080814f082c0328f230127051c00f820b0c0a37dc0c98309033211a415d835e810b055459a82151819019600f820b003203346f8401f80ca007c30280ac8103082c0138e17004501963028f311ec5007e00f820b05ca04aa00fc015014d0036275801900ca009c269801500e602142c3808109ca13ac00c8065004e0054039800d0be609e409a400d89d600540428587012613943008125037a0064032802709a604241028e55038e098c0ef800d082e0a7400f8e05052605dc08e410989d60064032802709a613943008469021213ac00a80850b0e01cc28c860108d2049400c8065004e134c3fc811b04a2141c72681ee82130a7423f409389d60064032802709a6005403980850b0e024c040c2030422) (ReplayFast.packedGroup 6 0x1140038dff002a0044268832b038600fa022c45d07420632020c3ed00820faa021c31d018d010620b89fe807f0eac317400d8a8e00aa005c00d001500f629487250ad100ee713860101ea03ec23440339ec2149c27f80908063131450c85e8805f115424a4011802223cc172802e802300c405e802f00222394417830f11de103c2f881b3087a1b3c368866d0dde00cc16a858f029611e423082b70e1215542b389951bb500ce3028fa511a500c67eb802f861e00bc2b7811f00a900be18788ef017a00c421e8439005e23ca018c8db00222394417840f005638e401d8032802320bc01888ef1e92004401880071c1202aa018c011089e10540df4011817a06bc0a088f30062236c2ad803d119e0aac02088ef007e0042020c43d006500fe0158e5f0cf619cc24f843b0cee109405280330a1a0d343fb88ee807b050447980bd005600c446d8e5f0cf619cc09c8417028a00f2008c01111d500f66e3815111d500c62bc86051f6d00be01888ea805700ac4778245105e233c01588ef005e0414472402f805623bc18688db0556104420d8004805700ac05e8fd711b600fc3f5802b017a007c7eb81470af63a4c78f802f016e02c4046402f805602f400f8fd7028e15ec7498f1f037611bc01e402b80821fcc6ff856f028e007c02087f30052236c01f882f0056031c479857b03f6058420981b30d9e19b435e8043054600bc0d18131073e23841ce834d0e2a109447580d10a3e0a5c2b9404384de09d40a588d28083036c2378054807f11bc17d8033008202f421c88eb007e00cc17d8041017a10e447581471e3e02647ac404188de0104479843711d6010c0f48f1e808711bc01fc0291cae200a019c033082620ba019c22f0daa001401f801f028e15bc019403f85f6062c469804105a623ca01dc18b0ab60b3c46d803b033620bc1558a01119d00ee2cb88db0ade3d7449088cf0552225c083860b005900e64ba80f7052a01f2008c415002100de25e8128806b0404713402b805200aa018c43508de16542ab8031025e026405540318b2a01cc4018e9d08ee0c94708863c805f14244b4402d8bf20c8c0bf4029817e00a40a389c501da3bf400a80ab08ba02e40474029803e051c4e2807b013e0e9422e835b011d005e32e849c800b005c5bf800700e600146a1816b006a053c023820b19de322c014836906d60d9c6b38bdb1aca151c01b82011ad100a62fe8058800b33bc00b8b7f000e00146b380a300e2330400c820b044e322c01f86450c9e00a47b58f1e8053330400b8b7f04823a7c4ea8f291a99001600b8b7f03c2001411280790e6100162a38321002e2dfc660802919163f4400280fd1e5233546aa839306b63a7c7424029802e2dfc0678fca802f005c0008029005a359a014c06f00ea33bc08684eb041600a46458bdb005e0da40da8d550fe60e84348402f99de01bc08684eb028e3ea403a820b0052322c5ed81e11a8612ec19d8f431a9a078c5558cd480532f6c06f802d1ace028c0378029044633bc0da87f3009e1f8c795899b05ca0272016ccef00de043427581b502a500a65bf81e10a920cfc6a6817900d6028c3614017868a350a005c01700d2068c269800b09d6398c103829b005200b42758e05001e14dc6f4828f057e063a016c4d300d2002c27582070536005c148402980f2002e00b8069001600b40178029027500be0058017034617f40cd81930272067c128802d09a60a4c02283ef0732189a016c22303e5002e074800b09a60ff40168eb31eb6106c401402d802e064c0cd84d3030a00a614d8290802f005c01484d3135600b41fe801f08e500b600b89ab021900a64d5802e802f089400b822309a60ff41f18f3d0326068c11280f1044a134c00b83fd07c600a41c4820b11ea12e40ed86490dc6192c34484b907c60f5c2578ac91a8100a604d8017805235a40148017044a2e141a38d468053005c111820b0cbe01a407f8223044a005c0e980310052012401d84d300723f0c02185530059010e6a0834716f900b6396802d168500e6112820e8063005c11280690346064c01881190432010c7484031802e00e41128223041600c401dcb2b17a60d1c5ed4031811200c44b684b903b2192c31186890bbe37745bb40319686322c016c3471905005e01c82250446082c07f806909a6074c02883dd00520f9404480010062005c5a18bc5191a322406e802d0152154c30d86210d1a1b8c56486f90906323c4af8369190d00c66488b851f062f840188ee6802f03fc25c81db0c921b8c2b38ed30aa2154c693829b050e005a01cc2250446082c2698b5d18de00c401c816d07ba33d467684b9145a077201cc3fd07c611ca008c443021d002600c8009003e006426084ed09a2385c47e40099c2e009a001c1b5000301341b5800100120044001800701663f14047822880070024008836b0732000402684bf00e601642ee863d00ae15840a680630006255c114401186d6013425f834b00220e946db80c900e600ea004c30f00a6002401c84eb015500e6041803880a700240298d09002a0c3c2f24053899a0ddc1ba8e190baa178c25f836b009a0294275830f0b1602d420583d502ba05ec12d871f016602ec6ff8147011a15a4294815f093e3e3449583a1127d00e60bc830f05b2036c2db400180ca000403b814703a20dac02683a51b6e))) (q (ReplayFast.packedGroup 5 0x75c00080071bfe02fc2c28025003600840ea8013000a000c0af8e09019a004400a853d02060d5c22e85dd025e125c16689d7014a005c27c81b70f8d005e00082cf002a05ba006c0191bfe001405f800302be00342f185750a55003600c8dff000a02fc001815f0002008c00b800d1bc2032c1cc80a103ee049a006c001003237fc00280bf0006057c00b8287000e382406684e909c606b400682e9003e1c142314027817e005427c822a803f1c542fd8484802f001c70480191bfe000401184e909c606b4174801704fa0a4200bc01906b20312002c0bf03d2001c18e8671000200646ff8a0105d2125c02140018052000400c831f020e17e427484e3005e0672000c005000e005c00880ed068a000467b400d802a14fc0ab83a4800b0f3405f8015007a00641e68165063e15f400c84e9079a059400f8005001a0e94003804b0259007e00384a3124209f40c88dfb1e29003618f80190bba0e4429c854109d23c5413e80c4800b00641e68165063e001407c812309d20d92002c0bf079a005401e40038006003400a801f000a050c2c381aa803f007c0088ce4803f06d400682cf063e0de400c8037000900666ff8007021a005417880bf027e02ac01584bf1c1200b401382690ce21fe4500801f050e0064174401f802a02fc09f80ab000e04342c382f1005a09a40f580d506b619c43fc8277005612fc00f829301da012403688fc805b005405f80ab000e0054178802b097e007c48c4027817e005425e82f1005602aa002c0050686009a015c015034a22a41b24017802e2d7c00f84eb0055005e5af85471716004400b400b801636f2013c007000a0d245bb402380460a2c142800701da380c0ac8001041600340088007004e30841a28b32804f001c06d802716c232bc01c8cde804f009c00383450059003600a800c805b073c5ad4027800e2dbc1a28d0a801b009c6a2800d19cd009e0038011074d008e0168027004500b60168029002a009c03380070dae1c14018402d800e3eaa014c0071d69009e26281d10b720d840164023802a131401940198bf2112409782930522161c0d38040802f002c03f400f8a9e002e051851b09d6152c0c780190016385c0e080168017176c275854d0a96146c290801500e6009c01a84d3038219f428c800f01ae286c146851b0a46002c174859b002a01cc33e400b8bba176c28d8521002a01cc27581730382146400584a501ad003e0c184eb002a01cc70286a91c7e003c0e483f303520afc0f6401789860a441b483dd004601cc0288121002e0c3c02d40238522130c00a83e306d20f1c1b08090801300240114011805200540a380111bfe) (q (ReplayFast.packedGroup 2 0xc275830f1f4214dc2ee80d909ca00ec00440058c02002a001c601001d000602a80051bfe000401182cf000602fc003801102be38240dc800d03aa075c2c282910226004c20b8111028217f448385ef05d200741d282cd06060d340a4819b13ae19ec4ec80a50c7219cc1da802702e210843a54013801a) (ReplayFast.packedGroup 0 0x1878001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21512 : (runProg 6 (evenMask 217) (s21512,get4 s21512 0) p21512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h40 h76 h86 h88 h90 h92 h100 h102 h104 h106 h116 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u122 := (R u124 (R u106 (R u90 Z3007 90) 106) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z964,Z6195,Z964,Z964⟩,⟨Z2236,Z7047,Z2236,Z2236⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R Z190 u100 100),Z5187,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1280,(R Z6380 u88 88),Z1280,Z1280⟩,⟨(R u49 Z2509 49),(R Z7215 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3632⟩,⟨⟨(R u65 Z437 65),Z5495,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1629,Z6616,Z1629,Z1629⟩,⟨(R u113 Z2733 113),(R Z7522 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3861⟩,⟨⟨Z719,Z6015,Z719,Z719⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6825 u92 92),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z3061 127),Z7783,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4933 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,Z6226,Z999,Z999⟩,⟨Z2317,(R Z7085 u88 88),Z2317,Z2317⟩,Z3376⟩,⟨⟨(R u65 Z239 65),Z5247,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1389 u92 92),(R Z6450 u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2533 113),Z7267,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3670⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z5747,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1712,(R Z6699 u122 122),Z1712,Z1712⟩,⟨(R u102 Z2791 102),(R Z7562 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z4000⟩,⟨⟨(R u79 Z750 79),Z6050,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6876,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,(R u127 Z3166 127),Z4544⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5032 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z6262,Z1129,Z1129⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7127 u122 122),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3464⟩,⟨⟨(R u15 Z308 15),(R (R Z5321 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1483,Z6518,Z1483,Z1483⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z7338 u92 92),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3739⟩,⟨⟨Z585,Z5865,Z585,Z585⟩,⟨(R u36 Z1827 36),(R Z6750 u88 88),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u127 Z2852 127),(R Z7646 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4108 u76 76)⟩,⟨⟨(R u79 Z792 79),(R Z6100 u122 122),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 Z2110 106),(R Z6900 u122 122),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3219,Z4708⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5073 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1192,Z6332,Z1192,Z1192⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7174 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3546⟩,⟨⟨(R u40 Z369 40),(R (R Z5394 u22 22) u86 86),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1536,Z6563,Z1536,Z1536⟩,⟨(R u116 Z2680 116),(R Z7492 u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3773⟩,⟨⟨Z671,(R Z5982 u92 92),Z671,Z671⟩,⟨(R u102 Z1907 102),(R Z6796 u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2958 113),(R Z7676 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4192 u22 22) u86 86)⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6140,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u106 Z2175 106),(R (R Z6981 u92 92) u122 122),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u127 Z3256 127),Z4783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4894,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z6199,Z969,Z969⟩,⟨Z2241,(R Z7052 u122 122),Z2241,Z2241⟩,(R u127 Z3299 127)⟩,⟨⟨Z194,(R (R Z5195 u22 22) u86 86),Z194,Z194⟩,⟨(R u90 Z1322 90),(R (R Z6398 u88 88) u122 122),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2514 49),(R Z7232 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3639⟩,⟨⟨(R u65 Z447 65),Z5607,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1654 u88 88) u92 92),Z6655,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2745 113),(R Z7529 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3874⟩,⟨⟨Z723,Z6024,Z723,Z723⟩,⟨(R u40 Z1978 40),Z6830,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z7793 u122 122),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z6231 u122 122),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2339,(R Z7090 u88 88),Z2339,Z2339⟩,Z3413⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5267,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1399,(R Z6464 u92 92),Z1399,Z1399⟩,⟨(R u113 Z2537 113),(R Z7286 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3692⟩,⟨⟨Z512,Z5827,Z512,Z512⟩,⟨(R u36 Z1770 36),(R Z6712 u122 122),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2806,(R (R Z7577 u92 92) u122 122),Z2806,Z2806⟩,Z4032⟩,⟨⟨(R u79 Z755 79),Z6062,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z2040 40),Z6884,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3189,Z4636⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5046 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1168,Z6278,Z1168,Z1168⟩,⟨(R u102 Z2382 102),(R Z7144 u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3493⟩,⟨⟨(R u79 Z331 79),(R (R Z5340 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1496,Z6534,Z1496,Z1496⟩,⟨Z2594,Z7390,Z2594,Z2594⟩,Z3747⟩,⟨⟨Z618,Z5954,Z618,Z618⟩,⟨(R u40 (R u36 Z1836 36) 40),Z6762,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R Z2881 u52 52),(R Z7652 u92 92),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z4160⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6106,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2116 106),Z6912,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R Z3226 u122 122),Z4720⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5084 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1202,(R Z6346 u122 122),Z1202,Z1202⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7186,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3572⟩,⟨⟨(R Z400 u88 88),(R (R Z5408 u22 22) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1550 u86 86),(R Z6568 u122 122),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u124 (R u116 Z2688 116) 124),(R (R Z7503 u88 88) u92 92),(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩,Z3814⟩,⟨⟨Z690,Z5991,Z690,Z690⟩,⟨(R u102 Z1956 102),(R Z6801 u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7681 u92 92) u122 122),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z4240⟩,⟨⟨Z917,Z6152,Z917,Z917⟩,⟨(R (R u106 Z2185 106) u122 122),Z7011,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R u127 Z3260 127),(R (R Z4788 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4909 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z6204,Z973,Z973⟩,⟨(R u36 Z2251 36),Z7063,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3324⟩,⟨⟨(R u1 Z201 1),(R (R Z5202 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z6406,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u113 Z2525 113),(R (R Z7237 u92 92) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3651⟩,⟨⟨Z455,Z5644,Z455,Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6670 u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7535 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3883⟩,⟨⟨(R u79 Z742 79),Z6030,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2015,Z6843,Z2015,Z2015⟩,⟨(R u127 Z3151 127),(R Z7811 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4440⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1063,Z6242,Z1063,Z1063⟩,⟨Z2345,(R Z7108 u92 92),Z2345,Z2345⟩,Z3432⟩,⟨⟨Z275,Z5291,Z275,Z275⟩,⟨Z1447,(R Z6486 u92 92),Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R Z7311 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3701⟩,⟨⟨(R u79 Z550 79),Z5834,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1813 u100 100),Z6732,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2834 127),(R Z7611 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z4048⟩,⟨⟨(R u15 Z761 15),Z6078,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z2050 40),Z6888,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3197,Z4676⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5051 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1179 u88 88),Z6298,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2388 102),Z7158,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3500⟩,⟨⟨(R u79 Z341 79),(R (R Z5352 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1503,Z6540,Z1503,Z1503⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7400 u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3759⟩,⟨⟨(R u79 Z646 79),Z5960,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1893 u38 38),Z6769,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,(R Z7658 u92 92),Z2912,Z2912⟩,Z4176⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6114 u88 88),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2135,(R Z6970 u122 122),Z2135,Z2135⟩,(R u127 Z3248 127),(R (R (R Z4735 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5134,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1259 u26 26),(R Z6358 u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u40 Z2465 40),(R Z7205 u88 88),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3603⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5414 u22 22) u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6584,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2701 49),(R (R Z7508 u88 88) u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3830⟩,⟨⟨Z696,Z5998,Z696,Z696⟩,⟨(R u102 Z1960 102),Z6808,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3036 63),Z7688,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z4264 u22 22) u86 86)⟩,⟨⟨Z940,(R Z6168 u122 122),Z940,Z940⟩,⟨Z2191,Z7037,Z2191,Z2191⟩,(R u63 Z3267 63),(R (R Z4795 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4920 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,Z6214,Z981,Z981⟩,⟨(R u124 Z2274 124),Z7078,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3352⟩,⟨⟨(R u65 Z226 65),(R (R Z5207 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1366,Z6426,Z1366,Z1366⟩,⟨(R u113 Z2529 113),Z7260,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3663⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5704,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6684,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2781,(R Z7552 u88 88),Z2781,Z2781⟩,Z3984⟩,⟨⟨(R u79 Z746 79),Z6036,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2027 u104 104),(R Z6862 u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3162 127),Z7844,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4524⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4991 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1071 u86 86),Z6255,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2352,(R Z7113 u92 92),Z2352,Z2352⟩,Z3456⟩,⟨⟨(R u102 Z286 102),(R (R Z5314 u22 22) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1478,Z6494,Z1478,Z1478⟩,⟨(R u49 Z2550 49),(R Z7331 u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3716⟩,⟨⟨(R u79 Z557 79),Z5856,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1820 36),Z6744,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u127 Z2846 127),(R Z7639 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u15 Z768 15),Z6094,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2105 u42 42),Z6893,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3212,Z4696⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5062,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1188,Z6310,Z1188,Z1188⟩,⟨(R u106 Z2393 106),Z7165,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3519⟩,⟨⟨Z349,(R (R Z5369 u22 22) u86 86),Z349,Z349⟩,⟨(R (R Z1526 u22 22) u26 26),Z6551,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2634 113),(R Z7460 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3764⟩,⟨⟨(R u79 Z658 79),Z5970,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1900 102),(R Z6779 u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2952 113),(R Z7665 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4188⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z6131,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u106 Z2167 106),(R Z6976 u92 92),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u127 Z3252 127),Z4773⟩⟩,⟨⟨⟨Z173,Z5169,Z173,Z173⟩,⟨(R u90 Z1265 90),(R Z6366 u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2502 u104 104),(R Z7210 u88 88),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3616⟩,⟨⟨(R u1 Z415 1),Z5440,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6600 u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),(R Z7514 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3847⟩,⟨⟨Z711,Z6008,Z711,Z711⟩,⟨(R u102 Z1970 102),(R Z6820 u92 92),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7754,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R (R Z4284 u22 22) u86 86)⟩,⟨⟨Z950,Z6182,Z950,Z950⟩,⟨Z2214,(R Z7041 u92 92),Z2214,Z2214⟩,(R u127 (R u124 Z3291 124) 127),Z4827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z965,Z6196,Z965,Z965⟩,⟨Z2237,Z7048,Z2237,Z2237⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z5189,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1287,(R Z6386 u88 88),Z1287,Z1287⟩,⟨(R u49 Z2510 49),(R Z7228 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3633⟩,⟨⟨(R u65 Z440 65),Z5503,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1630,Z6624,Z1630,Z1630⟩,⟨(R u113 Z2738 113),(R Z7525 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3866⟩,⟨⟨Z720,Z6016,Z720,Z720⟩,⟨(R u102 Z1975 102),(R Z6827 u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3062 127),Z7785,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4304 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1000 116),Z6227,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2318,(R Z7086 u88 88),Z2318,Z2318⟩,Z3378⟩,⟨⟨Z244,Z5257,Z244,Z244⟩,⟨(R Z1390 u92 92),(R Z6454 u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2534 113),Z7278,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3686⟩,⟨⟨(R u90 Z502 90),Z5749,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6700 u122 122),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u102 Z2793 102),(R (R Z7563 u88 88) u122 122),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z4008⟩,⟨⟨(R u79 Z751 79),(R Z6054 u92 92),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z6877 u122 122),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,Z3175,Z4630⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5033 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,Z6270,Z1130,Z1130⟩,⟨(R u106 Z2375 106),(R Z7136 u122 122),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3465⟩,⟨⟨(R u15 Z309 15),(R (R Z5323 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1491,Z6526,Z1491,Z1491⟩,⟨(R u113 Z2573 113),(R Z7341 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3742⟩,⟨⟨Z589,Z5867,Z589,Z589⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z6752 u92 92),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨Z2855,(R Z7647 u92 92),Z2855,Z2855⟩,(R Z4110 u76 76)⟩,⟨⟨(R u79 Z793 79),Z6102,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 Z2112 106),(R Z6903 u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3223,Z4710⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5077 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1199,Z6334,Z1199,Z1199⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7176 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3547⟩,⟨⟨(R u40 Z372 40),(R (R Z5404 u22 22) u86 86),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u90 Z1538 90),Z6564,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u124 (R u116 Z2682 116) 124),(R (R Z7500 u88 88) u122 122),(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩,Z3774⟩,⟨⟨Z686,(R Z5984 u92 92),Z686,Z686⟩,⟨Z1912,(R Z6797 u88 88),Z1912,Z1912⟩,⟨(R Z2961 u122 122),(R (R Z7677 u92 92) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z4196⟩,⟨⟨(R u90 Z904 90),Z6147,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u106 Z2177 106),Z7003,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u127 Z3257 127),(R (R Z4784 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4898,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z6200,Z970,Z970⟩,⟨Z2242,(R Z7054 u88 88),Z2242,Z2242⟩,(R u127 Z3300 127)⟩,⟨⟨(R u1 Z195 1),(R (R Z5196 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1331 90),(R (R Z6399 u88 88) u122 122),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u49 Z2515 49),(R Z7233 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3641⟩,⟨⟨(R u65 Z449 65),Z5628,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1656 u88 88),Z6656,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2750,(R (R Z7530 u88 88) u122 122),Z2750,Z2750⟩,Z3875⟩,⟨⟨(R u15 Z726 15),(R Z6026 u122 122),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1980 40),Z6837,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u124 (R (R Z3120 u92 92) u122 122) 124),(R Z7796 u122 122),(R u124 (R (R Z3120 u92 92) u122 122) 124),(R u124 (R (R Z3120 u92 92) u122 122) 124)⟩,Z4356⟩⟩,⟨⟨⟨Z35,(R (R (R Z4946 u22 22) u76 76) u86 86),Z35,Z35⟩,⟨Z1023,(R Z6232 u122 122),Z1023,Z1023⟩,⟨Z2342,(R Z7093 u88 88),Z2342,Z2342⟩,Z3417⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5286,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1400,(R Z6470 u92 92),Z1400,Z1400⟩,⟨(R u113 Z2538 113),(R Z7295 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3694⟩,⟨⟨(R u15 Z518 15),Z5828,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1791,(R Z6719 u92 92),Z1791,Z1791⟩,⟨(R u63 Z2815 63),(R Z7587 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4034⟩,⟨⟨(R u79 Z757 79),Z6063,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z6885,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,Z3194,Z4638⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5047 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1171,Z6286,Z1171,Z1171⟩,⟨(R u106 (R u102 Z2385 102) 106),Z7146,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,Z3495⟩,⟨⟨(R u79 Z334 79),(R (R Z5341 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1497,Z6535,Z1497,Z1497⟩,⟨(R u49 Z2610 49),(R Z7391 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3749⟩,⟨⟨(R u15 Z621 15),Z5956,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z6763 u122 122),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u116 Z2886 116),(R Z7654 u92 92),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z4170⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6108,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2119 106),(R Z6920 u92 92),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R Z3228 u122 122),Z4726⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5085 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1205 u22 22),(R Z6348 u122 122),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7188 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3575⟩,⟨⟨(R Z401 u104 104),(R (R Z5409 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6580,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u124 (R u116 Z2691 116) 124),(R (R Z7504 u88 88) u92 92),(R u124 (R u116 Z2691 116) 124),(R u124 (R u116 Z2691 116) 124)⟩,Z3816⟩,⟨⟨Z691,Z5992,Z691,Z691⟩,⟨(R u102 Z1957 102),(R Z6802 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2991 u26 26) u42 42) u60 60),(R Z7683 u92 92),(R (R (R Z2991 u26 26) u42 42) u60 60),(R (R (R Z2991 u26 26) u42 42) u60 60)⟩,Z4244⟩,⟨⟨Z922,Z6164,Z922,Z922⟩,⟨(R (R u106 Z2187 106) u122 122),Z7022,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u127 Z3261 127),(R (R Z4791 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4910 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z975,Z6210,Z975,Z975⟩,⟨(R u36 Z2260 36),(R Z7067 u122 122),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3325⟩,⟨⟨(R u1 Z213 1),(R (R Z5203 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z6410,(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨(R u113 Z2526 113),Z7252,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3652⟩,⟨⟨Z459,Z5646,Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6671 u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7537 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3885⟩,⟨⟨(R u79 Z743 79),Z6032,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2016,Z6851,Z2016,Z2016⟩,⟨(R u127 Z3152 127),(R Z7814 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4454⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4953 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,(R Z6246 u92 92),Z1064,Z1064⟩,⟨Z2347,(R Z7109 u92 92),Z2347,Z2347⟩,Z3434⟩,⟨⟨(R u102 Z277 102),Z5299,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1452,(R Z6488 u92 92),Z1452,Z1452⟩,⟨(R u49 Z2547 49),(R Z7315 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3703⟩,⟨⟨(R u79 Z551 79),Z5836,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1814 u100 100),(R Z6734 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2837 127),(R Z7626 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z762 15),Z6079,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z6889 u92 92),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,Z3200,Z4678⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5053 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1180 u88 88),(R Z6302 u92 92),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2389 102),Z7159,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3501⟩,⟨⟨(R u79 Z343 79),(R (R Z5360 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1504,Z6546,Z1504,Z1504⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7422 u122 122),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3760⟩,⟨⟨(R u79 Z647 79),Z5962,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1894 u38 38),Z6770,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),(R (R Z7659 u92 92) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4178⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6122 u92 92),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2163 106),(R Z6972 u92 92),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u127 Z3249 127),(R (R Z4752 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5144,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1260 u26 26),(R Z6362 u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2477,(R Z7206 u88 88),Z2477,Z2477⟩,Z3613⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5416 u22 22) u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6588,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2706 49),(R (R Z7510 u88 88) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3832⟩,⟨⟨Z697,Z6000,Z697,Z697⟩,⟨(R u102 Z1967 102),Z6809,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z3037 63),(R Z7726 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4270 u22 22) u86 86)⟩,⟨⟨Z941,Z6170,Z941,Z941⟩,⟨Z2192,Z7038,Z2192,Z2192⟩,(R u63 Z3268 63),(R (R Z4796 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,Z6215,Z982,Z982⟩,⟨(R u124 (R u106 Z2280 106) 124),Z7080,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,Z3372⟩,⟨⟨(R u65 Z227 65),Z5218,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1381,Z6430,Z1381,Z1381⟩,⟨(R u113 Z2530 113),Z7261,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3665⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z5728,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6687 u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2782 102),(R Z7557 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨(R u79 Z747 79),Z6038,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2028 u104 104),Z6870,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3163 127),(R Z7845 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4538⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5001 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u86 86),Z6256,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2358,(R Z7114 u92 92),Z2358,Z2358⟩,Z3460⟩,⟨⟨(R u102 Z288 102),(R (R Z5315 u22 22) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1480,Z6496,Z1480,Z1480⟩,⟨(R u49 Z2551 49),(R Z7333 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3719⟩,⟨⟨(R Z562 u76 76),Z5857,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u36 Z1822 36),Z6746,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2847 127),(R Z7641 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u79 Z786 79),Z6096,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2107 u42 42),Z6895,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3213,Z4698⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5065,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1189,Z6311,Z1189,Z1189⟩,⟨(R u102 Z2394 102),(R Z7166 u122 122),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3525⟩,⟨⟨Z353,(R (R Z5370 u22 22) u86 86),Z353,Z353⟩,⟨(R u90 Z1527 90),Z6555,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2635 113),Z7481,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3765⟩,⟨⟨(R u79 Z659 79),Z5972,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1901 102),(R Z6793 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2953 113),(R (R Z7666 u92 92) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4189 u22 22) u86 86)⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z6132,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u106 Z2169 106),(R Z6977 u92 92),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 Z3253 127),Z4776⟩⟩,⟨⟨⟨Z179,Z5171,Z179,Z179⟩,⟨(R u90 Z1267 90),(R Z6370 u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2503,(R Z7211 u88 88),Z2503,Z2503⟩,Z3618⟩,⟨⟨(R u1 Z424 1),Z5453,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1606,Z6608,Z1606,Z1606⟩,⟨(R u113 Z2727 113),(R Z7518 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3848⟩,⟨⟨Z714,Z6010,Z714,Z714⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6821 u92 92),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7762 u122 122),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R (R Z4294 u22 22) u86 86)⟩,⟨⟨Z951,(R Z6186 u92 92),Z951,Z951⟩,⟨Z2217,Z7042,Z2217,Z2217⟩,(R u127 Z3292 127),Z4835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4882,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z966,Z6197,Z966,Z966⟩,⟨Z2238,Z7049,Z2238,Z2238⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z5191,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u90 Z1319 90),(R Z6388 u88 88),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u49 Z2511 49),(R Z7229 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3635⟩,⟨⟨(R u65 Z441 65),Z5597,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1631,(R Z6627 u122 122),Z1631,Z1631⟩,⟨(R u113 Z2739 113),(R Z7526 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3868⟩,⟨⟨Z721,Z6022,Z721,Z721⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z6828 u92 92) u122 122),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z3063 127),(R Z7786 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1006 116),Z6228,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2319,(R Z7087 u88 88),Z2319,Z2319⟩,Z3380⟩,⟨⟨Z247,Z5260,Z247,Z247⟩,⟨(R Z1392 u92 92),(R Z6456 u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2535 113),Z7283,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3689⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z5824,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6710 u122 122),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u102 Z2796 102),(R (R Z7566 u88 88) u122 122),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z4018⟩,⟨⟨(R u79 Z753 79),(R Z6056 u92 92),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z2038 40),(R Z6880 u122 122),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3177,Z4632⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5035 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1151,Z6272,Z1151,Z1151⟩,⟨(R u102 Z2376 102),Z7137,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3488⟩,⟨⟨(R u15 Z320 15),(R (R Z5324 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1494,(R Z6530 u122 122),Z1494,Z1494⟩,⟨(R u113 Z2574 113),(R Z7369 u122 122),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3745⟩,⟨⟨Z590,Z5870,Z590,Z590⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6759,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨Z2859,(R Z7650 u92 92),Z2859,Z2859⟩,(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R u79 Z794 79),Z6103,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z2113 106),(R Z6905 u92 92),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R Z3224 u122 122),Z4712⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5082 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,Z6336,Z1200,Z1200⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7183,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3553⟩,⟨⟨Z380,(R (R Z5405 u22 22) u86 86),Z380,Z380⟩,⟨(R u90 Z1539 90),(R Z6566 u122 122),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u124 (R u116 Z2684 116) 124),(R (R Z7501 u88 88) u92 92),(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,Z3810⟩,⟨⟨Z688,Z5986,Z688,Z688⟩,⟨Z1923,(R Z6798 u88 88),Z1923,Z1923⟩,⟨(R (R (R Z2988 u26 26) u42 42) u60 60),(R Z7678 u92 92),(R (R (R Z2988 u26 26) u42 42) u60 60),(R (R (R Z2988 u26 26) u42 42) u60 60)⟩,Z4204⟩,⟨⟨(R u90 Z905 90),Z6148,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u106 Z2180 106),Z7005,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 Z3258 127),(R (R Z4786 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4900,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z6202,Z971,Z971⟩,⟨(R u36 Z2247 36),(R Z7056 u92 92),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3317⟩,⟨⟨(R u1 Z199 1),(R (R Z5197 u22 22) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R Z6400 u88 88) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨(R u49 Z2518 49),(R Z7234 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3642⟩,⟨⟨(R u65 Z450 65),Z5629,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6667,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2753,(R Z7533 u88 88),Z2753,Z2753⟩,Z3880⟩,⟨⟨(R u15 Z727 15),(R Z6027 u122 122),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1981 40),(R Z6838 u122 122),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z3127 63),Z7803,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4360⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),Z6234,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2343,(R (R Z7094 u88 88) u122 122),Z2343,Z2343⟩,Z3418⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5288,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1402,(R Z6472 u92 92),Z1402,Z1402⟩,⟨(R u113 Z2540 113),(R (R Z7308 u88 88) u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3696⟩,⟨⟨(R u15 Z519 15),Z5831,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1809,Z6721,Z1809,Z1809⟩,⟨(R u63 Z2824 63),(R Z7596 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z4038⟩,⟨⟨Z758,Z6064,Z758,Z758⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6886,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,Z3195,Z4640⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5048 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1176 u88 88),(R Z6290 u122 122),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2386 106),Z7147,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3496⟩,⟨⟨(R u79 Z335 79),(R (R Z5348 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1499,Z6536,Z1499,Z1499⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7397 u122 122),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3756⟩,⟨⟨(R u15 Z622 15),Z5958,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,(R Z6765 u88 88),Z1871,Z1871⟩,⟨(R u116 Z2896 116),(R Z7655 u92 92),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z4172⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6110,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2121,(R (R Z6947 u88 88) u92 92),Z2121,Z2121⟩,(R Z3229 u122 122),(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5087 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1208 u22 22),(R Z6350 u88 88),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7190 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3589⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5411 u22 22) u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6582,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R (R Z7506 u88 88) u92 92),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3817⟩,⟨⟨Z694,Z5994,Z694,Z694⟩,⟨(R u102 Z1958 102),(R Z6804 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z3030 63),(R (R Z7684 u92 92) u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R (R Z4254 u22 22) u86 86)⟩,⟨⟨Z938,(R Z6166 u122 122),Z938,Z938⟩,⟨(R (R u106 Z2188 106) u122 122),Z7027,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u127 Z3263 127),(R (R Z4793 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4916 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,Z6211,Z976,Z976⟩,⟨(R u106 Z2269 106),(R Z7070 u92 92),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3326⟩,⟨⟨(R u65 Z221 65),(R (R Z5204 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,Z6412,Z1343,Z1343⟩,⟨(R u113 Z2527 113),Z7257,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3654⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z5647,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6672 u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7538 u88 88) u122 122),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3958⟩,⟨⟨(R u79 Z744 79),Z6034,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2024 u104 104),(R Z6855 u122 122),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3153 127),Z7835,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4458⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4962 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1069,Z6250,Z1069,Z1069⟩,⟨Z2348,(R Z7110 u92 92),Z2348,Z2348⟩,Z3437⟩,⟨⟨(R u102 Z282 102),Z5303,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1470,(R (R Z6490 u92 92) u122 122),Z1470,Z1470⟩,⟨(R u49 Z2548 49),(R Z7316 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3704⟩,⟨⟨(R u79 Z555 79),Z5853,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1815 u100 100),(R Z6736 u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2840 127),(R Z7629 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z764 15),Z6080,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2083,Z6890,Z2083,Z2083⟩,Z3201,Z4680⟩⟩,⟨⟨⟨Z88,(R (R Z5057 u22 22) u86 86),Z88,Z88⟩,⟨Z1181,(R Z6304 u92 92),Z1181,Z1181⟩,⟨(R u106 (R u102 Z2391 102) 106),Z7161,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3505⟩,⟨⟨(R u79 Z344 79),(R (R Z5362 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1510,Z6547,Z1510,Z1510⟩,⟨(R u113 Z2632 113),(R Z7429 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3762⟩,⟨⟨(R u79 Z648 79),Z5963,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1896 u38 38),Z6777,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),(R Z7662 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4180⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6126,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2164 106),(R Z6973 u92 92),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u127 Z3250 127),(R (R Z4768 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5167,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u90 Z1262 90),(R Z6363 u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2492,(R Z7207 u88 88),Z2492,Z2492⟩,Z3614⟩,⟨⟨Z406,Z5432,Z406,Z406⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6595,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),(R (R (R Z7511 u88 88) u92 92) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3842⟩,⟨⟨Z705,Z6006,Z705,Z705⟩,⟨(R u102 Z1968 102),(R Z6817 u122 122),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7732 u122 122),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R (R Z4272 u22 22) u86 86)⟩,⟨⟨Z948,Z6174,Z948,Z948⟩,⟨Z2193,(R Z7039 u88 88),Z2193,Z2193⟩,(R u63 Z3273 63),(R (R Z4798 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4929 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z984,Z6218,Z984,Z984⟩,⟨Z2295,(R Z7081 u122 122),Z2295,Z2295⟩,Z3373⟩,⟨⟨(R u65 Z232 65),Z5239,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,(R Z6446 u122 122),Z1382,Z1382⟩,⟨(R u113 Z2531 113),Z7263,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3666⟩,⟨⟨(R u90 Z491 90),Z5729,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6688 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2787 102),(R Z7559 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,(R (R Z3988 u22 22) u86 86)⟩,⟨⟨(R u79 Z748 79),Z6042,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,Z6872,Z2029,Z2029⟩,⟨(R u127 Z3164 127),(R Z7848 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4540⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5008 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),Z6258,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2364,(R Z7116 u92 92),Z2364,Z2364⟩,Z3462⟩,⟨⟨(R Z294 u86 86),(R (R Z5316 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1481,Z6500,Z1481,Z1481⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z7334 u92 92),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3733⟩,⟨⟨Z579,Z5859,Z579,Z579⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z6747 u122 122),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u127 Z2849 127),(R (R Z7642 u92 92) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u79 Z787 79),(R Z6098 u122 122),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2108 u42 42),Z6897,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3217,Z4700⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5069,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,Z6312,Z1190,Z1190⟩,⟨Z2401,(R Z7169 u122 122),Z2401,Z2401⟩,Z3536⟩,⟨⟨Z365,(R (R Z5372 u22 22) u86 86),Z365,Z365⟩,⟨(R u90 Z1532 90),Z6556,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2636 113),(R Z7482 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3769⟩,⟨⟨(R u79 Z660 79),(R Z5974 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1905 102),(R (R Z6794 u88 88) u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2955 113),(R Z7673 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4190 u22 22) u86 86)⟩,⟨⟨(R Z887 u22 22),Z6134,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u106 Z2171 106),(R Z6978 u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3254 127),Z4780⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5182,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u90 Z1268 90),(R Z6378 u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2504 u104 104),(R Z7213 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3619⟩,⟨⟨(R u1 Z426 1),Z5460,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1617,Z6611,Z1617,Z1617⟩,⟨(R u113 Z2731 113),(R Z7520 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3849⟩,⟨⟨Z717,Z6011,Z717,Z717⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6823 u92 92),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z3056 127),Z7770,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4298 u22 22) u86 86)⟩,⟨⟨Z952,Z6190,Z952,Z952⟩,⟨Z2224,Z7044,Z2224,Z2224⟩,(R u127 Z3293 127),Z4877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4890,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z967,Z6198,Z967,Z967⟩,⟨Z2240,Z7051,Z2240,Z2240⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5193 u22 22) u86 86),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u90 Z1320 90),(R Z6394 u88 88),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2512 49),(R Z7230 u92 92),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3637⟩,⟨⟨(R u65 Z446 65),Z5605,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z6628 u122 122),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2744 113),(R Z7527 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3873⟩,⟨⟨Z722,Z6023,Z722,Z722⟩,⟨Z1977,Z6829,Z1977,Z1977⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7792,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1012 116),(R Z6230 u122 122),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2329,(R Z7089 u88 88),Z2329,Z2329⟩,Z3412⟩,⟨⟨(R Z269 u38 38),Z5264,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1393,(R Z6460 u92 92),Z1393,Z1393⟩,⟨(R u113 Z2536 113),Z7285,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3690⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z5825,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6711 u122 122),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2801 u86 86),(R Z7572 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z4020⟩,⟨⟨(R u79 Z754 79),Z6058,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z2039 40),(R Z6883 u122 122),(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z3187,Z4634⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5044 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,Z6276,Z1155,Z1155⟩,⟨(R u106 (R u102 Z2379 102) 106),Z7140,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3491⟩,⟨⟨(R u79 Z328 79),(R (R Z5326 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1495,(R Z6531 u122 122),Z1495,Z1495⟩,⟨(R u113 Z2577 113),Z7386,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3746⟩,⟨⟨Z591,Z5915,Z591,Z591⟩,⟨(R u36 Z1833 36),Z6760,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u40 Z2875 40),(R (R Z7651 u92 92) u122 122),(R u40 Z2875 40),(R u40 Z2875 40)⟩,(R (R Z4128 u22 22) u86 86)⟩,⟨⟨(R Z810 u76 76),Z6104,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u106 Z2115 106),Z6908,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R Z3225 u122 122),Z4718⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5083 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z6342,Z1201,Z1201⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7184,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3555⟩,⟨⟨Z390,(R (R Z5407 u22 22) u86 86),Z390,Z390⟩,⟨(R u90 Z1545 90),(R Z6567 u122 122),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u116 Z2686 116),(R (R Z7502 u88 88) u92 92),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3813⟩,⟨⟨Z689,Z5990,Z689,Z689⟩,⟨(R u102 Z1955 102),(R Z6800 u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R (R Z2989 u26 26) u42 42) u60 60),(R Z7680 u92 92),(R (R (R Z2989 u26 26) u42 42) u60 60),(R (R (R Z2989 u26 26) u42 42) u60 60)⟩,Z4224⟩,⟨⟨(R Z913 u86 86),Z6151,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7008 u122 122),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u127 Z3259 127),(R (R Z4787 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z972,Z6203,Z972,Z972⟩,⟨Z2249,Z7060,Z2249,Z2249⟩,Z3318⟩,⟨⟨(R u1 Z200 1),(R (R Z5200 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R Z6402 u92 92),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨(R u49 Z2524 49),(R Z7236 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3647⟩,⟨⟨(R u65 Z452 65),Z5639,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1659,Z6668,Z1659,Z1659⟩,⟨(R Z2774 u38 38),(R Z7534 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3881⟩,⟨⟨(R u15 Z741 15),(R Z6028 u122 122),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2003,Z6839,Z2003,Z2003⟩,⟨(R u63 Z3128 63),Z7810,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4368⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),(R Z6238 u88 88),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2344,(R Z7106 u122 122),Z2344,Z2344⟩,Z3420⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5289,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1411,(R Z6478 u92 92),Z1411,Z1411⟩,⟨Z2541,(R Z7310 u88 88),Z2541,Z2541⟩,Z3697⟩,⟨⟨(R u15 Z531 15),Z5832,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1812 u100 100),Z6726,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2826 63),(R Z7604 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4040⟩,⟨⟨(R u15 Z759 15),Z6072,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z6887 u88 88),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,Z3196,Z4648⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5050 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1177 u88 88),(R Z6294 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2387 106),(R Z7151 u122 122),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3498⟩,⟨⟨(R u79 Z340 79),(R (R Z5349 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1500,Z6539,Z1500,Z1500⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z7399 u88 88) u92 92),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3758⟩,⟨⟨(R u79 Z645 79),Z5959,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1892 u38 38),(R Z6767 u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7656 u92 92),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z4174⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6112,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2125,(R Z6950 u88 88),Z2125,Z2125⟩,(R u63 Z3247 63),(R Z4734 u76 76)⟩⟩,⟨⟨⟨Z141,Z5126,Z141,Z141⟩,⟨Z1235,(R (R Z6354 u88 88) u92 92),Z1235,Z1235⟩,⟨Z2454,(R (R Z7203 u88 88) u92 92),Z2454,Z2454⟩,Z3596⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5412 u22 22) u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6583,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,(R (R Z7507 u88 88) u92 92),Z2700,Z2700⟩,Z3823⟩,⟨⟨Z695,Z5996,Z695,Z695⟩,⟨(R u102 Z1959 102),(R (R Z6805 u88 88) u122 122),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3035 63),(R (R Z7687 u92 92) u122 122),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z4256 u22 22) u86 86)⟩,⟨⟨Z939,(R Z6167 u122 122),Z939,Z939⟩,⟨Z2189,(R Z7030 u122 122),Z2189,Z2189⟩,Z3264,(R (R Z4794 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4917 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z978,Z6212,Z978,Z978⟩,⟨(R u124 (R u106 Z2271 106) 124),Z7074,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3351⟩,⟨⟨(R u65 Z225 65),(R (R Z5205 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1364,Z6416,Z1364,Z1364⟩,⟨(R u113 Z2528 113),Z7259,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3661⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5659,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6683,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7541 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3980⟩,⟨⟨(R u79 Z745 79),Z6035,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2025 u104 104),Z6857,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3154 127),(R Z7836 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4498⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4987 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1070 u86 86),Z6254,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2351,(R Z7112 u92 92),Z2351,Z2351⟩,Z3452⟩,⟨⟨Z284,Z5307,Z284,Z284⟩,⟨Z1471,(R (R Z6492 u92 92) u122 122),Z1471,Z1471⟩,⟨(R u49 Z2549 49),(R (R Z7319 u88 88) u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3706⟩,⟨⟨(R u79 Z556 79),Z5854,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6740,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u127 Z2841 127),(R Z7632 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4078 u76 76)⟩,⟨⟨(R u15 Z765 15),Z6088,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2104 u42 42),Z6892,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3211,Z4694⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5061,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1187,Z6306,Z1187,Z1187⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z7162 u122 122),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3517⟩,⟨⟨(R u79 Z346 79),(R (R Z5365 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1516,Z6548,Z1516,Z1516⟩,⟨(R u113 Z2633 113),(R Z7430 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3763⟩,⟨⟨(R u79 Z656 79),Z5966,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1899 102),(R Z6778 u122 122),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2932 49),(R Z7663 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4186⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6130,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2166 106),(R Z6974 u92 92),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u127 Z3251 127),Z4771⟩⟩,⟨⟨⟨Z162,Z5168,Z162,Z162⟩,⟨(R u90 Z1264 90),(R Z6364 u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2501 u104 104),(R Z7209 u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3615⟩,⟨⟨(R u1 Z414 1),Z5439,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6599 u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2717 49),(R Z7512 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3845⟩,⟨⟨Z707,Z6007,Z707,Z707⟩,⟨(R u102 Z1969 102),(R Z6819 u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7736,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,(R (R Z4282 u22 22) u86 86)⟩,⟨⟨Z949,(R Z6178 u88 88),Z949,Z949⟩,⟨Z2212,Z7040,Z2212,Z2212⟩,(R u63 Z3274 63),Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4931 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z987,Z6220,Z987,Z987⟩,⟨Z2300,(R (R Z7083 u88 88) u92 92),Z2300,Z2300⟩,Z3375⟩,⟨⟨(R u65 Z237 65),Z5243,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1388 u92 92),(R Z6447 u122 122),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2532 113),(R Z7264 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3668⟩,⟨⟨(R u106 Z492 106),Z5739,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6696,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2790,(R (R Z7560 u88 88) u122 122),Z2790,Z2790⟩,Z3992⟩,⟨⟨(R u79 Z749 79),(R Z6046 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z6873 u122 122),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u127 Z3165 127),(R Z7851 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4542⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5011 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1075,Z6260,Z1075,Z1075⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z7117 u92 92) u122 122),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3463⟩,⟨⟨Z300,(R (R Z5319 u22 22) u86 86),Z300,Z300⟩,⟨Z1482,Z6510,Z1482,Z1482⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7335 u92 92),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3735⟩,⟨⟨Z581,Z5863,Z581,Z581⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6748,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u127 Z2850 127),(R Z7643 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4106 u76 76)⟩,⟨⟨(R u79 Z788 79),(R Z6099 u122 122),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2109,Z6899,Z2109,Z2109⟩,Z3218,Z4706⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5072,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1191,Z6326,Z1191,Z1191⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7172 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3540⟩,⟨⟨(R u40 Z366 40),(R (R Z5393 u22 22) u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u90 Z1533 90),Z6562,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u124 (R u116 Z2678 116) 124),(R Z7491 u88 88),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,Z3771⟩,⟨⟨Z669,Z5978,Z669,Z669⟩,⟨(R u102 Z1906 102),(R Z6795 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2956 113),(R Z7674 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4191 u22 22) u86 86)⟩,⟨⟨(R Z888 u26 26),Z6136,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u106 Z2173 106),(R Z6980 u92 92),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u127 Z3255 127),Z4781⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5184,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u90 Z1271 90),(R Z6379 u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2505 u104 104),(R (R Z7214 u88 88) u122 122),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3620⟩,⟨⟨(R u65 Z434 65),Z5485,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1627,Z6612,Z1627,Z1627⟩,⟨(R u113 Z2732 113),(R (R Z7521 u88 88) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3854⟩,⟨⟨Z718,Z6014,Z718,Z718⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6824 u92 92),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z3057 127),(R Z7775 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4300 u22 22) u86 86)⟩,⟨⟨Z961,Z6194,Z961,Z961⟩,⟨Z2230,Z7045,Z2230,Z2230⟩,(R u127 Z3294 127),Z4878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21512 ok21512)
