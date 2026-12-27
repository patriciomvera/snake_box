import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s16994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117024662070427760) (lf 57349) (lf 57349)) (node (lf 62126769446959) (lf 7305793433487435923464) (lf 62126769446959) (lf 62126769446959)) (lf 827459) (lf 17248821441)) (node (node (lf 5301723147) (lf 8855301932278463594524) (lf 5301723147) (lf 5301723147)) (node (lf 68723839311931) (lf 13288128548) (lf 68723839311931) (lf 68723839311931)) (lf 1117024664621465768) (lf 3440961)) (node (node (lf 12550627467) (lf 9150548930943806783542) (lf 12550627467) (lf 12550627467)) (node (lf 12175328519691862294538) (lf 13556596792) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7852679219) (lf 3391869)) (node (node (lf 96218610196615) (lf 891817739512496148) (lf 96218610196615) (lf 96218610196615)) (lf 119311441748167) (lf 1153058410315186392) (lf 878304193596047406))) (node (node (node (lf 1204363) (lf 1134999473395925016) (lf 1204363) (lf 1204363)) (node (lf 8929061901273685835922) (lf 11945787404) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1990819) (lf 3473689)) (node (node (lf 1204243) (lf 9297942731852075089960) (lf 1204243) (lf 1204243)) (node (lf 516155) (lf 120957419880486) (lf 516155) (lf 516155)) (lf 1639371844329750628) (lf 3457359)) (node (node (lf 990895282853224602) (lf 8855446067257749012544) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 15839494340) (lf 14497120324) (lf 15839494340) (lf 15839494340)) (lf 13724936103172250681444) (lf 95668450738200)) (node (node (lf 57728185999399) (lf 122606686961702) (lf 57728185999399) (lf 57728185999399)) (lf 104576584825608357357895706) (lf 68727329366109) (lf 1135014320159031342))) (node (node (node (lf 4630814725) (lf 963875879145439256) (lf 4630814725) (lf 4630814725)) (node (lf 855784546461073558) (lf 9932406804) (lf 855784546461073558) (lf 855784546461073558)) (lf 16443613413) (lf 3326245)) (node (node (lf 1220755) (lf 9150449844055423057960) (lf 1220755) (lf 1220755)) (node (lf 140750441922720) (lf 127550328602672) (lf 140750441922720) (lf 140750441922720)) (lf 7584210991) (lf 3408225)) (node (node (lf 1826959) (lf 105012487356424) (lf 1826959) (lf 1826959)) (node (lf 14698569875) (lf 134153975529546) (lf 14698569875) (lf 14698569875)) (lf 2023543) (lf 136352529055768)) (node (node (lf 15570641032) (lf 122608834625592) (lf 15570641032) (lf 15570641032)) (lf 15101305051) (lf 2105591) (lf 981891933633462330))) (node (node (node (lf 11342520455) (lf 6420223628153316507676) (lf 11342520455) (lf 11342520455)) (node (lf 94902964506261946789871642) (lf 91263223513124) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1908841) (lf 3178801)) (node (node (lf 31337759285257) (lf 7600923345159537033262) (lf 31337759285257) (lf 31337759285257)) (node (lf 5839052807) (lf 972885283597484082) (lf 5839052807) (lf 5839052807)) (lf 111225898279995991999184944) (lf 3482023)) (node (node (lf 319523) (lf 14966390792) (lf 319523) (lf 319523)) (lf 14832836757) (lf 16577650871) (lf 783718705078321192)) (node (node (lf 1933500) (lf 13557555274) (lf 1933500) (lf 1933500)) (lf 1843423) (lf 8658067521) (lf 1008919579315667022)))) (node (node (node (node (lf 155655) (lf 819740897712504856) (lf 155655) (lf 155655)) (node (lf 1369155863667154990) (lf 127552476479496) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 1892581) (lf 3293443)) (node (node (lf 1171591) (lf 8855446047466539712540) (lf 1171591) (lf 1171591)) (node (lf 1548475) (lf 1769508) (lf 1548475) (lf 1548475)) (lf 7315742763) (lf 3547567)) (node (node (lf 33537050976269) (lf 9298239977124063477814) (lf 33537050976269) (lf 33537050976269)) (node (lf 120410416439435) (lf 15570108472) (lf 120410416439435) (lf 120410416439435)) (lf 16846332147) (lf 3359103)) (node (node (lf 127005875364007) (lf 1099000914557960212) (lf 127005875364007) (lf 127005875364007)) (lf 9076798002144061571222) (lf 8389615675) (lf 927848737299611694))) (node (node (node (lf 1597587) (lf 1008901980485435416) (lf 1597587) (lf 1597587)) (node (lf 16443220117) (lf 13153894412) (lf 16443220117) (lf 16443220117)) (lf 7852597349) (lf 3490077)) (node (node (lf 3422773267) (lf 8855256902879259574312) (lf 3422773267) (lf 3422773267)) (node (lf 1564859) (lf 11408900138) (lf 1564859) (lf 1564859)) (lf 16175177963) (lf 3359063)) (node (node (lf 86441664369572614215221262) (lf 9298239982621621616704) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532717255) (lf 972892981386952772) (lf 131405532717255) (lf 131405532717255)) (lf 16712114419) (lf 105564055535640)) (node (node (lf 57727649128485) (lf 1099000915765919782) (lf 57727649128485) (lf 57727649128485)) (lf 9224371956933029675210) (lf 114852675792889672658419804) (lf 927848737836482614))) (node (node (node (lf 1006706695) (lf 1116998268757737496) (lf 1006706695) (lf 1006706695)) (node (lf 9076653868811560468630) (lf 882786895388934164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7047274535) (lf 3309863)) (node (node (lf 1220741) (lf 8265105207707556298792) (lf 1220741) (lf 1220741)) (node (lf 614467) (lf 1098986069003108400) (lf 614467) (lf 614467)) (lf 16175194343) (lf 3514795)) (node (node (lf 4362346525) (lf 860280996443275272) (lf 4362346525) (lf 4362346525)) (node (lf 8929206034056095482002) (lf 134154512400466) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 7986896951) (lf 878297595318222876)) (node (node (lf 12550791339) (lf 134153237332024) (lf 12550791339) (lf 12550791339)) (lf 1843421) (lf 2056439) (lf 927848738507571264))) (node (node (node (lf 1006739467) (lf 7895963154052764991516) (lf 1006739467) (lf 1006739467)) (node (lf 103916399648939) (lf 107756703318052) (lf 103916399648939) (lf 103916399648939)) (lf 108807751488355205487820840) (lf 3162419)) (node (node (lf 10330428900450345598984) (lf 8855446057362144362542) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1035941177349128326) (lf 891820483057057848) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13577380161132188991536) (lf 3277173)) (node (node (lf 1400995) (lf 1099000913752653832) (lf 1400995) (lf 1400995)) (lf 16443482309) (lf 13872528070710259515448) (lf 864783498371137576)) (node (node (lf 91277957943850287122169894) (lf 1827032) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1843297) (lf 8657969249) (lf 1008923977362178134)))) (node (node (node (node (lf 1138821) (lf 1116978477548142616) (lf 1138821) (lf 1138821)) (node (lf 11289920813158002606098) (lf 3221520396) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1876131) (lf 3293453)) (node (node (lf 13892706443) (lf 9298275991627431346204) (lf 13892706443) (lf 13892706443)) (node (lf 139100906021021) (lf 16375513124) (lf 139100906021021) (lf 139100906021021)) (lf 15906726091) (lf 3342661)) (node (node (lf 85835946946058649289785356) (lf 9150566947541339553850) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15906463941) (lf 972885284268572732) (lf 15906463941) (lf 15906463941)) (lf 16577880243) (lf 3539327)) (node (node (lf 8486322021408760414342) (lf 107764957872164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 16711885015) (lf 16980598971) (lf 981891932828155950))) (node (node (node (lf 1409359877) (lf 837769590141796376) (lf 1409359877) (lf 1409359877)) (node (lf 16376021140) (lf 14093533196) (lf 16376021140) (lf 16376021140)) (lf 7315693637) (lf 3473695)) (node (node (lf 14161436819) (lf 7896044225443127574568) (lf 14161436819) (lf 14161436819)) (node (lf 35738222010417) (lf 111062083518506) (lf 35738222010417) (lf 35738222010417)) (lf 16980517101) (lf 3391835)) (node (node (lf 1564833) (lf 8855446079352376918102) (lf 1564833) (lf 1564833)) (node (lf 1071978770998018190) (lf 14497136710) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16980582645) (lf 117660831105048)) (node (node (lf 31339370061833) (lf 1564720) (lf 31339370061833) (lf 31339370061833)) (lf 9224371956382669815962) (lf 141304224653533) (lf 1080963977066709046))) (node (node (node (lf 9597689991) (lf 1080981565829988376) (lf 9597689991) (lf 9597689991)) (node (lf 31339772715033) (lf 108861583835156) (lf 31339772715033) (lf 31339772715033)) (lf 15638257863) (lf 3457321)) (node (node (lf 5838921751) (lf 9150593959243499175976) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 14093533232) (lf 1663171) (lf 1663171)) (lf 16040943791) (lf 3342691)) (node (node (lf 6510092321) (lf 1004400582565707784) (lf 6510092321) (lf 6510092321)) (node (lf 14564352149) (lf 16376332404) (lf 14564352149) (lf 14564352149)) (lf 16712130803) (lf 927848736091652124)) (node (node (lf 15772115115) (lf 1004413780731969604) (lf 15772115115) (lf 15772115115)) (lf 1810589) (lf 2023615) (lf 1008913531800387648))) (node (node (node (lf 11476885643) (lf 7600842270470639566876) (lf 11476885643) (lf 11476885643)) (node (lf 138001260109995) (lf 107756703383588) (lf 138001260109995) (lf 138001260109995)) (lf 136905372803301) (lf 3359035)) (node (node (lf 6107144219) (lf 7600923349557583544374) (lf 6107144219) (lf 6107144219)) (node (lf 4765294601) (lf 118760409694264) (lf 4765294601) (lf 4765294601)) (lf 132507124990184) (lf 3375481)) (node (node (lf 10773348921001831055364) (lf 105013292859412) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1098999269854691524) (lf 136905775456473) (lf 1008913530189774888)) (node (node (lf 96218744414351) (lf 15571083368) (lf 96218744414351) (lf 96218744414351)) (lf 12987084341976450695200) (lf 17249050865) (lf 1080983768276009050)))) (node (node (node (node (lf 1138823) (lf 927833887449874456) (lf 1138823) (lf 1138823)) (node (lf 16308953267) (lf 11408850956) (lf 16308953267) (lf 16308953267)) (lf 1892515) (lf 3293461)) (node (node (lf 1163400) (lf 7600842277067709333544) (lf 1163400) (lf 1163400)) (node (lf 139101174472861) (lf 11140530214) (lf 139101174472861) (lf 139101174472861)) (lf 16846250187) (lf 3490121)) (node (node (lf 121506840682645) (lf 8265069192104676802624) (lf 121506840682645) (lf 121506840682645)) (node (lf 14765605060) (lf 7748524331441874059332) (lf 14765605060) (lf 14765605060)) (lf 9224480056519836713138) (lf 107215269134371)) (node (node (lf 31338833174565) (lf 1564708) (lf 31338833174565) (lf 31338833174565)) (lf 1794139) (lf 16846119099) (lf 1080971124630487086))) (node (node (node (lf 2483134469) (lf 864793387331960856) (lf 2483134469) (lf 2483134469)) (node (lf 31339772796951) (lf 15838576652) (lf 31339772796951) (lf 31339772796951)) (lf 6778560549) (lf 3195173)) (node (node (lf 1243006692703223812) (lf 7600923341861002149928) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 96718788228421268288176160) (lf 134151828045866) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1941733) (lf 3293533)) (node (node (lf 1237135) (lf 9150666047623862812768) (lf 1237135) (lf 1237135)) (node (lf 14698602707) (lf 14497169482) (lf 14698602707) (lf 14698602707)) (lf 16980549861) (lf 131952334995480)) (node (node (lf 128104447402121) (lf 1099000916571226162) (lf 128104447402121) (lf 128104447402121)) (lf 68725718605853) (lf 9445872513899808129212) (lf 1135014320695902262))) (node (node (node (lf 13355835527) (lf 1117015860944044056) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023593) (lf 120956211920916) (lf 66524816023593) (lf 66524816023593)) (lf 16577781959) (lf 3326251)) (node (node (lf 14429642887) (lf 7084369475098456277038) (lf 14429642887) (lf 14429642887)) (node (lf 1876165) (lf 15838576688) (lf 1876165) (lf 1876165)) (lf 8855513644349823500462) (lf 3342701)) (node (node (lf 1843361) (lf 1004410478170505224) (lf 1843361) (lf 1843361)) (node (lf 14161584277) (lf 129757942218856) (lf 14161584277) (lf 14161584277)) (lf 16577880279) (lf 1080953531236483100)) (node (node (lf 1540266) (lf 1062972120760156228) (lf 1540266) (lf 1540266)) (lf 794719) (lf 2105473) (lf 1116999922857476160))) (node (node (node (lf 147336437276682) (lf 9150404801462079504412) (lf 147336437276682) (lf 147336437276682)) (node (lf 9224227824150619963546) (lf 13153894436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1117024664621465828) (lf 3522875)) (node (node (lf 10537361555) (lf 9150449851752004452406) (lf 10537361555) (lf 10537361555)) (node (lf 180326886850568) (lf 13288128568) (lf 180326886850568) (lf 180326886850568)) (lf 1990771) (lf 3539321)) (node (node (lf 30239724216359) (lf 105013293023252) (lf 30239724216359) (lf 30239724216359)) (lf 1098999269451923604) (lf 141303956185305) (lf 1135014319756378152)) (node (node (lf 1071961176664260750) (lf 134154915668084) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1013431976714764448) (lf 17249018081) (lf 1080987066810892384))))) (node (node (node (node (node (lf 90117) (lf 1135039060579942512) (lf 90117) (lf 90117)) (node (lf 62126769446953) (lf 107761266884616) (lf 62126769446953) (lf 62126769446953)) (lf 876647) (lf 9482761497348356702400)) (node (node (lf 5301723143) (lf 9150449837458353291292) (lf 5301723143) (lf 5301723143)) (node (lf 68723570860061) (lf 13556596772) (lf 68723570860061) (lf 68723570860061)) (lf 1117024664621449384) (lf 3473729)) (node (node (lf 14698111115) (lf 8855446061760190873654) (lf 14698111115) (lf 14698111115)) (node (lf 14698537163) (lf 14093533240) (lf 14698537163) (lf 14698537163)) (lf 7986896979) (lf 3416479)) (node (node (lf 127005338443943) (lf 12819005460) (lf 127005338443943) (lf 127005338443943)) (lf 135804250415303) (lf 1153058410180968664) (lf 864786796906020910))) (node (node (node (lf 1335435) (lf 819750793317302296) (lf 1335435) (lf 1335435)) (node (lf 12685041813) (lf 108856349229068) (lf 12685041813) (lf 12685041813)) (lf 8929278100447367282850) (lf 3490073)) (node (node (lf 1812111379) (lf 7084369471799921393704) (lf 1812111379) (lf 1812111379)) (node (lf 516151) (lf 127554489745446) (lf 516151) (lf 516151)) (lf 1639378441600868458) (lf 3490127)) (node (node (lf 990895282651873428) (lf 9150593972437638709312) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 43435743043599) (lf 127556503011396) (lf 43435743043599) (lf 43435743043599)) (lf 1675405039932162148) (lf 107214061027352)) (node (node (lf 57727112241161) (lf 1004410480183771174) (lf 57727112241161) (lf 57727112241161)) (lf 121510733439179) (lf 68727329366077) (lf 878304194132918326))) (node (node (node (lf 10000343173) (lf 981890277923356696) (lf 10000343173) (lf 10000343173)) (node (lf 1107989974220161190) (lf 93468420816916) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15906676933) (lf 3162407)) (node (node (lf 10537312389) (lf 9298023796645367906344) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 13153894448) (lf 1597507) (lf 1597507)) (lf 7449960495) (lf 3440993)) (node (node (lf 8191210140627507527822) (lf 860268901815189512) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16309182611) (lf 14497235026) (lf 16309182611) (lf 16309182611)) (lf 8121147479) (lf 138551552344088)) (node (node (lf 1400875) (lf 1826872) (lf 1400875) (lf 1400875)) (lf 1810651) (lf 2105583) (lf 1008913531397734458))) (node (node (node (lf 11342520453) (lf 6862945485923151052828) (lf 11342520453) (lf 11342520453)) (node (lf 94905178124558541550665770) (lf 11140382756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8121032805) (lf 3211569)) (node (node (lf 84626873552489231146975240) (lf 8265006131814288850990) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 127008023109831) (lf 14496972850) (lf 127008023109831) (lf 127008023109831)) (lf 13577312605488510992432) (lf 3506545)) (node (node (lf 352291) (lf 118760074706952) (lf 352291) (lf 352291)) (lf 16443449541) (lf 2039929) (lf 878297596123529256)) (node (node (lf 1433647) (lf 14094426194) (lf 1433647) (lf 1433647)) (lf 1827035) (lf 8658034801) (lf 1080977173353726030)))) (node (node (node (node (lf 155659) (lf 864776894657298456) (lf 155659) (lf 155659)) (node (lf 1369155863667154984) (lf 81366276538380) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 1925349) (lf 3178765)) (node (node (lf 1433743) (lf 9150593952646429409308) (lf 1433743) (lf 1433743)) (node (lf 12685107357) (lf 14764703780) (lf 12685107357) (lf 12685107357)) (lf 7181262891) (lf 3178821)) (node (node (lf 51129237020685) (lf 8265006138411358617658) (lf 51129237020685) (lf 51129237020685)) (node (lf 129206509461643) (lf 15838576696) (lf 129206509461643) (lf 129206509461643)) (lf 16443662547) (lf 3383707)) (node (node (lf 6715398561535624495238) (lf 14965669924) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9076798002144061472918) (lf 16980599027) (lf 963865988708352046))) (node (node (node (lf 7158066364012550996100) (lf 1080959575597105176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12617924756) (lf 118760409694220) (lf 12617924756) (lf 12617924756)) (lf 7047258181) (lf 3522845)) (node (node (lf 5570453523) (lf 9150404808059149271080) (lf 5570453523) (lf 5570453523)) (node (lf 1564855) (lf 11408965674) (lf 1564855) (lf 1564855)) (lf 16175177963) (lf 3424599)) (node (node (lf 1319067) (lf 9298276011418640646208) (lf 1319067) (lf 1319067)) (node (lf 1071978770998051014) (lf 8117513256112264724548) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712114419) (lf 107215269134360)) (node (node (lf 31338833158153) (lf 891817740988891178) (lf 31338833158153) (lf 31338833158153)) (lf 8191345281055680184474) (lf 114852675792889672658288700) (lf 963877534855512118))) (node (node (node (lf 2617319431) (lf 1135012667535654936) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558569) (lf 107762072190996) (lf 35737953558569) (lf 35737953558569)) (lf 6912794663) (lf 3375401)) (node (node (lf 1237015) (lf 8855401018067335692328) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 13288128560) (lf 680003) (lf 680003)) (lf 16175194319) (lf 3539297)) (node (node (lf 6509830173) (lf 105012487651336) (lf 6509830173) (lf 6509830173)) (node (lf 14832836819) (lf 14765719644) (lf 14832836819) (lf 14832836819)) (lf 7986798679) (lf 878301993364799516)) (node (node (lf 11745452171) (lf 134155384815672) (lf 11745452171) (lf 11745452171)) (lf 16980386013) (lf 2056431) (lf 963877535526600768))) (node (node (node (lf 2885787659) (lf 8264898035527627112476) (lf 2885787659) (lf 2885787659)) (node (lf 138001394393267) (lf 393252) (lf 138001394393267) (lf 138001394393267)) (lf 136905372803303) (lf 3195187)) (node (node (lf 10330428900450345582600) (lf 9150593962542034059310) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1035945575395639430) (lf 909834881834975288) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507192107241) (lf 3309941)) (node (node (lf 1466531) (lf 122608700391436) (lf 1466531) (lf 1466531)) (lf 14832672917) (lf 13872528070710259417144) (lf 878307491728326696)) (node (node (lf 91277957943850287122169870) (lf 14765514844) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1585337444088922204) (lf 8657969217) (lf 1080981571400237142)))) (node (node (node (node (lf 1204357) (lf 783718697226534936) (lf 1204357) (lf 1204357)) (node (lf 11289920815357025861650) (lf 294924) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1925351) (lf 3326221)) (node (node (lf 11745222791) (lf 6715398561528040243240) (lf 11745222791) (lf 11745222791)) (node (lf 1581245) (lf 118761349333028) (lf 1581245) (lf 1581245)) (lf 15906726059) (lf 3375433)) (node (node (lf 85837127663781805736280084) (lf 8855446063959214129210) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906611403) (lf 14497054780) (lf 15906611403) (lf 15906611403)) (lf 16846315731) (lf 107212852977692)) (node (node (lf 8486322024707295297670) (lf 122608700391460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 136904298930391) (lf 16846315739) (lf 1008901984982138926))) (node (node (node (lf 2483101701) (lf 864791188308672536) (lf 2483101701) (lf 2483101701)) (node (lf 16376103060) (lf 1769484) (lf 16376103060) (lf 16376103060)) (lf 7315693605) (lf 3490079)) (node (node (lf 7748434236364146507923) (lf 8264979106917989695528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953509409) (lf 14496907306) (lf 35737953509409) (lf 35737953509409)) (lf 16980517101) (lf 3490139)) (node (node (lf 1269911) (lf 9150593986731289870426) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 120959567364166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712114405) (lf 119859854393368)) (node (node (lf 57728186064937) (lf 1004410480989077554) (lf 57728186064937) (lf 57728186064937)) (lf 1810525) (lf 9445872513900345131228) (lf 1080971125167358006))) (node (node (node (lf 10134560903) (lf 1117010363385823256) (lf 10134560903) (lf 10134560903)) (node (lf 66524279136297) (lf 7748524305053594992660) (lf 66524279136297) (lf 66524279136297)) (lf 15638257831) (lf 3506473)) (node (node (lf 12282159251) (lf 9298167911833444024360) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 1769520) (lf 1728707) (lf 1728707)) (lf 16040911055) (lf 3211625)) (node (node (lf 1319069) (lf 105012487716872) (lf 1319069) (lf 1319069)) (node (lf 14832787653) (lf 127558113624156) (lf 14832787653) (lf 14832787653)) (lf 16712130791) (lf 963877533110681628)) (node (node (lf 15771984011) (lf 13154902084) (lf 15771984011) (lf 15771984011)) (lf 16980353181) (lf 1958111) (lf 1080969474624847936))) (node (node (node (lf 13624500363) (lf 9150368772665060474908) (lf 13624500363) (lf 13624500363)) (node (lf 7010609527555859234970) (lf 108856349229092) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 132506789388457) (lf 3391803)) (node (node (lf 3959644171) (lf 7896071254737473241142) (lf 3959644171) (lf 3959644171)) (node (lf 7047012361) (lf 990899676335603768) (lf 7047012361) (lf 7047012361)) (lf 140753663541484) (lf 3424633)) (node (node (lf 10773348921001831055364) (lf 122605478903828) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 990910679371776148) (lf 141303956283625) (lf 1080956280485314600)) (node (node (lf 131403384971431) (lf 15839256684) (lf 131403384971431) (lf 131403384971431)) (lf 1585337444088922144) (lf 17249050849) (lf 1080983770423492698)))) (node (node (node (node (lf 1204359) (lf 1008898681950502936) (lf 1204359) (lf 1204359)) (node (lf 12550824083) (lf 3758489612) (lf 12550824083) (lf 12550824083)) (lf 1990891) (lf 3326229)) (node (node (lf 1310862) (lf 7895990182247599030312) (lf 1310862) (lf 1310862)) (node (lf 1548445) (lf 118758396330022) (lf 1548445) (lf 1548445)) (lf 16846250155) (lf 3162443)) (node (node (lf 121508719730837) (lf 9150512907644345892928) (lf 121508719730837) (lf 121508719730837)) (node (lf 15839346884) (lf 972886384317087812) (lf 15839346884) (lf 15839346884)) (lf 2007157) (lf 123158389325859)) (node (node (lf 57727112241189) (lf 1826852) (lf 57727112241189) (lf 57727112241189)) (lf 51133398278219) (lf 9298289549712696230074) (lf 1116988376039227438))) (node (node (node (lf 4630618117) (lf 1080966172666970136) (lf 4630618117) (lf 4630618117)) (node (lf 65424633258023) (lf 16375513100) (lf 65424633258023) (lf 65424633258023)) (lf 15906709733) (lf 3227941)) (node (node (lf 1243008891726479364) (lf 7896071247040891846696) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 96718788228421268019740704) (lf 107756703383600) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 2072813) (lf 3342685)) (node (node (lf 1564823) (lf 9298240000213807661152) (lf 1564823) (lf 1564823)) (node (lf 16309215443) (lf 120959835799626) (lf 16309215443) (lf 16309215443)) (lf 16980549861) (lf 131954482479128)) (node (node (lf 11342758024) (lf 107764957872184) (lf 11342758024) (lf 11342758024)) (lf 68725987057693) (lf 1056879) (lf 878307492936286266))) (node (node (node (lf 13356032135) (lf 1117024657037197336) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023577) (lf 127553281785876) (lf 66524816023577) (lf 66524816023577)) (lf 16577781927) (lf 3359023)) (node (node (lf 14429905047) (lf 7600878309163263246382) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 16375513136) (lf 1630279) (lf 1630279)) (lf 1974385) (lf 3285391)) (node (node (lf 15101075617) (lf 1004411577682149384) (lf 15101075617) (lf 15101075617)) (node (lf 16443400341) (lf 134155988795496) (lf 16443400341) (lf 16443400341)) (lf 16577880247) (lf 1080971123422527516)) (node (node (lf 15839232170) (lf 1099000917779185732) (lf 15839232170) (lf 15839232170)) (lf 778331) (lf 8658067577) (lf 1135014321366990912))) (node (node (node (lf 1206980094170578948) (lf 7084387479601361141788) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9224227823600260169882) (lf 945863679390810148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9150666052579048063144) (lf 3350935)) (node (node (lf 12550643867) (lf 8265069186607118663734) (lf 12550643867) (lf 12550643867)) (node (lf 180326886834184) (lf 945864778902454328) (lf 180326886834184) (lf 180326886834184)) (lf 7986913395) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 122605479067668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1761367) (lf 1153058410315284712) (lf 819750800632234030)) (node (node (lf 1071961176664227982) (lf 9127100424) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1153045214564941984) (lf 17249018049) (lf 1080987068958376032))))) (node (node (node (node (node (lf 155653) (lf 1135043458626453624) (lf 155653) (lf 155653)) (node (lf 1369129474381430824) (lf 108860778528776) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 942187) (lf 3162371)) (node (node (lf 5301985295) (lf 8855419025868775440412) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311901) (lf 118760812396580) (lf 68723839311901) (lf 68723839311901)) (lf 1925227) (lf 3506497)) (node (node (lf 14698373275) (lf 9150593966940080570422) (lf 14698373275) (lf 14698373275)) (node (lf 13893197963) (lf 1769528) (lf 13893197963) (lf 13893197963)) (lf 7718199347) (lf 3506557)) (node (node (lf 100616656707719) (lf 14966489108) (lf 100616656707719) (lf 100616656707719)) (lf 119311441649815) (lf 2056315) (lf 878307492130979886))) (node (node (node (lf 1597579) (lf 837765192095219736) (lf 1597579) (lf 1597579)) (node (lf 16443220147) (lf 458764) (lf 16443220147) (lf 16443220147)) (lf 1876069) (lf 3522841)) (node (node (lf 3422724115) (lf 7600878305864728363048) (lf 3422724115) (lf 3422724115)) (node (lf 516143) (lf 134151559610406) (lf 516143) (lf 516143)) (lf 1639378441399517284) (lf 3162451)) (node (node (lf 990895282853224596) (lf 9298167925027583557696) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12322920488879339945998) (lf 129755526299716) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1675407238955417700) (lf 107214597963800)) (node (node (lf 31339370061861) (lf 1004411579695415334) (lf 31339370061861) (lf 31339370061861)) (lf 138003542139083) (lf 68727329235005) (lf 864791194952532022))) (node (node (node (lf 13221568645) (lf 1008911876090232856) (lf 13221568645) (lf 13221568645)) (node (lf 1107989974220161174) (lf 882786895388868628) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1099008067021611204) (lf 3211559)) (node (node (lf 10537312389) (lf 8265069178910537269288) (lf 10537312389) (lf 10537312389)) (node (lf 565315) (lf 118760409694256) (lf 565315) (lf 565315)) (lf 7449731119) (lf 3473761)) (node (node (lf 1318945) (lf 1004384089891045384) (lf 1318945) (lf 1318945)) (node (lf 120410953375891) (lf 120960372670546) (lf 120410953375891) (lf 120410953375891)) (lf 8121147447) (lf 878294296783290396)) (node (node (lf 10994736874783047434250) (lf 122609640030264) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 16980353243) (lf 2105567) (lf 1116999922454822970))) (node (node (node (lf 92368171745412) (lf 7084306414808068325404) (lf 92368171745412) (lf 92368171745412)) (node (lf 94905178124558541550665754) (lf 93461709930532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8121098345) (lf 3244337)) (node (node (lf 10330320810210796666888) (lf 9150449847353957941294) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1035945575865442498) (lf 120958225186866) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13577380161132323242032) (lf 3539313)) (node (node (lf 417827) (lf 1062954524547579912) (lf 417827) (lf 417827)) (lf 14564237461) (lf 66528440393785) (lf 878301994170105896)) (node (node (lf 26941189349415) (lf 14966997074) (lf 26941189349415) (lf 26941189349415)) (lf 1827031) (lf 8658034785) (lf 1135020368882270286)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892084880637976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 882786895388639244) (lf 1466419) (lf 1466419)) (lf 1990885) (lf 3244301)) (node (node (lf 1695887) (lf 9150666010240467468316) (lf 1695887) (lf 1695887)) (node (lf 16980091067) (lf 15570108452) (lf 16980091067) (lf 16980091067)) (lf 16040960235) (lf 3260741)) (node (node (lf 51131384569877) (lf 8855301948771138011194) (lf 51131384569877) (lf 51131384569877)) (node (lf 8634058124478159274122) (lf 16375513144) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16443662515) (lf 3408255)) (node (node (lf 8486322024707362447522) (lf 122607492284452) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 9076798001593970114710) (lf 16980599019) (lf 963877534318641198))) (node (node (node (lf 1089541) (lf 1116988373152940056) (lf 1089541) (lf 1089541)) (node (lf 16376103090) (lf 13288128524) (lf 16376103090) (lf 16376103090)) (lf 7047258149) (lf 3359007)) (node (node (lf 12013707411) (lf 7084387486198430908456) (lf 12013707411) (lf 12013707411)) (node (lf 1564847) (lf 107763548586026) (lf 1564847) (lf 1564847)) (lf 1941739) (lf 3539287)) (node (node (lf 1319063) (lf 8265123242996786741326) (lf 1319063) (lf 1319063)) (node (lf 999912930287337614) (lf 1044953873959944260) (lf 999912930287337614) (lf 999912930287337614)) (lf 16980549875) (lf 113262784528408)) (node (node (lf 57728185999397) (lf 12819185706) (lf 57728185999397) (lf 57728185999397)) (lf 9224371956933029675162) (lf 114852675792889672121417788) (lf 981891933365026870))) (node (node (node (lf 4764803079) (lf 1080977167783411736) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558553) (lf 7748515297854340235284) (lf 35737953558553) (lf 35737953558553)) (lf 16040927463) (lf 3408169)) (node (node (lf 3691192343) (lf 9298122875837170237480) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 13556596784) (lf 1614019) (lf 1614019)) (lf 16175194287) (lf 3162467)) (node (node (lf 4362346521) (lf 122604673695752) (lf 4362346521) (lf 4362346521)) (node (lf 14564352197) (lf 15571026024) (lf 14564352197) (lf 14564352197)) (lf 7986798647) (lf 878304192388087836)) (node (node (lf 15772016811) (lf 12819333180) (lf 15772016811) (lf 15772016811)) (lf 15101304989) (lf 2023663) (lf 981891934036115520))) (node (node (node (lf 5033271307) (lf 8855193845887406506012) (lf 5033271307) (lf 5033271307)) (node (lf 138001394393259) (lf 127550328537124) (lf 138001394393259) (lf 138001394393259)) (lf 132506789404841) (lf 3359031)) (node (node (lf 1269787) (lf 9298276001523035996206) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 13153894456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 141303419347177) (lf 3342709)) (node (node (lf 1315073083908046852) (lf 1564684) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 16443482261) (lf 136905775554793) (lf 927848736896958504)) (node (node (lf 91277957943850287122137102) (lf 14967079004) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1585320401457348640) (lf 8657838145) (lf 1135024766928781398)))) (node (node (node (node (lf 1335429) (lf 819747494782369816) (lf 1335429) (lf 1335429)) (node (lf 12550856883) (lf 14495809548) (lf 12550856883) (lf 12550856883)) (lf 1990887) (lf 3178773)) (node (node (lf 13892706439) (lf 6862972514117985091624) (lf 13892706439) (lf 13892706439)) (node (lf 16980123837) (lf 129756868476964) (lf 16980123837) (lf 16980123837)) (lf 16040943819) (lf 3424585)) (node (node (lf 85837127663781805736280076) (lf 9150666026733141884986) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906611397) (lf 134153036005436) (lf 15906611397) (lf 15906611397)) (lf 16846315699) (lf 95668450910254)) (node (node (lf 1384489) (lf 108864469516324) (lf 1384489) (lf 1384489)) (lf 16711950553) (lf 16846315707) (lf 1008913530592428078))) (node (node (node (lf 4630585349) (lf 1080963973643681816) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 14764703756) (lf 1499191) (lf 1499191)) (lf 7852564549) (lf 3522847)) (node (node (lf 1220629) (lf 8855274917277769089064) (lf 1220629) (lf 1220629)) (node (lf 70922862534705) (lf 120957688315946) (lf 70922862534705) (lf 70922862534705)) (lf 1974509) (lf 3178845)) (node (node (lf 1269903) (lf 9298239996915272777818) (lf 1269903) (lf 1269903)) (node (lf 12470512451469747699730) (lf 127556637229126) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16712114405) (lf 123156241842200)) (node (node (lf 89464347790445215167578120) (lf 945860937054306354) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 68725987057755) (lf 9445872513900345131196) (lf 1116992774085738550))) (node (node (node (lf 11208302727) (lf 1117012562409111576) (lf 11208302727) (lf 11208302727)) (node (lf 66524279136281) (lf 115458653700116) (lf 66524279136281) (lf 66524279136281)) (lf 16040911047) (lf 3162411)) (node (node (lf 14429642899) (lf 9150666016837537234984) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 14764703792) (lf 1613893) (lf 1613893)) (lf 16040911023) (lf 3244397)) (node (node (lf 12953329821) (lf 122604673761288) (lf 12953329821) (lf 12953329821)) (node (lf 16443482323) (lf 129757136912476) (lf 16443482323) (lf 16443482323)) (lf 16712130775) (lf 981891931620196380)) (node (node (lf 8633913991695749628042) (lf 14966882372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 16980353181) (lf 1958079) (lf 1080971125838446656))) (node (node (node (lf 909820593553129611) (lf 7084369465202851627036) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 9224227824150620029098) (lf 458788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 136904835899561) (lf 3440955)) (node (node (lf 6107127819) (lf 8265006136212335362102) (lf 6107127819) (lf 6107127819)) (node (lf 7046995977) (lf 1098986069003108408) (lf 7046995977) (lf 7046995977)) (lf 140753663541480) (lf 3449251)) (node (node (lf 1315106069256880132) (lf 1004393986301149204) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1098999269854691476) (lf 141303956283609) (lf 1080971124227833896)) (node (node (lf 855780147877691534) (lf 16376389748) (lf 855780147877691534) (lf 855780147877691534)) (lf 141302345474265) (lf 17249050817) (lf 1117012567442522202)))) (node (node (node (node (lf 1335431) (lf 1080956277062172696) (lf 1335431) (lf 1335431)) (node (lf 16308986035) (lf 107756703318028) (lf 16308986035) (lf 16308986035)) (lf 1925315) (lf 3375385)) (node (node (lf 10738581640) (lf 8264925063722461151272) (lf 10738581640) (lf 10738581640)) (node (lf 2072765) (lf 972885282792177702) (lf 2072765) (lf 2072765)) (lf 15772246187) (lf 3359055)) (node (node (lf 846764701413228692) (lf 9150548936441364922432) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15839494346) (lf 8117459212916736180292) (lf 15839494346) (lf 15839494346)) (lf 68727597867123) (lf 107212852920344)) (node (node (lf 31339370061863) (lf 14497079332) (lf 31339370061863) (lf 31339370061863)) (lf 67626072694859) (lf 2072701) (lf 1116999921649516590))) (node (node (node (lf 2483200005) (lf 1116994970222805016) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730989123407855638) (lf 81367081975828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443580645) (lf 3260709)) (node (node (lf 10537312403) (lf 8265006128515753967656) (lf 10537312403) (lf 10537312403)) (node (lf 106115624304800) (lf 111055640920112) (lf 106115624304800) (lf 106115624304800)) (lf 1957999) (lf 3318163)) (node (node (lf 1826967) (lf 9298276029010826690656) (lf 1826967) (lf 1826967)) (node (lf 14430134419) (lf 127556905664586) (lf 14430134419) (lf 14430134419)) (lf 2072821) (lf 136350381572120)) (node (node (lf 15570641062) (lf 122608700391480) (lf 15570641062) (lf 15570641062)) (lf 1567320846287716380) (lf 115457138689183988937637950) (lf 927848738104918074))) (node (node (node (lf 1122313) (lf 1135039055815114776) (lf 1122313) (lf 1122313)) (node (lf 66524279021593) (lf 129752305074196) (lf 66524279021593) (lf 66524279021593)) (lf 15503777959) (lf 3457327)) (node (node (lf 31337759301653) (lf 8264961095818015064110) (lf 31337759301653) (lf 31337759301653)) (node (lf 5839118407) (lf 1044950569250865200) (lf 5839118407) (lf 5839118407)) (lf 62129722695729) (lf 3441009)) (node (node (lf 1335331) (lf 909832137216704520) (lf 1335331) (lf 1335331)) (node (lf 14832836805) (lf 134156257230956) (lf 14832836805) (lf 14832836805)) (lf 16577781975) (lf 1116999920441557020)) (node (node (lf 1933482) (lf 13289119814) (lf 1933482) (lf 1933482)) (lf 778327) (lf 8658067569) (lf 963883583041880142))) (node (node (node (lf 147336437276676) (lf 8855274910680699322396) (lf 147336437276676) (lf 147336437276676)) (node (lf 1548349) (lf 118760409694244) (lf 1548349) (lf 1548349)) (lf 1080992019110461608) (lf 3375425)) (node (node (lf 14698127515) (lf 9150512902146787754038) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 118760543928376) (lf 1663051) (lf 1663051)) (lf 8255348851) (lf 3219847)) (node (node (lf 88859811120682653817520134) (lf 882810540257738772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12618104422856248672278) (lf 1153058410315284696) (lf 878301994572759086)) (node (node (lf 35737416622121) (lf 9127198728) (lf 35737416622121) (lf 35737416622121)) (lf 1153045214564909216) (lf 17248952545) (lf 1117015865977405536))))) (node (node (node (node (node (lf 286725) (lf 783712100156669976) (lf 286725) (lf 286725)) (node (lf 1369155862660497448) (lf 14496628744) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 106994141370981130044981282) (lf 3219847)) (node (node (lf 1171595) (lf 9150566931048665137180) (lf 1171595) (lf 1171595)) (node (lf 12953559227) (lf 14093533220) (lf 12953559227) (lf 12953559227)) (lf 7315742795) (lf 3522881)) (node (node (lf 51129237069845) (lf 9150666024534118629430) (lf 51129237069845) (lf 51129237069845)) (node (lf 14698504331) (lf 14764703800) (lf 14698504331) (lf 14698504331)) (lf 16577896691) (lf 3539325)) (node (node (lf 127005875314855) (lf 1098983322371915796) (lf 127005875314855) (lf 127005875314855)) (lf 9076798002144061571270) (lf 8389615707) (lf 927837191689322542))) (node (node (node (lf 1335443) (lf 864786790262095896) (lf 1335443) (lf 1335443)) (node (lf 16443138197) (lf 14495973388) (lf 16443138197) (lf 16443138197)) (lf 7315726437) (lf 3391773)) (node (node (lf 5570207763) (lf 8264961092519480180776) (lf 5570207763) (lf 5570207763)) (node (lf 1581247) (lf 882798990016774186) (lf 1581247) (lf 1581247)) (lf 1639378441600868452) (lf 3342675)) (node (node (lf 221207) (lf 9150666030031676768320) (lf 221207) (lf 221207)) (node (lf 12322920488879339913230) (lf 134153572876356) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1675407239156768868) (lf 107214866432024)) (node (node (lf 26940786647049) (lf 12819152934) (lf 26940786647049) (lf 26940786647049)) (lf 138003407855819) (lf 68726792364093) (lf 878307492667850806))) (node (node (node (lf 1105927) (lf 1080969471201902616) (lf 1105927) (lf 1105927)) (node (lf 1107989974220062870) (lf 9932505108) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7449944167) (lf 3227943)) (node (node (lf 1286293) (lf 9298086847040151207976) (lf 1286293) (lf 1286293)) (node (lf 581699) (lf 1044942872669356080) (lf 581699) (lf 581699)) (lf 16175194347) (lf 3490145)) (node (node (lf 2214830105) (lf 105012487553032) (lf 2214830105) (lf 2214830105)) (node (lf 133605092909203) (lf 127557442535506) (lf 133605092909203) (lf 133605092909203)) (lf 7986896983) (lf 783715955829489692)) (node (node (lf 10994736881380117200906) (lf 14497079352) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 14832853149) (lf 2105535) (lf 1135014320964337722))) (node (node (node (lf 1138699) (lf 7600815248872875294748) (lf 1138699) (lf 1138699)) (node (lf 94905178124558541550600218) (lf 3758489636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8121032745) (lf 3309873)) (node (node (lf 10330428900450345598996) (lf 8265123225404600696878) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 963883583311200390) (lf 8560235103986494619698) (lf 963883583311200390) (lf 963883583311200390)) (lf 13577380161132323209264) (lf 3178869)) (node (node (lf 1368227) (lf 1098983321566609416) (lf 1368227) (lf 1368227)) (lf 16443449493) (lf 66528306077753) (lf 878304193193394216)) (node (node (lf 61026049777679) (lf 1769663) (lf 61026049777679) (lf 61026049777679)) (lf 1827023) (lf 8658034753) (lf 981902379597906006)))) (node (node (node (node (lf 1106053) (lf 1080949679992307736) (lf 1106053) (lf 1106053)) (node (lf 32439284424723) (lf 9932275724) (lf 32439284424723) (lf 32439284424723)) (lf 1876163) (lf 3260685)) (node (node (lf 11745222795) (lf 9298239962830412316700) (lf 11745222795) (lf 11745222795)) (node (lf 12685107357) (lf 15838576676) (lf 12685107357) (lf 12685107357)) (lf 16846266603) (lf 3293509)) (node (node (lf 51131384569869) (lf 9150449853951027707962) (lf 51131384569869) (lf 51131384569869)) (node (lf 14832722117) (lf 129756868476984) (lf 14832722117) (lf 14832722117)) (lf 16577880275) (lf 3506559)) (node (node (lf 8486285992611741450374) (lf 14965735460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15101272279) (lf 16980599003) (lf 981880387217866798))) (node (node (node (lf 872488965) (lf 1135002771930857496) (lf 872488965) (lf 872488965)) (node (lf 134153036513428) (lf 13556596748) (lf 134153036513428) (lf 134153036513428)) (lf 7852630117) (lf 3408159)) (node (node (lf 14161191059) (lf 7600896320263237877800) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 108863060230186) (lf 1581121) (lf 1581121)) (lf 16175177957) (lf 3359067)) (node (node (lf 1319055) (lf 8855446074954330406990) (lf 1319055) (lf 1319055)) (node (lf 1071978770998050958) (lf 1098997069488488516) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2007283) (lf 117658683621400)) (node (node (lf 57727112224777) (lf 122608700391472) (lf 57727112224777) (lf 57727112224777)) (lf 9224371956933029609626) (lf 139105067180253) (lf 1008913531129298998))) (node (node (node (lf 4765048839) (lf 1117005965339246616) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023607) (lf 972885281584218132) (lf 66524816023607) (lf 66524816023607)) (lf 16577798375) (lf 3424553)) (node (node (lf 5838675991) (lf 8855446054063609479208) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 118760812396592) (lf 1630403) (lf 1630403)) (lf 16040943823) (lf 3309923)) (node (node (lf 6509830169) (lf 860285394489851912) (lf 6509830169) (lf 6509830169)) (node (lf 16443449555) (lf 15839461484) (lf 16443449555) (lf 16443449555)) (lf 7986667575) (lf 878307490923020316)) (node (node (lf 12550758539) (lf 1004411581708681284) (lf 12550758539) (lf 12550758539)) (lf 2072797) (lf 2023647) (lf 1008911880586788928))) (node (node (node (lf 5033517067) (lf 9297915703657241051164) (lf 5033517067) (lf 5033517067)) (node (lf 102816351084699) (lf 134148203610148) (lf 102816351084699) (lf 102816351084699)) (lf 136904835915945) (lf 3424567)) (node (node (lf 3959660571) (lf 8855274924974350483510) (lf 3959660571) (lf 3959660571)) (node (lf 7047012421) (lf 945863679390810168) (lf 7047012421) (lf 7047012421)) (lf 1153054011731837160) (lf 3252619)) (node (node (lf 1315106069458231330) (lf 1826828) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 16443285653) (lf 136905775554777) (lf 981891932425502760)) (node (node (lf 91277957943849737030778894) (lf 15570821224) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 12987084341976450695200) (lf 17249050873) (lf 1008926176385433690)))) (node (node (node (node (lf 1597573) (lf 864783491727163416) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 11140382732) (lf 12282388627) (lf 12282388627)) (lf 1892547) (lf 3277077)) (node (node (lf 13892968591) (lf 7084333443002902364200) (lf 13892968591) (lf 13892968591)) (node (lf 12953559197) (lf 11140464678) (lf 12953559197) (lf 12953559197)) (lf 16040943787) (lf 3457353)) (node (node (lf 121506572230805) (lf 9298239979323086733370) (lf 121506572230805) (lf 121506572230805)) (node (lf 129757137682628) (lf 108864805060676) (lf 129757137682628) (lf 129757137682628)) (lf 16309182643) (lf 107214597963811)) (node (node (lf 26940786663461) (lf 122608834625572) (lf 26940786663461) (lf 26940786663461)) (lf 136354476007638) (lf 16846250171) (lf 1080959579020197934))) (node (node (node (lf 1409392645) (lf 1116992771199516696) (lf 1409392645) (lf 1409392645)) (node (lf 31339772796967) (lf 15570108428) (lf 31339772796967) (lf 31339772796967)) (lf 7852564517) (lf 3178789)) (node (node (lf 15944596496403) (lf 9297996775047603634216) (lf 15944596496403) (lf 15944596496403)) (node (lf 96718788228421268288241696) (lf 127554758180906) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16980484325) (lf 3277149)) (node (node (lf 1564827) (lf 9298276025712291807322) (lf 1564827) (lf 1564827)) (node (lf 12470512453668770955282) (lf 134153707094086) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2040053) (lf 123158389325848)) (node (node (lf 89464347826474012186542088) (lf 118760075051058) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 53332555816989) (lf 9445872513900345000124) (lf 1116999922186387510))) (node (node (node (lf 13355786375) (lf 1080987063388209176) (lf 13355786375) (lf 13355786375)) (node (lf 35737953443865) (lf 14496727060) (lf 35737953443865) (lf 35737953443865)) (lf 16040911015) (lf 3195179)) (node (node (lf 12282159239) (lf 9298239969427482083368) (lf 12282159239) (lf 12282159239)) (node (lf 1459221259480481796) (lf 15570108464) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16040714415) (lf 3260781)) (node (node (lf 1581217) (lf 882810539452432392) (lf 1581217) (lf 1581217)) (node (lf 16443400389) (lf 134155183489116) (lf 16443400389) (lf 16443400389)) (lf 16712130743) (lf 1008913529384468508)) (node (node (lf 15906349227) (lf 990899676335603775) (lf 15906349227) (lf 15906349227)) (lf 1826911) (lf 9445859000902036996286) (lf 1116998271643877440))) (node (node (node (lf 147335430619140) (lf 8855256896282189807644) (lf 147335430619140) (lf 147335430619140)) (node (lf 9224227824150620029082) (lf 14495973412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 136905372803241) (lf 3506491)) (node (node (lf 6107389979) (lf 8855301946572114755638) (lf 6107389979) (lf 6107389979)) (node (lf 1477237857080344584) (lf 909835981346619448) (lf 1477237857080344584) (lf 1477237857080344584)) (lf 140753663525096) (lf 3506553)) (node (node (lf 1368103) (lf 1004400583371014164) (lf 1368103) (lf 1368103)) (lf 1098997070428668052) (lf 136905641238745) (lf 1116999921246863400)) (node (node (lf 1071961176664260774) (lf 1098993770618060882) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1153045214564942040) (lf 17249018097) (lf 1135026965952036954)))) (node (node (node (node (lf 1597575) (lf 1116985074618007576) (lf 1597575) (lf 1597575)) (node (lf 16308920467) (lf 393228) (lf 16308920467) (lf 16308920467)) (lf 1990851) (lf 3424537)) (node (node (lf 1310856) (lf 9150368779262130241576) (lf 1310856) (lf 1310856)) (node (lf 532543) (lf 14496874534) (lf 532543) (lf 532543)) (lf 1941613) (lf 3440975)) (node (node (lf 990879889489084564) (lf 9150566950839874437184) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129757137682628) (lf 972888583340376132) (lf 129757137682628) (lf 129757137682628)) (lf 13724936103172250681444) (lf 107213658325016)) (node (node (lf 57727649128487) (lf 134155384815652) (lf 57727649128487) (lf 57727649128487)) (lf 104576584825608357357961242) (lf 70926889558109) (lf 1135002774548742190))) (node (node (node (lf 4630683653) (lf 927847081589604376) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407757334) (lf 882786895388770324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638241477) (lf 3309861)) (node (node (lf 10537312403) (lf 8855301938875533361192) (lf 10537312403) (lf 10537312403)) (node (lf 1153027620231151776) (lf 458800) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 7584211023) (lf 3375457)) (node (node (lf 1564815) (lf 9298276037806919712880) (lf 1564815) (lf 1564815)) (node (lf 16309248211) (lf 129755928952906) (lf 16309248211) (lf 16309248211)) (lf 2007269) (lf 136347495456792)) (node (node (lf 127554691580040) (lf 108864469516344) (lf 127554691580040) (lf 127554691580040)) (lf 1567320846489067548) (lf 2105595) (lf 963877535123947578))) (node (node (node (lf 1677795335) (lf 1135043453861691416) (lf 1677795335) (lf 1677795335)) (node (lf 1531963) (lf 134150351650836) (lf 1531963) (lf 1531963)) (lf 9076870068535266164902) (lf 3506479)) (node (node (lf 31338296188949) (lf 9150404811357684154414) (lf 31338296188949) (lf 31338296188949)) (node (lf 6912925767) (lf 1099005860212703280) (lf 6912925767) (lf 6912925767)) (lf 13577380161132323242088) (lf 3457393)) (node (node (lf 303139) (lf 12818907144) (lf 303139) (lf 303139)) (lf 16443482329) (lf 16577781943) (lf 1135014318951071772)) (node (node (lf 15839232170) (lf 14966898758) (lf 15839232170) (lf 15839232170)) (lf 778319) (lf 8658067553) (lf 981897981551394894))) (node (node (node (lf 1171471) (lf 8265006121918684200988) (lf 1171471) (lf 1171471)) (node (lf 35738222026781) (lf 1098986069003108388) (lf 35738222026781) (lf 35738222026781)) (lf 1117020816129425576) (lf 3408193)) (node (node (lf 12550627475) (lf 8265105215404137693238) (lf 12550627475) (lf 12550627475)) (node (lf 58829979607051) (lf 1098987168514752568) (lf 58829979607051) (lf 58829979607051)) (lf 7852679251) (lf 3375485)) (node (node (lf 100617059377319) (lf 1004410478975811604) (lf 100617059377319) (lf 100617059377319)) (lf 12618104422856248573974) (lf 1121531563521933528) (lf 837765199141748782)) (node (node (lf 62125695688745) (lf 9127264264) (lf 62125695688745) (lf 62125695688745)) (lf 876645) (lf 17248952513) (lf 1135030264486920288))))))
set_option maxRecDepth 524288 in
private def p16994 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19e436547038b5610bc2d641c582c60712380c3d916f506460b381908dfb0aac5d84601855a180237dc03716e913de12a84f68deb10bc5c846ef85522f5213acbc5177d094e156827484a3094c12846e1853e2e9a364c15f16ed19a624586688d7b17fc279459387b6164a359c03d16fd05ce0af81728d1310b45ca416d82be05b20f5c2a503d508fe151823e82fb05840be417b82c205ea0f6c2a503d9098e150826283df0a940f741e9854a07a2109c16504250cd614f8b5e856f0a7c15b42cb85960cd21d0c3db07410c961ef83248c5b1a2431646878d121a1a33cc6890cf11896344862482531b2409446298d9218a2351c6c90d451a6636486b28cf71b2434c46238d92188a320c67b0c81184e33d8612801b1af400646b98d7a1ae2308c6bd0c211b7e37086de8d431b8435046978dc21a5a32ec6e10cb9194637086508d571bd435546958dea1a52374c7030e011ac638186b08ce71c0c33946cd8e161b32304c70b0c111abe38586ae8d531c2c354469d8e161a72338c70b0ce119b6385866c8db71b6c37446b78db61ada332c6ef0cc91836377860c8cc71bf433144078df6101a302c6fb0c091a9637d86a48b7b1c442de46d18e1a16f2367c70f0b791b3638485bc880f1b3420346358da2101a319c6cf080d04a631981288c6318c4094462d8c6a04a2304c62d02510036304800c8c0b1814006426185420982132c2a104c9099e1508266873f0f6c1cf437d87ba0df21bfc3dd06fd0c9e1ef832686030b24180433785960cda1f7c3d907dd0fae1ec83ea87db0f641f642c182a22f3a0adc15b05812ede0b38bb6915705a44554bb585522ed215dc5ed0575071e24581c69753055c5d44ba18a2e2e825c2c2c517092f5e2198b86867f0f8c19f41f7855a07da199c3e706650ea61f183a8861b0b44186432d87ce0cb2195c3e706550cc61f3833084870aac12142478556091a124c2ab049109ee154827a84e70aa4139419382ce064a1a4c2d30691062e0b3818a85d70b3c175438d87ca0e321c5c3e507150e261f2838884830aac120424585560912110c16b044107560b481d485db0b3c17642e9859e0ba2172c2cf05c90b9e16782e6870f0f941c342bd854e0af25b3c4cb16cd0ec61f183b0875b0f8c1d643ab87c60eaa1d7c3e3075d0fe61f083f887ef0f841fb43fb87c20fea5bec3e516f92e261558b888c3f1b0c0fcc6f50c3d06460c5819108ae07e2317c62f0251193e37a864e8cdf1bd43374bd397a6148a277c4cd09dd2f560e4827297a71a3c37542bf82aa0afa047c093011e00aa5e8c417003e063a5e7c3d90bda0fba369c2ad01161b4a5e6c14904fe03bc0894bcb810e050a5e4c43b08fd2f1e0a586cb022618ae344862a977b05445de43f387b20fca40ac45308fd131e26484c708451bce37a86f284a7094c5e38817049e20525e3c25b04aa228a129c25d04a609644194bc5978a1c7c12d876a978b097412c872a88f7114c23d4bb98b8217242d9425184a22ee21bbc2d3059a0dda5ddcbbb0eb92f0e2f884b30b692f06424827f10792efe3bb87d904ae1d025dec3d90bda0fbc5cd82b897771f6413f87c491570b4424e842284ef0aa413b41c5891201ac20381c50da2196633d865884a3094412b824d11550946460825111f12ee641b881f049621225dbc0550321116e22d84570bad09d60e48274842305941084bb58b2209da5d9c04300c92ec612380d700c92ebe167845105d106360b38453031909e615482788cab054c04d41fb855a07ea300c1f709a3135426884228583180416044318caa182a16bc03b05ad071e0b1806f038d0b5e21882d68d1f1af43474b77814e00f45bf8b770171186635e86188c3719ec30d4bad882610542cd4bab881610342cd4b6988ba2da25d4c08b013517d62fa82be974f178415b43f187b217a41f84ba582ae0afa5d1c58b0bde175a334c06f0389027e37d86688133027c0978098974302c41a4423d854608f215dc29f0575196e385865a8c4f1b042c6c7030c4d162e2c6858b0845063e0b3818e96d3059c5b44b9f854e17ec1604b9d854e0b022c9c0f107410cfe2c9833f07592e6e34286c78d921b1a15dc151057504961f182a90b32175a091c123025604920b9c42d02e5160e26684f28aff160c2e0857e97331b5431d4b978d521c2c30e4b95835205c25c9c4dd09412e462d0852482df057c0b74b8782be2e1a5c7c48709412e3616282d69717122425046d58dde1b525c4c56101b609120bac15f02e92e1e01c8174970b10d401f82d6970713b427585d69703029c05d4b7f886e05d25bec56101b60e225bdc14b02520fbc316870b0d7d2de605d8b778c7a185e36d861696eb042c03e4b73819e150c074856b16e3188c36486f68de3132c27946d3899a07ea27bc2a3019a151411f856b0cda1c2c37843fd87c20ff2253c5710af2175a251c4a707fe128a278c4f10b8613da003c007000a1b4a5b7c2ad03f11b4e2808210865f0f9c197469b8df61a6a32ac6fb0ca9181e30386d28c8b191437e866a96db1bf432241f5855a07d232bc6450dfa195a321c6fb0c85036606a80d90055034e06b80d300550afe15382be96d713cc21d84f496d3016c0c84b6787c60c0c1974b658ce21c2c37f42b9853e0ae25b1c06100c600aa5b0c167003e105c0c9417182be05c25afc151056d) (q (ReplayFast.packedGroup 6 0x1a6c308894300ea00ac4d6806b0c0e27844c1848b015e278c180494388020c540c682a9055a075c0ea8067128601ea4a0c18d133204ec21682a9055a257c0d781710c7e184464680771282019c4df494393d6043c4e649418276269c64189ab05e62522200c40113a5171e635894a880304ec4d38c8305de27720c6c999007225b209dc9ef1332251c4d382ab055a06340ca81b912c604ec21c843702da18fc200897d1286254c4bc4401934e251c15582ad031a04ec21b85c7086610e420081b912c6057c22981930036011c31b863f1302253c4ab89650c0a0c444a0806d12b904ee15589a7055a06340dc894712c6065409d817092c700f44b88942827704ec4a389a705560ab40c681b90c7e1a3c4c38943007a258a4a7c0a5014e32544a7496392ce2e344ab836312c5261e4d38c831936269c4a3813b0c7e171c4b8898193a6254e30c89e706c60d344c389f701c2029c05c45c79392254c4dd8363138d04ee4a382ab134e0ab40c68195193225c40b88947193218fc347813b134e320c5c282f1130104ee31e86db13a6146c4d384530baa171c2e8843f02760d7418a857d09e611e209dc51b128e04ec1188c7706e904ee15589a7055a04ec22981930036320c15485d1069a0e344c885630a4613e411089b49323171c09883fb072d251e15589a7055a06340dc895f13f2251c21b82ab134e0ab40c68195006605c44a38033132227e421b863f0d1e2e344e9499186ca279a4a3c9a705560ab40c681b9190626544a3899106ca26724fcc2ab134e0ab42298193193a0d9400c8c9f045227e264fc2a9055a324a64ec9d3193a326664c89a6993b269c6418c9b85e2277264cc2ab055a06340dc895e992f15dc23c4c9585520aac63b82210a1a27da4a3c2f1128d324e0f081d9137f124c0ea495385560ab40c681b912a6320c17889be8cb3122c32c81c6992302b41104c8f8db6148a2c0c3670b013236035807699170aa41568c89893a26de03981d4936b140427f89b7069a26d24b8c033006225c24f1c9eb0736278a4c1c9eb0216260a643c0a709fe0b2a642c3df010a04a2641c2ab055a320622e805b032531fe0208439171a1a44320817498fb015c175406f80de122c1804c7b8d1e2e3263cc63f0c2201ea290c63d0db6148263bc2a90556145e05885170441129636a84a498eb05b4639c46900ed2e4e493825511ed18362138b928c0f01ac03d44698c1a18ea201c6390c0e18ec36a842d09ba1284201846898e305d4637c52318db1b6c31e4c6b85560ab40c5c05503150a8615085890d99145620a82e90a2907de0b4816703ed14561a3838c8a2314542884c698b1216b2285c21f0166142c1184c2d8056023c6164c67807a05b229cc5fd17b114b6296853909a131962e0838a98c712d40f04325810a0c92630c1530241317e0828599075931762fc857c98b7021c044802a98b303bc2c48264973f055c5cf46d187760452339c67307be12fc3684c578776303c33c83ee98ab034c01582170489314e10d827698a3055c14982bc9883095462047098b121c2211fc255019a151411f4c4f81b60e32626c58716f5312e0a780e89893150c2b44c41819a3102623c8b511ae303c4364c45808a0192621c01100320192620c5e50be7053c2f945ff82ae17fc5ce4c3f852a17d242ac85f076a2152062c3d1018a02fc0154c3d89ae025c19845bb812216ea5f0c0f704cd19fe339867e8b7305445f0448387aa16e2240c4810812120a61bc4d7186d1a862c385ac81f31a8436240bf81f202fc08f4c3b81b60e2a5bdc5df16f530e616982d1075530de04b81fa986b0c1c08183ae98670c0c6194c0998121a7a619c5bf0b860ebc09a832e922316242c38910986318ac08a4c2d83962dba1d0cc2d074130be15086710c120994065820d048930b634c867696fb0ce45be4c2b88ba016c1754b95812e2e52614c6130d210a9e15383ee984f12cc2794c258d561b0a611c5f10966160a610c5ff1749187e077861e981b127c0f0461f850630322fac1570be903ae1f9861f01d5307e30986d8983b15642eb4325898a0c92288c5110bad07ae26281ea98371a1436383f29833181431b8174982f0a142f082b8982b1b0c609c69505f130462ef83ee981f03bc606c58904cd302e34b86c498131aac1bf45f387e6187c07440c5818a047a1e5c5f307962f62603c06301312f5615b8bd501d130160428326980716641d844af895e108a600c2dd0a9e2ffe068837e97fb12d42784bfb8bfa0f245ec4be9898208045f44bf981162fde0e48b6e97d32fa45ed84e497eb0c3418d462b8c561c1a5f9c1d503b92fc6045865497df01540c74b7b96f60fba5f6c453031d2fae0a98be48b770c1403a44e9820a16641d744e389d216ec2714be982922f9e2f582b897cb023404d4be381162dba5f0c5ed05712f7e0458ba6978b17b45e24bdd897e0b741934bdb8d0e1b925ecc15907f52f563118684979f0b7417c4bc584ae0cd25dfc3ef0d8e1b8a5d8c08b03922e9e2668b6e972b135c5b741ed898a07b25c8c453176d2dfe21f845108fd0e7e2c3839e96f716b4153c6e90d81056e153815a8cb3196431a4b7782aa2e72319c05100a6050a006c00d0c652dd609486ce96bf132c19845938b0e164a388ca69086a29ba387c5df0e1b0eec1f7470b819e1c02384c2670cf3) (ReplayFast.packedGroup 6 0x21cc100888c920317542e585d30b8627dc677840b09b123f646f890111fa047c48243438b96173420f8519068600aa48dc41719e523e62ea85cb0ba6170c68248eb9272248c10088ea91cb239448e891b181223e202cc05905d1341e23388be9a0b116c0c94cb185de2cca146c215051a14560998244899313242658099176a173426385151a06316c6584cf9825a33e25b2cb6518d11c061db80f10e01189e1dd86270da1340e19d838c9a031cac12a87a699ff01740724cfd9512065c54f43fd82b20e541fe411f85ba047c1f94cfb889a11f208fc0f9180902fe1e88099013604ac05f811f0086316a67cc139013533de19d838899eb032c1c64c5d872a14dc62e4cf3883a1362241c5cb0b86120a678c3d102451bde0b3816b0485188e31186f708ca15aa677c44d08f133b629b857c939b134c4e6421d843a09da1c3c2d3059e0e1a675c219048933a61e083fa99cf170c2e6852b0af533962e185cd0a5615f2671c43302e119660b48167186507be32c81ee99c32d3459082ef16610ec61d881330719302604280d1181118ae2c380f10b5618ac0894cdf8b12098a153c2a718d1332612d8c4c98130b742a78c0886730ce41cb45f38bbe17ca584cb0919922be2551c34d0719067e0cf8aa286730ce44a14aa3951a065c55141a98cc618e20cfc1a9033e298a66ec2151711336e06d824899b32d6c0d48a90978f2f1c1f746278c4e0fba66bc221046118ce31980c499ab28dc2b38a3a981330241934cd38b9a170c2bd490784b6093448349eb93d62a325cbcb9701d133461dd82850669333e13e82328dc7178c23284df0dc62f3a666c14f197d2c9e0bf81bc955f2abc1778aac93cf279c59349eb93d629e2665c0cd0be533261778aec847b033411e4cc78a860dfa662c5e907e5330e0208b8c9983151412a856a997f17a461683f2994b17b42f9453f8a7e329265ec5e90be52dc60748b710ad132ee06d82468913122431b46e38cf61b8a65cc1490dc30a143704cb7807232d464640038072000c65ac46902e132ce0788c310d41024e174809303e92e86650805b174132c6096809a995f0e5c1a5838c81ff03fc5b14cad8bce2f52655cb0b09ba2c22654c25d108d329e40e88bf049a22a2428c85105ba21325eac14d17a9329616c84449947014c1c64ca180b6063a250c2b7094215aa64ec847066a215a64dcb4d09ba2d3a64cc225088932562a280cd16e9322e2f2814f07e532160a88b9c9907304c34f46938d521a4a63dc5c30b9a14d423a857a98ef2f3c636cc0b07e531660ac83fc989f2a3426e8a8e989b05345ce4c4985ba0dfa19ac2c117360cd25cec5ed18360cd203ec157173901e6308894a800701f40018078975f015c5d74c3b80ce01da619c08b03e930b636286df09bd305e45f8c0f91aa096c40e4be983e6136204ec15301392f4e0a9811c976b015c1744ba189ae27825c3c0bb001601ea5bcc0a5136114ee2e585c30a751966164865896bf07dc61640eb829e03aa180c4290601147e217851e92af00e44ab44038352100a59ac3b518991b460a586d0962f17ac5f44a09807a05c24fcc1b913f1061606b81848e631584398470f85063162334c149182d0b5e0a5870e858b0b1416b416382c619a2359c15f0d650cd62f68334940b02345af412b825604d404d4a03860a02441964a018ac230ea4fcc43d0aee20524fbc44d089e175a4f9c15f0c0a18dc0b6423d8a8a08f24f8c417081e11e228ac01b01aa14524f7c4950619278622a82e8830b0614123408982a602240a149df93de277c4f082f31645277e4ef8a0293df27bc4ef8a0093df278458b49eb85de2a024f3cb3705de2d6a4f1c44902f5278617a82f11669277e50482ef140927761f3808d02851cc662780db069e0e2a397c72f0e62108a4e9c151029a21624e6c4cf08450ebe1e0830318660fec095812f075e172c19745b38b86172c2d949c982b2026a4e3c08d137f055c04d49bb8a6e15fa305c14b02250206040860b00ed26d62f28c4893631404108448b814e122a4d6c6a5059525761cd895d031926ae6368170934f01546224935926a223a4cec10f00f5147e2d0851e933313fc2914935926a0edc49d468980721a224b0c9f105ea0bbc4ef897d12c126561f083e5072d26462168b86930f0f841f28537072d260e5e98b8c9303012c302497d87ca0f9c173494780e612741864083807e251c5c240818102020c302497987ca0f8c4b14971848a091c10c81870845251e4a3869083d702140f5496d92c60de24b3c05500c925960f2817a92c70b4c5d042e780ae0b9a4afc16703790a361468bb492bb101419b458f8b1e0ea24abc10916f205d24a9c1e3129f07740f0828903a9252e03680769293303c2f0867f056d251e30d80b88a7714ec2da49438ac2313a4a0c19702e11be621b850102e2084404f86368c0f02ac28283368b8f321436744a18d0e1be2245c39b066d1226321817a827f04fc098809a880301040d7c1af02e10c062b38522835f31ec31f418d80da0e6c180413b882a064a09bcb99094101d603a813b1332269c0ca81a9035e171a03ac13b00ea06344cc842d02e218ec36a89b10c1a122424389ad1916278203ac9f312da04fc2008311062a06344cc813b085a269c15582ad16c2059c09b894118d601540228195032605c420986370c7e))) (q (q (ReplayFast.packedGroup 6 0x30ac0fd84d71a11023e0fb802b011e01540fd46e39496296a285c41f0842142c01544f7897e1b8a02cc41500b10476097813517a604740618c5a88cf119c27b48f382a223ca602c5cb0b7e13ca351c0b51799197e0f583250d46197a5f4c4770bee13d25f2c45108f92946243860c90c32184436820110c9218e14088629497292c1778a5097b701cc6448c5300552f2e43288c3050622b20c7c1f3031d23a62f485df12511dd647487749547227c10088c0892f125c5514bc38ab233da5dfc55b19d508f612a823c974313146024b9b8ac232ea040c45d194101a60348080972712ec2e585c3053a14f42da4b8380ae328a5bec457174129de67c824689d713ac53b4b75953a066453e40138026006c032444d889a10fc23e4b0f833e2c3a00ac015003a01925b9c05718892d9602b89e083372a2454f8a3315662d34216819b196d115665e8ca5117d0ca622a83291769063e02a818e961f29ac56b819b152d0a5614a8c2095fb0a745e14a2784b22162474ca2703fa080c47448a98bd22efc27247758eea22f240ec81d102e080440948a39146224c10088a8959317a461683ee9547115c5f4400d809e00320c7c457031d1c46388843708722b2229dc4b70a752a6e36d8a9389fe149247ecac311fa27f253bc44d087611f2513c92103fe238a4b8c8b504fe21b23bac8cf040222723b5c76b0eea1f540ff87848eeb080c0fe87988ed71dd43b182010ed524fe4a18396923b2b1c63f8a6c922b27f456b82f5158524060358c7491ff10e465b48fd85e22b2a406cac315960bbc56b47b7901a1eda43ccaa3072d1ed63da88788f6f344448e47b584b61ed2384c7090f6d23e607883b70c151fc62168cb68eb31d641db87f08e131c2412d8d0091ef240c126885691e7306c15d48f18bda0fcc5cd85b88a6314c42bd44e18bd613845ed8be691db1bdc4b848e583960772406cd11029a0524406433d867a0e5a13cc1c901f60a3c13c487990f20934408467985ae19e430f47b78f6e1d0228ac5150465236614e81e0911b12d4482487582d20762439c04f02f9214e14d80c719e11c362ed870c90630e3c5be480987ba150c5ba47d796ca187a259c4b309e11e965828b510ace2d322eac15107e514561448cd684ef172c2e68289042a145413b453b853a14ea264c29b0459049e05a8232817f13ac446407d824e01f405f84a182d20a6c0ec411d853602f408e40bf82a612d41e880bf059a0c8203ec12717f601f21d8c5cb0b9a0ec203ec099024e173403e8bfd19f206e4123407d8132018409384cb13c206542ea85cb0ba6170c25e85cd11f21324250807d037a2e0c239890519f207840ee8d0319e609f414481c302023224687814506360c7403383b306d20d4c1b58231041a1f5c3da87a501de098433b8629022a044c01b80770c1e184430b863f017205b40538a928faf20dc416884f1812214a3dac80b049e20223d2c839049e20c2384cd01049e1c92250c4c90132018447c81270996278426d81950e1212d45fe890519f2078423084731a0609f45878a2714ee2a6c57e80390866000c027844b02e218dc31d86430cca05f4105854502921282384c0610996278439e8bfd19f211cc38444c9824e12d42e1807d0132018447c81270996018c25e87b50fae095412d887511ea236447887a50f4e051c2f2811f037a23cc23984c88faf026409389050fae103c03084cb13c233e4384ccf30e111f5e04c81270f6a241426d81950fae082c331863909e2018426589e1032a11cc67c8d03144e29dc58788478072338a3ebc4f1029a179c482806300ba1184239887316e6078426480cd04fa313447f47b58132018447c81270996018c25e8847037a11cc3da87b709922394159824d056a23f23dbc7d9049a1eda3dac7d7049a1ed2423c84711d70b44166831a90e701740f0827d17a9211e482806309e211cc2648709872e2c12093c099024e2234246806112be1c240de88f90b9a33e442342a787760a9a423cceb1a3212e44e641278b8601f409382d985360782080c5d50ba6343c16c8bca81ff040407f461d82b22f92093c12703ba07841448d0f010e272216cc0711a1d049e48280990b9a07740f084970512343c012808711da049c4238709013604b41238ceb037214fc4e6412791da049c0ee81e10512343c043802519120a7413e8497120a026402e84bd0b9a0c7418d809b076605140968c9d0c3a23dc675870905b2273230ecb930a8a033465680e912422434494861d07b20a82093c1e105120a7413e81dd0386026402e88eb10e6344409388ed124e245449f82b518ad23b60ee81e10512322418e831b1a160d7464d47099202136422b81bc85f331b417c412791d634444398d051a2617a44768cbd1256243c093870907e53476020803d149d346e2f382b69a330b3c68c48f791ee242443b8cd112053466168891b1a2f02341964823849e208a689cd13124d2e4e2f285e7124112862f384a0908f241c6828835906a093c4234907920e2e4a68ac33d0711344e475887319a224fa476c20119a223b2688c1510296053c4054185830a3152687c49703a934365038b2105e22cc2685c43f19dd342622a82e49a0b341442d487390e6220a682c849040220b2681c39719e717341c68d0305a6131a48ec845028e21fa482c16903b9223621d8cee90e7) (ReplayFast.packedGroup 6 0x2fac67c82f908d6310428985b5114625c4259821504910e9e0bc80f909220e9c02e82db03c209f4278881d08aa144e2f2814f05f233242da44b388b2158463e417980ae01940218015074e03e4040805d05b60b3c2f78179092212cc17382e9081210545cd82510a26179c40e8455114614c445c8769117d179e2fe8d048a6303342a2814d0bce14c2289c25111a222f440d88a70bce05342a280cd0a2633c2259c61d0eea234445e881b04b605345f584b30da221ac46988c9050a32b45cd80cd114d05e62f780f902b605e44e388d100ba0b6c46287690bfe233a3b4c4650ed105e604080f902b630fc2f781ff138e0b9c2ff8857127224ec2ed81791736240a3b4cc83174117be1d380810bde056c0cf889c8bdf015c032804301f2020402e8491113a227c40988970c3a179c12d814d05ce2e6c4498545019a14c65b8851397aa146c6674491874e02040cf446b8bd2119417c4455954623521d3c0f900ae114464e8bc9074d0bb61dd814b16f509b62f785308337126c13681d481f325f402b82cf03362ecc07c85f70ee613d42798577175e02343198491002a11ac04d81310a2208c207cc05701f202344df82ed17ca102c21d83a78ed201921bfc3a706f10bb607c8beb0c3a1edc3ba819b0102067c1c8881d0102015c02e82db05d6207c22c80cf14ee228c424854f06fe329a07cc0570336020416d8baf05da0b9c1c9805d173e1dd4587881d029e29dc45180cd08aa093465388971172331407c8ba08337144c5cf819a8a270b3c2fb877309ea13cc2288baf18fa023431984910a251dce2658b648a2717dc00a8cf9013611ac40881310a260afa0cdc05700ca066c5f2840b08761da60088403851207820cdc05700ca011402185630102100c587881d033628cc5908b4d1512295c0eb842b000602dc4ab8b12891f1dcc3b082010ed11236246848f0bad216e06682551895216625c84ad084521560e48548909f1344211849316dd1a2629a844488072d3c5448b4d1466100c34448498a9e033c5cb8bfe907b32241448bda906f155468a430b81220c2a40fc8cb1136080445d42ed88b2155417648118aaa0e2239fc50104251cf6167816708ba1cf45b4430b86160cba39ecbbf08451b460678b97189919fe04581fa8c67023466345f5982a33122dcc5f9072631622dac4651a0d16ce2b08cda8b2f07442cb827a8a9b105420684788a77010c02a81b900c914b627f8c70822b03bc1418114899b0ee4659401180222fca241c06d1339031624184bb0189098633f82608907236406242bf87ca307214cc415081a11fa062c0c517e22042062c85f04a62164062808b0b662dba13cc51104410316062885904a7022c4e440c584a6217c062827907660eec42a881101fa3182062c0c507d209f42dc8293109109e6266885b0bd2170c14c83ef0d961a1c13c82bf109109e6129885f018a133442d85cb17ce19a4140881104f220f215fc5c317490a660a5815110220afc4244253818a133442d84bd053214b4129849f115205442fa884884a7094c40884830533094c40880c507d209f414c85b91091094e0a580c5099a216c2f485cb0b8612f43a0873d0a5a22a41f7849f0d961a1c61f884917ce09f45e082530b6a143429d84d0818b03145c9885e818b133442d80c5103e080c5d48848818b133442d84d7109e031440885b318660b5c36086e90b1a1afc2f483df097a078c39f817f106e071441e8549851207620e2c67107761624077861f05060a8463487030da215242a681c48b67070c0e48679107903161f485cb0b862ddc13c8849107a274c06282810b1230945bd40c5899a216c0458203103e21642e585b318660604062852d10bd03161d987410e7a16741dd8855102230d407e8153018916e642c84cd10b6274c2dc86850d8e33122d9c1c310b2174c15687410e7a07240e5852d107a217c42a8679102203f404e81530c6514b625d83b30e821cf429685b2984b127c16c45fb837202fc0fd4595920e216a233c04318490af615180cd0c590a5e2fd8ba4843b165410e415782ae0a1c15e415582aa0a5c15e417982f2119a4a0c0ab1281348623784750845347e18c8bd30641346620c841108f132a612c8ca8924f216c12b89269a27104c20584789a23155c1224c09872a15fa09bc433026e211a03cc847007201e431f4161898a3022006c16100190b961f283e705c9342e0dc89a6935710dc4d58a929a1313fc19b4489891205c2299c081012e016a294c5330a52108a682c4c709e9047608e865485cb11441724c31986216aa681c157057934060ac83f899ef0d7c1c44cf388a231f247bc8f7124133c6468881b114e09545b84cef8bee1bc2675c32b065a173409c838c980711441c6458f820a300a1e2c3c50b1d338e2d68cd7893e0c6a663c4cb065d32f60468330997733bc23c84510661156622785590845328e0d68a08984b02bc01549418a0a0842257c43912810dfe6628c2506fd12ae25584ae994313345f4405b80b63282235c47108d6108a650c45d05d10e2e2ae838a993b104c205847e98e310dc638450f8a26143c2eb4c758a12141c2eb42638cfe098a2c1c5f70b0507b604281ec98af0a1447c4c53887611e2479c5eb11e515462a98551084531360678cc6985b0a646104c1b8aaa0e2a5e9c4910619292e4fb847883ef)) (q (ReplayFast.packedGroup 6 0x18dc32086a505960cdc16f82e10c6a0bfc30242d9844a0b3458882d915e10c5e18b8ac4844f2a245a58323003e0b3400b82d105a601940ca83d5163e2ca41cd837106e6089c57086070d4e19040b6803914550b665628d0305b10f561918017003e01940ca83cd887210021c9c1a515890c5e166831716210c9e2ef862686470b341678d0c856309f4158829702690c5e61082d9856204d215bc44b10e50a463dc89430fd90826628813483bf0a4407d8c60826b077c3e882cf05a2345c3e481150f0a021426283d9026a1f6c15282d303ee082413087cd0e9e0edc0a583ed0d7e1a74304832705ba0c8c3e5426183ee009416683d51a3d082609a87db03ee1f3407680f101ee1d3c3dd83d5052231820efc13507961f6a0e2c4b104c104d609a81b7893e23aa09ac1c50fa2177c09a874f036e077c07e87cd076a0adc2d482090e090ade0ef81350e9e0b34169851b04cd082636383ea83bf04d416c41c5826a1d3c16682d1079a0c6209ac1b7022a1e1415282cd05a204d43ec82b70bb6071418b87d103be0a0c10486cd0dfe0c6c18c849f076616b2104c3db07be1f341d787c883bf16bc0db82d305a21eec2c787cd01e204d43ec85db056e04543c282a5038a0f6c2de81df0c5a0e4c10487ca87270b3c169832392861e9c066872a836f0b441698589036d0c5e0e281350fb2176c15b81150f0a0a9416882d307b2052c1dd83ef0d7e1b1c36782a1036d071608a8785059e0b4425e84c506561f2209ac1df038a1f442ef81350f9a0b143e581150f0a0a943808209819e1caa0efc1150f0a0b3c16880851a2e1f2209ac2c50f9607143e883bb0bbe04543c282a5059e0b44169858f07861eec1d48c3901de172c09a83330f920214385872a838b0e541e48392822b08245f88ba90fb6077c3dd85890e9e03bc19183170faa177404b87c9097e0f7c38c81e30586094c3e8814b07760fc45e386bf0d8219c4150858d0dd21c3c2a08115038a029401b87a700d230ba2d7c1470e55077e5f8820917520c8c3ed874f05a60b442c787cd03920a2412987d103be052c24f8b3486472fc41048ba90fb61d3c13e82830f7607240ec431784122fc45d487db0e9e0c5c1418bb10f750c5e5f8820917521d3c12987d102962f7c0e187db059a0b4416986790f76163c3e68cd716690b9e17383170ebd082661f8209079e2fc43a783cb0fa2098404b87c901e20edc0a5849f07be0b3416782d307da1afc36585af09621f5425f85e9197e16c459589d7163a0e7419182dd0d9a18b43e5854119e916c61db82cf196116be1db82d11675098616682d104c1160e5c98bf882ab05543a545338aaa0e32298c2cf05a6033406784e58f5e10964a187e8878b127c27243a7874e1ff42f48800874f178c2f287fa858b0e441624317862e1ffa1d0c7fb076e1fca1c9c2cd05a614dc1b843878e96250c3a94317876e1fda17ec58905d90b9e17383b907761fba173c757076a1d5216cc3d10e9d0b162aa8386856f0b3c16985450a861e9c4a187ca84cf031c1bc426387920c62130c3cf062d096616682d107a20c6211ac55507260e1a104c7cd03ef0b4416983c4812f135c04b41b78f76161c2c787cc812f0b3c1688097066505e616782d109960cca07ec0fd187105d6110822c81f305441408b34818b0b341688318815314cc5b7402d83ee12d401680f903ee13c41308b7f064100b616280f903ee0e9c2998ba703862da41318773046a016c5fb817704c2136c0f1805700ba0b6c1d982530c6613c432a817918461af403282fd08c22dfc40a87b70bb200b40f0842504fa2d9c13380c5015206dc0ba8c7f0c76199410482b70d021a5417b40a98f6e194c325864d0ca21b1c33886e90d060adc1048661013e02a4487887b0e1a242a062cb89041a031412e8259101620e4421870f01de16241d040c5818a244412b8883121e247c38780ef0741099e13382d905ce031412b892a85cf097412c884a85b31edc16c81b684cf05d463f863b0daa128c59240a98b12337c13385ab015226c216cc6530c96194436386710d060fbc15b887f124a187c48542c581f207dc1d38533174e098c13084db03c6015c0328043008a081c33086670cc61a94347863918c600b40eb84f1102a10f40b6842506f60b141c08b8d147e29fc6438a7a858b29f454a82c51429098e6158c3705cd098625a858283ef07dc5f2843b01f22ebc5ca8c371722114463e848117120784149827d11b20b641068cdd0386118402e82db0b721edc2d78261040617d45ca81c310fe2494298890a84c31edc13087b710ae248449d89131112095c4a4426184c6245c42e888f125203bc1308bc484c716c4440880f10fa2f142c482628b63177c1dd83ef0d7e1b2c33886870c3e20ec5e2890c8b5f1edc2d788cf10da235c62383bb0cee1b1c16088be8b5f17d445988d310d614c630f8c130ce907de07c808b03ee015c27a8b6901b6016c5ca8065008a010c5c481cd0e7a14c4119844103c114c60eb8c988a270f3c1bc44f5986e27840fd44918b6216bc2eb446b8882213a22ac2151a210e9e07c8057186e278433f417989e613d42288bc882af12cc12340f981f2310c0ab8293192503e60bc80f90102017424883a708d60b9c5cd84b5103a115462088a288d70e9c25a817901f2124422a85e5103a053c040805d05b6) (ReplayFast.packedGroup 6 0x1ff40ef879d022a2ec40db404981ee049c3fe81df0f3a04543a0814f0092068c101877703ce2e742c181b7855e03dc02481b71775079e07b81270ffa077c3ce8115055e0124384817f172619fa0efc1e301ee012461f8135034607f41008777100201f40e2c5f1184d068e0248c3f026a17b42ea86cb0d0e03dc3a0814f05720aec13e87090a7a06dc1168215177503de07b81c5009103de16782d303ce250c09380f700920b444f88ceb0bca07dc0d18c8b07d61ccc1db82610e39068e2f283d903ee0b3416782d105a61b0c35f81f913be01740ef87330e4a068c39d872d0546119425f8b47167a0e7436641df83ee0b44169885b0f5a16bc5a38b3d07360f3c5a941278796012207bc23d00920b3c16981270fd2250c3d7873704aa03dc1d387fb036e1d5c3118737028e0b3c16989430f5e033402482cd01ce02d429e851281ef03dc0a3814d0eae30b409a40f785a218cc3f08255019a07dc3f783db07aa099c336823f02ee1b4c3ca80850c1203c407b87570f860f4c0ef42678cfa099c3e18291036e1d5a148c295026a09fc68d42678b2214f457e4259859e0b44195423d86f6079e024853d00be012416682d3079e0e5c1b841b787a60b34169853d04cd068e20f840f083a105c16782d30a86151439789430e4905ee1448215045505563f280970f41047e262811e81db0b3c04b8a050ed50126024805f01da09643ab4127859e0b4c2a1854509c9044e1ee83db0fcd03d639680cf0fb903b602480ed00be1ffa076c04900be1cdc3fe80f50f2a04243f08085098a03b2084c2cf05a2345a07ac531022a0a1412d8cad00ba0262079c25b197103b62ed81470a620f5416782d105a603cc3f783c318720ea407681330b9216141c688090fd103ce2ed81470a620f5416782d307b6161c0788129192a1b3c3d785430849017e16682d104c5012e2fe84f28093012c14880490a0a017c10483bb0bbe052c1f786c10b1a0b3416882d319a2096c3fa858f07861f14351837880bf017c13e83bb0bbe052c1f786c10dd2161c0db85ac80bf049c02f40a3859e0b4c3d489430fb9017e1dd85df02960fbc360858d0145012e14880490776177c0a583ef0d821634282805f0e66161c078804b0147315c47c813504fa340a025c04b050a0822025c5df0296012c313405f859a0b44169858f07861c9c1bc828301de02d4089404b8776177c0a583ef0d821ba416682d10212338a024c505059a0b4c02480a30e39012628282cd05a60124051875c809301240fc86c3191501261488505059a0b3c16980491286012c05183e90ea6033c625805d072e0c8a025c25b04110126024825502aa1c22024c14f0bbe0b34169804b06f20ecc1f786c30de6012442d83d10e95012e05a80c701ce03343a54049829e177c1ec82c3059a0b4c337804900be03cc0668545047a330411f80e70ad2059405284290346112402580b500622e041bc86150766190c04f840707de278c0bd86bf09860a82079c2cd05a61d2c051c0c707a20de202fc5030a3a15a2024c66f029e0b3416782d30092039c066874b018e29341788a528093053c2ef83d905860b3416980b500620de41d983ef0d7e1b2c02480a30176185404f80f305e603dc07a817b0e2e017c302417b8a8a08f439f856881e70b0c16882d30b1e0f1c3a687130e9603cc4c0823e80931abc1d9803105a20b4c1cf82f30b1e0f1c3a683870e960a842b5823d057a08fc0f38447014a01240d1817b0176186432442f3859a0b3c16987ad19820bcc17a8b18852316d418b82d105a60a4407880ef0fee163c3e342918e86053c40285e50b6a0ecc1f786c30de619bc0fc8505059a0b3c1698291016a02dc1bb85b906f6250c3dc8255047a216c66084630b62140417982f50a4a2c644d686e68b730fa41cb4291829e17941d983ef0d82163436181f905220394305805d04fa0c8c1b082328b6b1d0c1488805029e14141f482cd059e0b4c1b88379016a322c36181f901ce095449f87b885230b3c16980cf019a0a422d8c5e5059e0b4c2b489b50a8a0a42282c2cd05a2141418c45af88ca1eca2d4c2cf05a61df44a1878c870f0b3c16985430a8a0e1a29dc4c50b8d14161af815e896317b42f087fe88d31e5410087fa87e316242c387c087ab0a7c15281150f290e4e25f84c10fc2025c3ca4337897e2b2218bc3d1079e1d7a180c4c10fc50b863df858f0fcd0b662c385e10b55089e0d782748427097c10941af8aae090a0d6ca9b0dad03ee07d827282bf2c14519815f035a0c8c00b801f00ca06bc0dc803b00da2b4c54f8a8900ee11a425741ad85a206b456741af859e0b3467041ad82be0b445428439008206940d7415f859a06b459782d914fa089c1b682cd02be0c8c00f80171a3a293c170863718ce065403242e185a60b3459480ab0a0a0b4458f82cf16360b0c35282cb05c218140368a2a835b0b4c1668b2905b229f41688b1f059e2c6c19182c3086e0b7c5278af1060205bc0d68b750a762cb2180c2d3059a2ca428283230c6e18f404f86db12820c0411b8b2d0a762a7217fc15f062d0b6616682c3059e2c6c1688b1f05a62ca453e8ae105b22cbc16f82ff149d0c5e01c806d18310bfe16982cd165213fc21b822315e20bfc29186ed0c820e4c0b742ff859a158c2b38b2d062e27c216fc4ff086e057c01e86b3014e)))) (q (q (q (ReplayFast.packedGroup 6 0x1fec01282f10be632944018c3f0269007e0628017803e005c0328098819f0bc44aa40cb859a2c22062c0c502121f8c062873b04120b3c16989430fd6057c065805f0ff617b40a6811f02661e62065c7eb019e012402e80cb072a1fea065c025194903160248477004a0b341678b08804b057c01280a38092158c16682cf05a620342bb8adb14d62b440938ac2804b082401280a3018a1c7c0fe8722818b094c15780a301da0ad41598025083e103c20e8417059e0b4c38f872d0e6e06cc0d8824b05f21c9416e80ca8147031412980250146031404b872d02f21cec045805d05660124158841f081e107420b82cf05a20b4c39b8cc50d861afc34a867101ea11840dc8bcf0cfe07d43978b930762070c0e487430e660fc45f0872681eb0acc01280c502f21cec04b872d0e6e331436186ab02be012420f840f083a105c593872518020e4439740c5856a0acc0128049083e103c20e8417059e0b4c39182010e76281423b872d037a2d844a1872f023e2fec39b40a3804a012405180c50e75032e4a1872e8147057c15a82b300920ac4012841f00520804391808b013a1c740e081bb0aee05fc42a8727044203bc1168231053a0e5405a87430e6e0eec5e34025804a026203fcb9f026900960248b9f026a093403f841f0052007c00b8065019606f401280a301ea2c9c11087b30a0a17dc5ef84ef03ae08b207ac14d0092007c20b82cf05a6064c4a1855704da12c4282857b0b8617dc12c87eb0fc61e6408f87fa8147094c024810902b217e41f080cb002e007c032807f037a05dc03a841f083a105c0c9855704da2fec48d80a30bad009602f8024814733a42cd402589b6032c00b801f00ca01245cf8135049a01fc16682cf0a0a028c01287af164e11a4406402580fe01245cf81350a0a17ac26d814d004a107407a8557164e09b42bd81d50b86096407b83f30d8a1b7c07c827d05620f140ed40f991e208043c087a10b1217ac478820109ba2dec07c82a707661e4407e874881eb01fc12685050bd6053420f802904421e8c116827d053a0a6c0bd87b90e96137415340a38bd6136c00b801f00ca053414f815507b201741f986c30d7e1a5435582fb03462d6c20f8029059e0b4c28084fd09f613fc57386cd044212f425f80a31286096407a837c83472a340208b5b0092158c63841558092158c16682d30f5e2c9c2348add14da2b1c56f812789fe03960208c708197057c00b801f00ca01245cf8135029a093402e807f083e00a416782d308c211dc0dc8577038e17ac02f8127045a08cc11080b5128608f406580e50c4207e434b86df0d86079c1f9839309cd049e0248b9f026a053413e829d0536055409387c30bea23c416e82010345055613e8049173e04d42f5814d083e00a40aa82210f5e1ee43a58231077603bc05a8bc682ab09f40248b9f026a053416682cf05a6250c0d7820d04460de41d981df0ffe1fb42fa8bbd05ba08040aa41df8bd605340ef86770ce21b1c33e82b90cf6079e0a683f30fd211a404b8bcf0fc1077e66f870f03861d5c6198bbd04021d220e3c049173e04d416782d30f66250c11e87eb0272071c4e487fa838f0174012841d0bda071c0ea809718ee1f8a0e3cc330f32047c08487e282f701fc126814d0f461ebc3dc828111e104ce0bf81ba8227112c053800c818b11dc0e0407f844e0934062825704be01fc42a87650092007c20b81930efa044c3d984770379044e08487a9029a012408987af046a1eac0678bdd0d3e1aac0f48c5c8227080466286bf0cb61a740f681eb17420c9415b8657038d0316024855700fe089c14f82d305a2163c1678455051a032c09c80c5047e12c413b83330caa1f7c3f087010ea10316024822704ae01fc099855718ba012410a81af02fe155c14682cf05a6250c0a682d10b1e097c25880c50f221fbc08f81e6818b01242ab828d096208540d7817f02ee115409c80cb05a60b442c782cf1286044c0a6829f04be03143f487950e361ffc26285870caa1d5c17380f1050a18243178631036e1bfc358865d0a8e152c38181ef0b2503160248557051a12c40a6817b07de0ecc062417b8092085422a80cb029a1b0c0fc828902be05ec1168577016a33fc0e041338092085422a81330196155c14682d3053e0abc168858f04be077c3b787790bc2094c3b887010e8a0a2c377423f8092155c62e407f844e093412b885500fd07a602485410aaa31243d541799942012203fc049047e155c1468049047e155c03f826103d217dc0bc8273010a099c3b64273809217dc3b1826788ee14dc2bd41e983d2012411f85570212099c62e879484cf01242ab808518ba1f82130c7a1010a09843f241e9847e07a43cc80850fc6098613b825883d317b411f82d305a2163c02481e90f220ed410a82c10d821ba429b826105621a8424f840284c32ef413e822c83d3021410084c105a60b442c7804908aa085409981af02ee04243ef83b505822ef435f827d0cb609cc0e181e8847f1df404281090f5108f62ab8246844f04d414382970091079e16882d305c1077e5e88767042a089a0dbc2a50a75068e3de80970f01049e16782d30f7e250c3d140f781ee0c043c441158b9a0e32051c4bf0982028c04b85a881ef12fc2628798809303dc09387fd03be1e7408a82af009232140f38274809303dc0248801024e) (ReplayFast.packedGroup 6 0x8c205cc98713d100c601885c50b9e16042bd40a580620ecc2e283e107ca173c2bd839706e900c64f48031069a27944cd89e900620d941b183e107ca0e5c2b1896f130a27d401b852c81071a6c352895c806300c44ea404d806606ac4d54031933610e4200804d032a06ac0d2894d13d200c41b3804312ce071a026c03113d20d9c4e58351138a13fc1f083e5072e158c072898e8063079c1d981eb06f2013401889c3017200fc09e85cf12f2091404e8083137226a411b80a5171a10e44cf40a5814a0f941f1868b0c86027c15b8211032a13e40098348810704f42e78979048a02744f483e507c610d45c2868d0db6033c04180a10692105427c840d0a46158c23f819508022632041cb850d1a1b6c348861b086a00fc2e9814107c20f941eb83e307ce020c05d80dd01be042c083810d072e158c291852703f613f427d859f0b4203f426688e7036e24b2067cb850d16027c0528164817304f42e78979048a02744bd898912ee25d421a82370172330c4b940b98a020f941f1868b0d1a190c04f86db056e26c429181950142158c14c8348806301341d981eb06f2079c01880b905e2251205cc0cf12f202e405282f112a102e60f781ed0c2a1a2c05c8b8501c225a20f7c9511372038404141ed813e07b40b2c50102ca2de20f6c2f112d1059621a8b8501061a3412a8c8e809b04f42e783b303d60de44bc824503ce0b1c1f183e7137a25fc4ed89b302ca029428081ed03de256402680e10172185430c86050dd6019c37a89d917a62744036896a83df02944de81e7013a268c225804f046e26c43358b6d02fa06744d741ed92fe00f44c94031806200fc01a8944806325fc018895883d727a40f4c5771329079e172899705ca273c21c840113d20b944e083b3027a0f942e783e3032a06640d589a512b627e404e8055048a2ecc4b641c7931626840cc81c683bf104c5f741db807231c20e3c711131610044d741c3874a0dfa0e0c5cd0b86134c267817b0af906ee5f4847719ce04d2051c29b0145025604a802a802f005c41e41b3802e11aa0d7c01710b1068e00b8466830b005c690417b802e14a20bcc0170ab1023e00b808e82eb005c2a84163802e12aa0afc01711d903fe00b80fe82bb005c0c24155802e27320a7c01716bd052e00b8c5a8293005c62a4147802e134209ac017098d04ce00b86008253005c5d14127802e162a069c01701a5036600b80d8823b005c5b1402b802e00aa088c017084504262d084a2820b0eb468f40fd82960c9a068c0d1091d03ee02084ae81f317e41fe40f7872220da07ac42d194503ce2f688e881e3133c18540ed88420d0a075c0391201039e15787b481c712fc66640db811a0cba068c02503fa07fc3e940cb8b12054415183d901de0b5c1dd86bf066a19c4304823904c901a63ac87f8804b19644468069004a05ac14e822c80d321d43cf80db0e8e039c012879705121dfc068878302921b8433e86710e1e03bc34286290d0207e434382850bd60a7c38a816b02ba059c11880cb016a1e4c5e6811107721e3c1d787870e420f7c25f82a10a82090c3bd820f019a08ec071812914c200cc03440e781a21e0c0b581670e42096c12680eb0f35036e012816b09910096068878301b61e7c012828505021d1c073877e804b0094250874681d706bc3bd40258f2e036c3cf851b01a21e0c2f5816b029200943c780f10772161c075862b18621c1405a80370d32164c036822b120a0a2424f877f0fae01dc2188162804b03443c1879701b61e7c28d85eb08221064012877f0b1203b42d587070d0e19a4101876112be14dc23c40ed804a1dfc2c480d10f0605242f5829f07761e4c1d785370f0e1e6c1ef84bf01da1dec2a2824f0d9a19f437040ed81a21e0c14f816b02ce16cc3c585430d9a19f4079872081d70ee416c40e782d605a414780fa81b70a740b484bb03b5034614988748197052c1dd86cb182100960828024818f051c38783bb0cee1b1c60840c5853608ca051c0170239027622981b9176d025e1c08c2a80ff0e4460d405f8ade15d42eb404995a22b6c52386c914d500a62a9845e801b112c006402582d605a42cc827a803f036c2b08caf1401005e10480170052007c26d80250092158c16682cf05a6017c23480970fc233e403f87e90a6e0b7457f8a2314e62ba457d84ff007631c203fc049059e0b4c29940298146057a00fc01700520824101801e8053012403f8025003e321413e80c5018e025c014809d0e59031e00b820102121e22062c017004a321413e801f055e136c25f80c5013a00a43b581c108c23034666409d802e17a4012804900ba03ac05a8537046500a60458025190a09f404e80290e8a334413f87790b061d9a014c15f0092107c01481c1037621542bb817f02e9031600b82010e460b341688bf1063612ec3a182850e39007e00b802511e5005e1678025019601240af8025059a15dc00f8af5002e2924166802505a62bbc1688aeb059e2ba416182df14e1005e024801708ee057c1ca87fb003e00941668361018e2bcc3ad83a1077607dc401401f8092005c23b801f0f66057c2bb80250ac60b3c16882d3058a0e543f587fb0e76153c068814f018a2bdc57f8afb17fe13fc21a86ad0d52148c31286bf0dce039c1f686a50915031600f8049002e11dc3d982c50fd603440af873b072a)) (q (ReplayFast.packedGroup 6 0x9fc45b40ff90de218c432407181fe01c20cec28919120c6a06cc0d9071101c603881d482ff05fc3694163813233e407e8247048217042e6844f003a05ac5b58162826b086409a416d82da03920ccc28305f9058e15584ed0952058c0ad813d0491065e0cb819d0331093e040815683870e5c2b08878825301d4094416581ca05940e1824e84bf0884115403f807e282a0ccca6b152e066455f401f803e0e5a125c24b0019093e24c859a84972dfc1084235944e211210dc21b023906ee5f4847712be06ec669422f94d61004561420f82b60912104c3c117e907f649a83bb076a22120aec56102b907ee228838a8183030401540b3867a02ca0ddc5350375006e5c48c2a80330c14197400f8032003c00d416d857e157408841618746251a0adc55f0ab60442098c49901c9048e5168a2905de28da089c493022104365cd8396819f0d5c05940bb955e2ada05accd51449023e12689088037006c047407b97260432024c07303b900762e085cd09e5003602481e1051224140ee8d0b087e00341878947191204ac04581fb067e051a006c049001a0d4c18e400d8092236468580cf175e0c741b483c906ba00740ca8a3300f62a0c5478a81001a2a1a03dc03d02da18fc308824f1671012625a81230092065418a83111a16033c5d780b502260c541b1834d017601ec11a810b16ae1b245a240bb942628ec3648a30816b0c4418a811306c60d340988563016a284c51d8a31007a14b205ac311062a02d403dc03701762e1c03d861700da18f40b6825e8177183c30886170c7e02ec0b680a7150d04c621f8479089e02da089ca3316962ce45448037021601b4073cc7902d902de1a6839719f20e3205ac037046a02dc0858b3b15422ccc164806d009e27ca024c315096a127c0898d0b019e02d45d7805d03fa10fc07c84790832056c23082d519f2094c0518bd91a0204c42ec8363069a012448388350b290126119827d00920584073825b049a2c5c46f416185f61a5436e84df098212fc47040498092082441f88411066058441342098402208c41641c784021382098c23d048e113c23c41238246311402984b50902342c11e80f90036014425d80cf016a026c00e813106c615e40e382308247033c05a831502462ebc6228053096a120403f8d0b047a03e4022801b003213ac04784bb093e118402e82d5045e15e45d287b705f61a5c34a86c50dba092c104820e8497138c6628774845f10fc25a847d082a2ebc6228053090201fc685823d062a006c18880cf016a14dc117837512c613a411042398b4e16945ae41138226342c0cb420981e608e20fec38f041106de1c8838d0b8217242e685d109e606da089c0cf03fa044c187831103ba251c1cc8a75160e2894585824b0216168431f86b90779044e08981fd019e29d401e824b0c7e18445808b07144a01b4085807a849710dc504411383fa342c0678baf062a0d4c54c8b01144a2be458581131605090e0858433000507f65868363160906b61b7836516a1033e0fe8267019e0dbc1b281ad032a2d44519843704a907f613381fd019e0d641b58365035a065459c8311169e2d0c5a585a1049507f6067836f175e2cdc13380cf06b20dbc1b581fd035a06e40ca826b16ba10cc5a08a3b154a00e4027844b0912078c0f28243157109ae1888b4084cf033c130c3651511097e1888a8284b32e6408440cf94ae06b40ca8a41019e283a12ac039196a093a067c03906c60d741a68a5f14b2295421b89ab000605c41dc86370c7e1a9430880cf1a11093e01c894a83fb291c1b28ad2838f10fc23e844d028209ac0e341ad83fa290450781ad0072158c29b8a5f14ae31c41a684ff14a906b624084db096a29740d68a5683fb31141b583651a020d641b7805515122d445a181fd0496167400e424b935600e4519419794ea2afc0cb8a9883fb33f456941ad86c60d741a68a5f14b206b452a401d803a2ebc622805303fa0154230805d05aa2b4c5988cfd0496093c16e88c4849f2ebc5988c4500aa2b4c67e846100ba0b5417d82dd0d2e231c43386c505ad092e43488c9119a0bec60582d6833b06740d28a62803b311400e80a28487322462f8946841f24c4497820f120508fe24c830c835b10bc2d081ad0211044e16381128477029c08580370106185405d423998da0bea06ec06d01b9003605382c9090e2a445098a6300da00dc27f842f0019044e27f842f00da00dc2438112846b2a2c0858a12844f0c1c1d5421d858e013c17f4211887e32f42658cfa841f0b74600869305ed07f61c58c1b03f908261fc83f7025a31920ffc8ab09260c6a0fec43f08fd02a65be80a9010107de29781b283df12d419041ed8b9a116406d82e880bf10cc0b740318062017a0f5c031091907a6018849083cf00c425341c7806209e20dbc03114950596018850e828700c463a4089806202220a0c03113ed04f60188510825300c422d410d806204a2072c0310bad03860188142819f002c0028076806300c44b080e4806303844f483e501ca00c44f683e1130a07a401f89f5086a0d2c4f284ff019e0e5a070c0e113d1041e6148b8481fb01540dc8bec81cb27a44ea803106ba27b2070c03106c227b206fcc73132103765eb803918e5033e2b189828173087408840a5839a0442018c0a500620f841f2839713d1029605c80a512f2) (ReplayFast.packedGroup 6 0x202054ccf9003a120402b8029157e09445df8321063620341278157031202a4455835f0889015e0a38b73020626ec5698147008a2dcc0818029003a0054009805719362c1460b8ca9124d041e209840b08f903ce19089c9010e082206fc0e50cfe066a01fc03b007d02e601c803d1419015e0a589be80a30c6c0b0832080870824190402980a22e7c02b802d0026310c00a849f003a00a42218103008a259c0a5812b014612b425d83110a6e3024079819f0f6e0cb466980df051202e2014c0510a6e00740288057002a00a40ec8493008603cc25c810719f6310c0ea8c9f045a09c40f38146820f00540ec84930972010c62180f303aa00b429b81d919a608b413780b881e719fc2758cd309aa05ea021c0131886259c021822b046614ac083402980a22e7c02b802d093e00740eb829b05120a74014843b08fa33ec5f1845308c204fc67c8cbd047a03cc2fc8bd902820f045d640f38eea1edc0cb816710c2329c08884bf066e33341dd88208053014402b811f097212b401440df8eea03cc43085370afe0e4406f4029833e00b400a802913d5044640c88a5049a22e2014c5370ac6334c4f38029086e04440b784f918dd047e0eb805100ae00b44b381910086052206fc0df023e066409a88c2823f22c4457811f1129052667c8d11044a2c244f386e313d610dc35981a50c7e1a3c5c28aad196e28a20a3ca8918fe2c8209ac2011141015e028853700ad041e0ec818f020e062c5fc8220820f076410a81491925015e083804312ce01440328057026a040c1b2857e826b1c440cb822e820f08cc0eb810716e6040c0228967161e287c55480eb14d5041e11981d700a2004c00e8107087611f420a855308a629dc28a4107923a041c50e8aa700d60712001c42d000502e633f80290172324a083cc7f142229bc5328a3d0076041c64640d18cb20342058c1690162145c0e7802a80a3314402840df90da235c4678199116902de0aa83308167013c244408184a22afa028c01d010202cc12880df005a2724028848100ca011458440b38102051c05b802d010218740bf849f003a017413e829b05120a7425c84ad1392094c67c8051010e03445df80b302b604441068225048e04d423d81d3008a2f6468f85d9161227ac4f381a510c206cc44b88ad1186230445c88bf054a162407782650aca19ca0d9c1f7181d02de04080b7028f076424984b91392094c67c80871926085405940b7810200740eb84b9095a272467c8051010e02cc0b5821702b600ac123804503dd020625d817f0102094406f802d03fa07642498875003a180c25c848118860e5c0a38c9304ce173405b8b08828f004c43a81c9049219fc0a385cd17660d445c140df803a286c533803909022b0406f8c7f00da06cc55d41fd8102094400e81d7032212045878167944a2aac0758a74810305fc0b38080821b063c086408183b20204086416782fe043414e828903ae0074054816683ef080c1008899113e20c427b889a82cf12b40b38603072e0ce44a1833b0b3604a40d741f19252066448640ff9392070a040c055176608cc1cb80ff01021cc20f7c47b015220320e9c3c107ea2eb409441c5943a2914534803701bd051e25c8233045614340d7825f028e157c22f4149831205220bfc01d090205fc1288b0482ff05fc67c8bbf134e0904123816b0abe06ba07bc0f70b35064663580550316022c0c841bb92ce1bf20bfc17f15a506d60c4811083670c4455e40ff90ea03fa0a4c1f10291067655980eb146505fe0168ce082c70fa40fe41498cb206ca099c6590265040e108800c81ef040c11340d581aa03da094c177025104d637b814881ff08cc0f8818903ed03f620d81fe818f0c6c18683c30641012e1e68b20803b2ff425a8099003a17f4378800d003a14e42fe86f100962724043831b078227ba059c20f02ce090200ec4b519f2031c059801d0489035e0ee81b703a9031e06385f7096a05ac05984f109e611c409a40c7896a058c05980fd140a13c400e80d701022ec406380fd02c6281405984cb096a13c400e86bd01ae05dc5f587b70de217642308b7f05b6026402e802d037606740f783b307de1b0c34a864f036a31fc17b40c781fa2fac0b184b509961af40e280ff140a13c45bf820d013200b40dd817f03de0ecc5de8817115a219406388c283772aec63f8a6681af11441238b9b01ae0baa0d3c9ff034e29d20dbc1dd04d2078207ec4b502c602cc67c8099003a13c4123824b01fa2f7c13a81cb06360c341e181ee833b08d412b825d124505fe45e88d104b6206a0b1c4b5016613c40bf8162816702640ce8bfd08e611b40dd84b5120a0774139839701662ed40e98cf9036d074e1cb833d067604740e9811081670e5c0ee81e1120a06e4369847308da18cc50288ab191201cc1c28383070230140958269023a14641b380b284e706740ee890503721b4c031806104ee00340ee8905180a04ac139427780c60184239846d0c662814455807305d6007408e834701b106ee0dd819d833a026213ac1cd17bd06760ce8c6284e7005c18d426d9296307c5c7421983b20864649419d896a2ff40ce824b801a33bc125419d896a07745fe809d0da60672135c8750295099e154839702da09c4115836704590866138822a81ff086407f4249976e105400989670086097a10ccbcb050a))) (q (q (ReplayFast.packedGroup 6 0x33e411e813f08ea11bc021805d003a040c4818857160a03340a6857101d2028c03d81f9111224ec3408cb8804b003c0dc80430092008c67c823d173e118400e802b093e00f4619802511ee009402287cf11ea238c422891903b20a2414e80a3098a02141ef890b124a1edc43f80ef0bba0af437284de808b00940ec827d008e1cd441480a3162e1edc0224047849a053447d88dd097e071a012c047004a0764028824d199a038c26088da80a309f40a8808b05120a740518045162e01444174045808a071c4034051962e0bb42c48824804b009402881d904fa0a2414e80a31072202c17e884a80a333340718052808f0074023810101460764144829d03e22202023c1d905360074144829d008e023c42e4047803a011c477819910ed011e00e824d105620ec426880f010a032a01ec02b001e0124014819503ae08cc013807306320d84025402b801e0124011802908ea11bc030806303ba0c6c0b48073093a22ac028802b008e05d410f8518805304fc237856d0ae600f40bd802903d60c6a01ec577010d009e43a8233045a02b408e4023801e012423a806100c604fc0118021004e00f402b8155043e03b202bc049004632f406a8cf2807b009c2bb856d0ae600f406d81430052061201ec0270381008e007806100c6008c015816903ba003c0318061004600ac046809b02a6051402481b919f208f45cf804308c2127c01e8303004a0074045806901fa093407f4025804a1f3c3948057020101a643a827d0116040c0348334810f0654043408b90ea09f401284c1038d00f60078061011a012401e832d01b607b42e1839119d9021e0b480de8047003c024806100c6008c501801919e60e440e04049801e022c0ca804b010e33e4007801d0042022c2a6804303720e5c5cd804901d60d3c1a885148093012418d408b803a003421f808d1975021e00e8d13010e15240e4894f010e007468c800f00c60184015854919f2028468980430372314c05f81d7097603e42278451197a340c1cb800d0c0604941868b21151228cc54f8b31167210e410e4087827e0074689804301a6022c0ea81dd18a602fc25d8bad089e021c07240f9803a314c075833d03f5022e00e8d13001e06e461b808b001a0c342fd831a81a7003c0318cf9003a3464030802b1a2606e4069834501d607740ea808b0cfe13d408a40eb9a32344c21d8c5302f2300a069c01d1a26010c0078195072e33cc06981d503ba02fc65e800d16422a2451988ff1565037e0ce8a8881a7003c0dc8195186e0034025408798a2180a016c44b009e00b2021c0f91392021c30e800d001e0184031801d1a3200ac00e8d131392021c30e804302560564069826306820c32069c26306260fec2df8104803f078406f801e818728dc0758ab6817b054c09080bd0186034a06fc1dd003a06dc0e781c90b2e136406f402d92ca079401686468237137410341198a7e032204ec13d013a039208bc44902f9034e08d826b01a5044e6738c7b02a904460e782208153042c1df4081810202a40d340b9827602e206ec0dd1625043628681ae805f00cc0178a12820f05a40894103803a1fe2080c01d0fa503fe00e87b081fb007439c401782d2005a065c27f01950306060888b11220ed444340e78072039a060c0c107760edc49b40c98b820322070c15b02bd02560e5809481bb295c5a180a7151228cc0708b4c807b0cbc19684d305d500de06e8037007a284a06eca410072283a059c18101b9024601c80b28097012c54440198056024400c40f38a4205ba070c42d12ad024e6408059972a016402d840901250056644801481bb07cc0a740c1818224f204ac181005501665ca805b026601640fa409181220252069c119022e0382068c875096e049c2db403b8076284a064c5c90b9a17440b6409d84e20272060c3b9126502e61168c91046502a60d281b113f50296219825902e1027624d859a810329ac4fe81ab157d019606480c080af1304666405389822382023c32106360e9411f4045898212fc438402d8cca0812014c4950261007e68780de802b0cb41958c3d025e04e40804013808202e2008cb9303d1003e6288011005a0054081800f00ae0d8c022896700ca014c11e8013188600a41b28cd30a2a19fc20d894e802b00a4008802d188607840ee82890636322424e8c3d018d0046008804512ce003c0328053047a2dcc081805706c6334c0238029161e2afc65e811114d62b2c56c8a1f152e10cc01c80eb0896037432f84888023310c014801d003e041c4a78011013a30dc0634011801e015c00f85710376310c014801d020e253c15681e1051223640ee801519f208f4008818f03ce2eac19083a50635004611e8bbf0102077c0084081839a06d200fc029001e1a240f0828903ba005467c880d003e2da418d83290cfe322200fc23d177e016c1278c2b05c60292007c057010200b400e80d11886004c0078251015200a40f081dd11b20a2400f40a9808a052c06980fe803f007c30e80f30113104c20580fc803f0aac621801d072e007c08686031736250c3988561063e01540d18164801f020402b8029003a120400980d1005a04ac67c813f195602a4022836300ca052c04489c910f20d741a685c90b9a2ee41d6800f0eea058c58340a989022c22040c013002a015c67c80a916e601140a589c90386) (ReplayFast.packedGroup 6 0x284c52086fb0c261b640848a9106c62a22007c0110002008400e800d00260c7401b81730c76199400a802902d212740398019001e04ac67c84dd0236047405281e3009e035c067401580220004010801d001a004c01b81730c7e184437d8025014a28ec1b18a32802728dc5468b530486296a008c099005602640068015001e018c67c806105aa004c4af80111856117400f81dd021a006a00fc00d002e02241908119007500464af803105aa0054615845d0022088c00d8b89002e02240c98445064202cc47280af06c200ca008c2d5002a30ac1bd802d00220f343458a9114821a94643804b012e2a1a00ac2d5002900161878b3e8003000400e802106ca0012004ca5100310016004836b000a2c4c2d28b4a80130dac002836f162a2d5c0118a3b0622043c5a0806d01ce2a42002c36b06de00241ac8311003e2c545ab8a3b16922d04087839b077a1ad435d80830c260014241401f80120c441ac8b13169628cc5a18b39021e0e6c1de86b50d721a6c375818d07fe2a4a004cb1306de2d441b78b4f003e00341ac8008803f10bc1b787a51512017c00f863b080a1292011c239009100265a88b0516962d0c5038a890b4a0132000c01d00020dbc1b2835900122d445a184ff1466076c54440098ac61e9421f8050800f313c00c4001803a06b4111801d004209840118009000200e45128a17144228dc11b80070c8a045a004c00906ca2b8a004c43702e218dc01183650011009626e801880132d3454f80091609008e1b282290446003454f8b05140e2d445718a89005e08dc37c80ab06b22d0a010c195001e020200ec099001a005404c800d004606f44af805b003a00f4089803f025a007401e8099001a008c0de8c811a22016c06d802103ba00d40db89b680430264006802314f2065459180311452075c3f88aac803b0264012801914f2008c0ca800d164605cc31d8665003a078c010811b008e2c9201ec099001a008c0de8c2b00b6257c01f8019006205640968c0718a20074640807d09662e2406d815d042a2efc14e80f10612166c301803c807f0264006812b19f200fc00a805b002500ee1aa8cf6806b02240ee40299482283c52d87f1148500564ef800f032a005400b8028802b0c6c0ee8073002a0c6c0448073018d00a64f5802d017632dc091401185aa0042012c025008200e45144025807629e200acc3d03ba253c0e880148013027c3218237034226c4004811680332b4c00c834d0051006602a801915b60d8c48a801915b60d8c0128056803301544fe8035003229aa01acad109fe18dc31e86a5006a0d941ae8a4715aa029c24582cb159a0dec1888a1f00a62b6201ac63f0d1e01544fe8ac3006a011200cc019157d00a602a808100510156006805506c62b6c535843700b2291c55f8ad701ea159c31e86db13320d34568405986ca015202bc8fd00ab00ac014405188a60142029c5a10db61adc28f80a90ac616e2028c01d08f1005661e8014809f2d745ad8cd9147600e40b984dd086604dc31d86d514a22d045c58ab900e61214332895302350096228801d004901265aa85a316ad011e00b8be28043135c02c8b650041010e0218076808b10d45c6401b8036024a021c06b00da2ac201fc13f13b900f609f80e48067032406c4017803a005a018c01d03c2005c0ec4021892e06fa00bc099001e12e4249816919f2038400681d7002e004c0078c0700aa05a4119822d004202b404a80b88047003c04c402182d2073c10d40178132075c007806300c212ec22084930046005c0bb80750a12041c0c38169030601c4018850906ce08641158021022100c62e585bf0b92124c019803d06da0f0c018403d8a1205a401e806506b6073c07b403d807a0dca019c31506220dbc1ab83ab0063027411540238046026200bc099001a075c00b836306de0d5c06e40178882124c25d8033020e115c22e8099001e05a40c180710252075c681817700ea0184031800d002e00fc0188ce0807f098c301403d816208aa019c1d71a0605dc03a84bb0066094c0f981430a56180a019c5070a1a105404c800f00c2064c67c8244805b00b4546842b14f100b62168439164500ae0ca800e80532b0c1e68a6a804f00e46398846804b10f464b4023801a004a00cc437006606ac0b8401180222e32009c1bd001d0046009803e801b008c007804900c611d4008800d011a01840958cf9004a021c00c4025801a16ec2bb839106ca33cc285823102d602da011c00f00c6012423a8011001a02340308169025633e400c839106ca33cc05b8a030a15006600c8cf30662339405b401981aa2f0c0aa8018803f10dc0794011801e01240dc819500462ebc01480250022007c5868abf15f22a6453a8a25086e08042258090803f009400781b90092008c5d78029027e04ac2378195161a2afc57c8a9914ea28945768437089603ec016804f007218fc55584890c22078c61d8027160a15c42bc81d7003d0046012800f037206540088abf153229d4576820b035203ea008c0250092008c5d78cf9003a00ac0088af900fe2142008c01d001e012467c80250bda01740dc8029047a04fc0958011007a031414d80bc807b332c43b4011803a003c0248cf9004a17b402e81b9005208f409f846f19a22c142b885790022332c484401191b20a7400880d080570094024800f0372)) (q (ReplayFast.packedGroup 3 0x18440218a35145e28640378399073628c41ab834d0afe02d468088530181000e0068011003a0084000800714722a3c5ac8a5d000610b40858255000a2d52003c00d00220074010800b061e001c51b8a8d00f22cf2003c011003a002c1878001006e0034213800914262a0c003826c8013004400e800b061e000401b802102e618ec36a800f001228ba007c0110042000401b81730c761b54332802700ce006408d860d03c612144a7400b801a00440108001063a004c0078a3515161fc44238027156a18dc31d800b00ce127404f86650daa006408d860d03c6101406b8c8904262b92007c01100020074006800f000e) (ReplayFast.packedGroup 2 0x13200440108001003a00340018315002e0c4401480070186004400e800100060c541888021001a005c0148007006e00140b9400794262a2c541823b150e0d34544400580220034000801d0006005c25d8311062a00dc31b863f0d36)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16994 : (runProg 6 (evenMask 217) (s16994,get4 s16994 0) p16994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  intro h36 h40 h44 h72 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u102 (R u86 (R u72 Z289 72) 86) 102)
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s16994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4724,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1191,Z6839,Z1191,Z1191⟩,(R u49 Z2512 49),(R u127 Z3300 127)⟩,⟨⟨(R u15 Z315 15),Z5145,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1504,(R (R (R Z7258 u40 40) u82 82) u104 104),Z1504,Z1504⟩,(R Z2698 u100 100),Z3616⟩,⟨⟨(R u79 Z658 79),Z5641,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z7660 u40 40) u92 92) u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u49 Z2921 49),Z3874⟩,⟨⟨Z949,Z6134,Z949,Z949⟩,Z2217,(R Z3122 u92 92),Z4324⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4936 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1287,(R (R (R Z6964 u40 40) u70 70) u104 104),Z1287,Z1287⟩,(R u113 Z2538 113),Z3436⟩,⟨⟨Z406,Z5221,Z406,Z406⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7379 u40 40) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2776 u22 22) u38 38),Z3684⟩,⟨⟨(R Z721 u70 70),Z5747,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R (R Z7749 u40 40) u44 44) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,(R Z2987 u26 26),(R Z4062 u76 76)⟩,⟨⟨Z979,(R Z6240 u88 88),Z979,Z979⟩,Z2319,Z3194,Z4368⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5006 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1388 u92 92),(R (R (R Z7046 u40 40) u82 82) u104 104),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u113 Z2572 113),Z3496⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z5266,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z7509 u88 88) u92 92),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u63 Z2815 63),Z3759⟩,⟨⟨(R u79 Z755 79),(R Z5954 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z2116 106),(R (R Z7802 u40 40) u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3018,(R Z4116 u76 76)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z6460 u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,(R u102 Z2376 102),(R u127 Z3249 127),Z4496⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5058,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1468,(R (R Z7176 u82 82) u92 92),Z1468,Z1468⟩,Z2647,Z3545⟩,⟨⟨Z579,Z5456,Z579,Z579⟩,⟨(R u36 Z1774 36),(R Z7592 u44 44),(R u36 Z1774 36),(R u36 Z1774 36)⟩,Z2881,Z3830⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6004 u40 40) u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u106 Z2175 106),(R u127 Z3063 127),Z4194⟩,⟨⟨(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R (R Z6602 u40 40) u104 104),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88)⟩,(R u127 (R u79 Z2437 79) 127),(R u63 Z3268 63),Z4636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4908 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1206 u8 8) u22 22),(R (R Z6866 u40 40) u104 104),(R (R Z1206 u8 8) u22 22),(R (R Z1206 u8 8) u22 22)⟩,(R u113 Z2525 113),Z3325⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z5187,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R (R (R Z7273 u40 40) u44 44) u82 82) u104 104),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,(R u49 Z2707 49),Z3620⟩,⟨⟨Z688,Z5651,Z688,Z688⟩,⟨Z1912,(R (R (R Z7670 u40 40) u92 92) u104 104),Z1912,Z1912⟩,(R u113 Z2943 113),Z3880⟩,⟨⟨Z961,Z6168,Z961,Z961⟩,Z2238,(R u63 Z3128 63),Z4340⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4962 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1333 90),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R u49 Z2543 49),Z3456⟩,⟨⟨(R u1 Z423 1),Z5244,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z7404 u40 40) u88 88) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u102 Z2782 102),Z3716⟩,⟨⟨(R u15 Z741 15),Z5751,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2015,(R Z7754 u44 44),Z2015,Z2015⟩,(R u106 Z2994 106),(R Z4078 u76 76)⟩,⟨⟨Z983,Z6292,Z983,Z983⟩,Z2342,Z3198,Z4440⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5010 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1393,(R Z7108 u92 92),Z1393,Z1393⟩,(R u49 Z2598 49),Z3505⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z5299,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7530 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2837 127),Z3763⟩,⟨⟨(R u15 Z761 15),Z5970,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2135,(R (R Z7822 u40 40) u104 104),Z2135,Z2135⟩,(R u63 Z3031 63),Z4132⟩,⟨⟨(R u86 Z1051 86),(R Z6490 u92 92),(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u106 (R u102 Z2385 102) 106),(R u127 Z3253 127),Z4524⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5067,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1478,(R (R Z7205 u82 82) u88 88),Z1478,Z1478⟩,Z2669,Z3553⟩,⟨⟨(R Z590 u44 44),Z5503,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1814 u100 100),(R Z7643 u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2885 u40 40),Z3847⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6028,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u106 Z2179 106),(R Z3094 u44 44),Z4210⟩,⟨⟨Z1151,(R (R (R Z6636 u40 40) u44 44) u104 104),Z1151,Z1151⟩,Z2454,(R u63 Z3272 63),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4919 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1259 u26 26),(R (R (R Z6903 u70 70) u82 82) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2529 113),Z3378⟩,⟨⟨(R u79 Z341 79),Z5192,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1536,(R (R (R Z7277 u40 40) u82 82) u104 104),Z1536,Z1536⟩,(R u113 Z2732 113),Z3641⟩,⟨⟨Z692,Z5700,Z692,Z692⟩,⟨(R u102 Z1956 102),(R Z7692 u44 44),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u113 Z2953 113),Z3886⟩,⟨⟨Z967,(R Z6194 u82 82),Z967,Z967⟩,(R u106 Z2271 106),(R u127 Z3154 127),Z4352⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4979 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R (R Z7016 u40 40) u70 70) u104 104),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,(R u49 Z2547 49),Z3464⟩,⟨⟨(R u65 Z452 65),Z5252,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1617,(R (R Z7461 u40 40) u104 104),Z1617,Z1617⟩,(R u102 Z2793 102),Z3735⟩,⟨⟨(R u79 Z745 79),Z5857,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2028 u104 104),(R (R (R Z7777 u40 40) u44 44) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u90 Z3004 90),(R Z4100 u76 76)⟩,⟨⟨Z987,(R (R (R Z6374 u40 40) u88 88) u104 104),Z987,Z987⟩,Z2347,Z3217,Z4458⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5044 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1402,(R (R Z7138 u40 40) u104 104),Z1402,Z1402⟩,(R u113 Z2623 113),Z3512⟩,⟨⟨(R u15 Z531 15),Z5308,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7546 u40 40) u88 88) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2847 127),Z3774⟩,⟨⟨(R u15 Z768 15),Z5980,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2166 106),(R (R (R Z7826 u40 40) u44 44) u104 104),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u127 Z3045 127),Z4160⟩,⟨⟨(R u86 Z1058 86),Z6540,(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u106 (R u102 Z2392 102) 106),(R u127 Z3259 127),Z4540⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5094,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1491,(R (R Z7228 u82 82) u92 92),Z1491,Z1491⟩,Z2684,Z3589⟩,⟨⟨(R u15 Z622 15),Z5600,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1822 36),(R (R Z7647 u44 44) u92 92),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2908 u88 88) u104 104),Z3858⟩,⟨⟨(R Z887 u22 22),(R Z6102 u82 82),(R Z887 u22 22),(R Z887 u22 22)⟩,(R u106 Z2183 106),Z3105,Z4240⟩,⟨⟨Z1167,(R (R Z6644 u40 40) u104 104),Z1167,Z1167⟩,(R Z2478 u40 40),(R u127 Z3292 127),Z4698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4929 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1265 90),(R (R (R Z6939 u40 40) u70 70) u104 104),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2533 113),Z3418⟩,⟨⟨(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104),Z5214,(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104),(R (R (R u72 (R Z402 u70 70) 72) u88 88) u104 104)⟩,⟨Z1542,(R (R (R Z7336 u40 40) u92 92) u104 104),Z1542,Z1542⟩,(R u113 Z2743 113),Z3658⟩,⟨⟨Z710,Z5728,Z710,Z710⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),Z7735,(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,Z2961,Z3930⟩,⟨⟨Z972,(R (R (R Z6206 u40 40) u82 82) u104 104),Z972,Z972⟩,Z2295,(R u127 Z3166 127),Z4360⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4991 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1344,(R (R (R Z7020 u40 40) u70 70) u104 104),Z1344,Z1344⟩,(R u49 Z2551 49),Z3489⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5260,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1630,(R (R Z7473 u40 40) u104 104),Z1630,Z1630⟩,(R u102 (R u86 Z2798 86) 102),Z3747⟩,⟨⟨(R u79 Z751 79),Z5869,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2110 106),(R (R (R Z7798 u40 40) u44 44) u104 104),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u106 Z3008 106),(R Z4110 u76 76)⟩,⟨⟨Z1006,Z6448,Z1006,Z1006⟩,Z2358,Z3227,Z4468⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5052 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1412,(R (R Z7154 u40 40) u104 104),Z1412,Z1412⟩,(R u113 Z2634 113),Z3525⟩,⟨⟨(R u79 Z556 79),Z5432,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R (R Z7550 u40 40) u88 88) u104 104),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2855,Z3817⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z5992,(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u106 Z2171 106),(R (R Z7830 u40 40) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3056 127),Z4178⟩,⟨⟨(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),Z6564,(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88)⟩,(R u63 (R u15 Z2411 15) 63),Z3264,Z4548⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z5125,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1497,(R (R (R Z7250 u40 40) u82 82) u104 104),Z1497,Z1497⟩,(R Z2694 u100 100),Z3596⟩,⟨⟨(R u79 Z645 79),Z5606,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R Z7653 u40 40) u92 92) u104 104),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,Z2912,Z3864⟩,⟨⟨Z922,(R Z6122 u92 92),Z922,Z922⟩,(R u106 Z2187 106),Z3114,Z4252⟩,⟨⟨(R Z1179 u88 88),(R Z6686 u44 44),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2502 u104 104),(R u127 Z3296 127),Z4710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4728,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1200,(R (R Z6841 u40 40) u104 104),Z1200,Z1200⟩,(R u49 Z2514 49),Z3316⟩,⟨⟨(R u15 Z318 15),Z5146,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1510,(R (R (R Z7265 u40 40) u82 82) u104 104),Z1510,Z1510⟩,(R Z2699 u100 100),Z3617⟩,⟨⟨(R u79 Z659 79),Z5647,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u49 Z2926 49),Z3875⟩,⟨⟨Z950,(R (R Z6142 u40 40) u104 104),Z950,Z950⟩,Z2223,(R Z3123 u92 92),Z4326⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4953 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1320 90),(R (R Z6973 u70 70) u92 92),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u113 Z2540 113),Z3437⟩,⟨⟨(R u1 Z411 1),Z5236,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7380 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2777 u22 22) u38 38),Z3686⟩,⟨⟨(R Z722 u70 70),Z5748,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1990,(R (R Z7751 u40 40) u104 104),Z1990,Z1990⟩,(R (R Z2989 u26 26) u42 42),(R Z4064 u76 76)⟩,⟨⟨Z980,Z6256,Z980,Z980⟩,Z2326,Z3195,Z4424⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5007 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1389 u92 92),(R (R Z7075 u40 40) u104 104),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u113 Z2573 113),Z3498⟩,⟨⟨(R u90 Z502 90),Z5267,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1659,(R (R (R Z7524 u40 40) u88 88) u104 104),Z1659,Z1659⟩,(R u63 Z2821 63),Z3760⟩,⟨⟨(R u79 Z757 79),Z5958,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z2119 106),(R (R (R Z7818 u40 40) u44 44) u104 104),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u63 Z3024 63),(R Z4120 u76 76)⟩,⟨⟨Z1023,(R (R (R Z6468 u40 40) u92 92) u104 104),Z1023,Z1023⟩,(R u106 (R u102 Z2379 102) 106),(R u127 Z3250 127),Z4500⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5061,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1469,(R (R (R Z7181 u40 40) u82 82) u104 104),Z1469,Z1469⟩,(R u36 Z2661 36),Z3546⟩,⟨⟨Z586,Z5460,Z586,Z586⟩,⟨Z1808,(R (R (R Z7613 u40 40) u44 44) u104 104),Z1808,Z1808⟩,(R Z2882 u40 40),Z3831⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6010 u44 44),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u106 Z2176 106),Z3071,Z4196⟩,⟨⟨Z1129,(R (R Z6630 u40 40) u104 104),Z1129,Z1129⟩,(R u127 (R u79 Z2443 79) 127),(R u63 Z3269 63),Z4640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4910 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1208 u8 8) u22 22),(R (R Z6884 u70 70) u82 82),(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,(R u113 Z2526 113),Z3372⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z5188,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u90 Z1532 90),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u49 Z2719 49),Z3632⟩,⟨⟨Z689,Z5659,Z689,Z689⟩,⟨Z1913,(R (R (R Z7671 u40 40) u92 92) u104 104),Z1913,Z1913⟩,(R u113 Z2946 113),Z3881⟩,⟨⟨Z964,(R (R Z6180 u82 82) u88 88),Z964,Z964⟩,Z2240,(R u127 Z3151 127),Z4346⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4963 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z6996 u44 44) u70 70),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,(R u49 Z2544 49),Z3458⟩,⟨⟨(R u1 Z426 1),Z5245,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u86 Z2783 86),Z3719⟩,⟨⟨(R u79 Z742 79),Z5752,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2024 u104 104),Z7755,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u90 Z2995 90),(R Z4080 u76 76)⟩,⟨⟨Z984,Z6314,Z984,Z984⟩,Z2343,Z3200,Z4448⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5011 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1399,(R (R Z7130 u40 40) u104 104),Z1399,Z1399⟩,(R u49 Z2610 49),Z3508⟩,⟨⟨Z512,Z5300,Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7532 u40 40) u88 88) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2840 127),Z3764⟩,⟨⟨(R u15 Z762 15),(R Z5974 u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2163 106),(R (R (R Z7823 u40 40) u44 44) u104 104),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u63 Z3035 63),Z4140⟩,⟨⟨(R u86 Z1052 86),(R Z6492 u92 92),(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R u102 Z2388 102),(R u127 Z3254 127),Z4532⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5069,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1480,(R (R (R (R Z7208 u40 40) u82 82) u88 88) u104 104),Z1480,Z1480⟩,Z2678,Z3555⟩,⟨⟨(R Z591 u44 44),Z5504,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1815 u100 100),(R Z7644 u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2886,Z3848⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6064 u70 70),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u106 Z2180 106),(R Z3096 u44 44),Z4212⟩,⟨⟨Z1153,(R (R Z6638 u40 40) u104 104),Z1153,Z1153⟩,(R (R Z2475 u40 40) u44 44),(R u63 Z3273 63),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4922 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1260 u26 26),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2530 113),Z3380⟩,⟨⟨(R u79 Z343 79),Z5209,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z7278 u44 44) u82 82),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,(R u113 Z2733 113),Z3652⟩,⟨⟨Z694,Z5702,Z694,Z694⟩,⟨(R u102 Z1958 102),(R (R (R Z7713 u40 40) u44 44) u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u113 Z2955 113),Z3902⟩,⟨⟨Z969,(R Z6196 u82 82),Z969,Z969⟩,Z2274,(R u127 Z3162 127),Z4354⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4980 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R (R (R Z7017 u40 40) u44 44) u70 70) u104 104),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,(R u49 Z2548 49),Z3465⟩,⟨⟨Z455,Z5254,Z455,Z455⟩,⟨Z1623,(R (R (R Z7469 u40 40) u44 44) u104 104),Z1623,Z1623⟩,(R u86 Z2794 86),Z3739⟩,⟨⟨(R u79 Z747 79),Z5864,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,(R (R Z7778 u40 40) u104 104),Z2029,Z2029⟩,(R u106 Z3005 106),(R Z4104 u76 76)⟩,⟨⟨Z988,Z6412,Z988,Z988⟩,Z2348,Z3224,Z4460⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5045 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1403,Z7139,Z1403,Z1403⟩,(R u113 Z2624 113),Z3514⟩,⟨⟨(R u79 Z550 79),Z5309,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z7547 u40 40) u44 44) u88 88) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2849 127),Z3794⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z5982 u92 92),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u106 Z2167 106),(R (R Z7827 u40 40) u104 104),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u127 Z3049 127),Z4168⟩,⟨⟨(R u86 Z1059 86),(R (R Z6542 u40 40) u104 104),(R u86 Z1059 86),(R u86 Z1059 86)⟩,(R u106 Z2393 106),(R u127 Z3260 127),Z4542⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5100,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1494,(R (R Z7229 u82 82) u92 92),Z1494,Z1494⟩,Z2686,Z3591⟩,⟨⟨(R u15 Z632 15),Z5602,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u36 Z1828 36),(R Z7648 u92 92),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R (R Z2909 u88 88) u104 104),Z3860⟩,⟨⟨(R Z888 u26 26),(R Z6104 u82 82),(R Z888 u26 26),(R Z888 u26 26)⟩,(R u106 Z2184 106),Z3108,Z4242⟩,⟨⟨Z1168,(R (R Z6646 u40 40) u104 104),Z1168,Z1168⟩,(R (R Z2479 u40 40) u44 44),(R u127 Z3293 127),Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4933 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1267 90),(R (R (R Z6947 u70 70) u88 88) u92 92),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2534 113),Z3420⟩,⟨⟨(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104),Z5216,(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104),(R (R (R u72 (R Z403 u70 70) 72) u88 88) u104 104)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z7338 u44 44) u92 92),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,(R u113 Z2744 113),Z3661⟩,⟨⟨Z716,Z5730,Z716,Z716⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z7736 u44 44),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,Z2965,Z3958⟩,⟨⟨Z974,(R (R (R Z6208 u40 40) u82 82) u104 104),Z974,Z974⟩,Z2300,Z3175,Z4362⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4999 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1356,(R (R (R Z7021 u40 40) u70 70) u104 104),Z1356,Z1356⟩,(R u113 Z2568 113),Z3491⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5262,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1631,(R (R Z7502 u88 88) u92 92),Z1631,Z1631⟩,(R u102 (R u86 Z2799 86) 102),Z3749⟩,⟨⟨(R u79 Z752 79),Z5870,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z2112 106),(R (R Z7799 u40 40) u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u90 Z3009 90),(R Z4112 u76 76)⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z6454 u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,Z2364,(R u63 Z3234 63),Z4472⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5054 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,(R (R Z7155 u40 40) u104 104),Z1413,Z1413⟩,(R u113 Z2635 113),Z3536⟩,⟨⟨(R u79 Z557 79),Z5435,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,(R (R (R Z7551 u40 40) u88 88) u104 104),Z1765,Z1765⟩,Z2859,Z3823⟩,⟨⟨(R u79 Z794 79),Z5996,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z2172 106),(R (R Z7831 u40 40) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3057 127),Z4180⟩,⟨⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z6568,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,(R u63 (R u15 Z2417 15) 63),(R u63 Z3265 63),Z4552⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z5127,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1499,(R Z7251 u82 82),Z1499,Z1499⟩,Z2695,Z3613⟩,⟨⟨(R u79 Z647 79),Z5628,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z7654 u92 92),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,(R u49 Z2914 49),Z3866⟩,⟨⟨Z940,(R Z6124 u92 92),Z940,Z940⟩,Z2189,(R Z3119 u92 92),Z4318⟩,⟨⟨(R Z1180 u88 88),(R (R (R Z6757 u40 40) u82 82) u104 104),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R Z2504 u104 104),(R u127 Z3297 127),Z4712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4732,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1203 u8 8) u22 22),(R (R Z6849 u40 40) u104 104),(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,(R u49 Z2518 49),Z3317⟩,⟨⟨(R u15 Z320 15),Z5184,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1516,(R (R Z7267 u44 44) u82 82),Z1516,Z1516⟩,Z2700,Z3618⟩,⟨⟨(R u79 Z660 79),Z5648,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1901 102),(R (R (R (R Z7668 u40 40) u44 44) u92 92) u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u49 Z2932 49),Z3878⟩,⟨⟨Z951,(R (R Z6144 u40 40) u104 104),Z951,Z951⟩,Z2224,Z3124,Z4328⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4954 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1321 90),(R (R (R (R Z6975 u40 40) u70 70) u92 92) u104 104),(R u90 Z1321 90),(R u90 Z1321 90)⟩,Z2541,Z3439⟩,⟨⟨(R u1 Z414 1),Z5239,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7382 u40 40) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2778 u22 22) u38 38),Z3697⟩,⟨⟨(R Z723 u70 70),Z5749,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z2001 u40 40),(R (R Z7752 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R (R Z2990 u26 26) u42 42),(R Z4072 u76 76)⟩,⟨⟨Z981,Z6260,Z981,Z981⟩,Z2329,Z3196,Z4426⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5008 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1390 u92 92),(R Z7085 u88 88),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2593 u82 82),Z3500⟩,⟨⟨(R u106 Z503 106),Z5288,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7526 u44 44) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z2826 63),Z3761⟩,⟨⟨Z758,Z5960,Z758,Z758⟩,⟨Z2122,(R (R Z7819 u40 40) u104 104),Z2122,Z2122⟩,(R u63 Z3025 63),Z4124⟩,⟨⟨(R Z1046 u22 22),(R Z6472 u92 92),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u106 Z2380 106),(R u127 Z3251 127),Z4508⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5062,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1470,(R (R Z7188 u82 82) u88 88),Z1470,Z1470⟩,(R u36 Z2664 36),Z3547⟩,⟨⟨(R Z587 u44 44),Z5462,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1812 u100 100),(R (R Z7614 u40 40) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2883 u40 40),Z3832⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6022,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u106 Z2177 106),Z3075,Z4204⟩,⟨⟨Z1130,(R (R Z6632 u40 40) u104 104),Z1130,Z1130⟩,(R u127 (R u79 Z2446 79) 127),(R u63 Z3270 63),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4917 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,(R Z6891 u70 70),Z1235,Z1235⟩,(R u113 Z2527 113),Z3375⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z5190,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u90 Z1533 90),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u113 Z2727 113),Z3637⟩,⟨⟨Z690,Z5660,Z690,Z690⟩,⟨Z1923,(R (R (R Z7672 u40 40) u92 92) u104 104),Z1923,Z1923⟩,(R u113 Z2947 113),Z3882⟩,⟨⟨Z965,(R Z6184 u82 82),Z965,Z965⟩,Z2241,(R u127 Z3152 127),Z4348⟩⟩,⟨⟨⟨Z35,(R Z4964 u76 76),Z35,Z35⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R (R Z7002 u40 40) u70 70) u104 104),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,(R u49 Z2545 49),Z3460⟩,⟨⟨(R u65 Z440 65),Z5247,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7446 u40 40) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u102 (R u86 Z2789 86) 102),Z3724⟩,⟨⟨(R u79 Z743 79),Z5828,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2025 u104 104),(R Z7760 u44 44),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u106 Z2997 106),(R Z4092 u76 76)⟩,⟨⟨Z985,(R (R Z6322 u40 40) u104 104),Z985,Z985⟩,Z2344,Z3201,Z4452⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5033 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1400,Z7131,Z1400,Z1400⟩,(R u113 Z2621 113),Z3509⟩,⟨⟨(R u15 Z518 15),Z5302,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7539 u40 40) u88 88) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2841 127),Z3765⟩,⟨⟨(R u15 Z764 15),(R Z5976 u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z2164 106),(R (R (R Z7824 u40 40) u44 44) u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u63 Z3036 63),Z4144⟩,⟨⟨(R u86 Z1053 86),(R (R Z6506 u40 40) u104 104),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u102 Z2389 102),(R u127 Z3257 127),Z4536⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5070,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1482,(R (R Z7212 u82 82) u88 88),Z1482,Z1482⟩,Z2680,Z3572⟩,⟨⟨Z618,Z5508,Z618,Z618⟩,⟨Z1817,(R (R (R Z7645 u40 40) u92 92) u104 104),Z1817,Z1817⟩,Z2896,Z3849⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R (R Z6074 u40 40) u70 70) u104 104),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,(R u106 Z2181 106),Z3099,Z4224⟩,⟨⟨Z1154,(R (R Z6640 u40 40) u104 104),Z1154,Z1154⟩,(R (R Z2476 u40 40) u44 44),(R u63 Z3274 63),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4924 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1262 90),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2531 113),Z3412⟩,⟨⟨(R u79 Z344 79),Z5210,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1539 90),(R (R Z7285 u44 44) u82 82),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u113 Z2738 113),Z3654⟩,⟨⟨Z695,Z5705,Z695,Z695⟩,⟨(R u102 Z1967 102),(R (R Z7717 u40 40) u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u113 Z2956 113),Z3915⟩,⟨⟨Z970,(R Z6198 u82 82),Z970,Z970⟩,(R u106 Z2280 106),(R u127 Z3163 127),Z4356⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4988 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1341,(R (R (R Z7018 u40 40) u70 70) u104 104),Z1341,Z1341⟩,(R u49 Z2549 49),Z3467⟩,⟨⟨Z459,Z5255,Z459,Z459⟩,⟨Z1624,(R (R Z7470 u40 40) u104 104),Z1624,Z1624⟩,(R u102 (R u86 Z2795 86) 102),Z3742⟩,⟨⟨(R u79 Z748 79),Z5867,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2107 u42 42),(R (R Z7779 u40 40) u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u90 Z3006 90),(R Z4106 u76 76)⟩,⟨⟨Z993,Z6426,Z993,Z993⟩,Z2351,Z3225,Z4462⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5049 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1404,(R (R Z7152 u40 40) u104 104),Z1404,Z1404⟩,(R u113 Z2632 113),Z3517⟩,⟨⟨(R u79 Z551 79),Z5310,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,(R (R (R Z7548 u40 40) u88 88) u104 104),Z1712,Z1712⟩,(R u127 Z2850 127),Z3813⟩,⟨⟨(R u79 Z787 79),(R Z5984 u92 92),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2168 106),(R (R Z7828 u40 40) u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 Z3050 127),Z4172⟩,⟨⟨Z1075,(R (R Z6544 u40 40) u104 104),Z1075,Z1075⟩,(R u102 Z2394 102),(R u127 Z3261 127),Z4544⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5116,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1495,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z1495,Z1495⟩,Z2688,Z3593⟩,⟨⟨(R u15 Z633 15),Z5604,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u36 Z1834 36),(R Z7651 u92 92),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R Z2910 u88 88) u104 104),Z3861⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6108,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,(R u106 Z2185 106),Z3109,Z4244⟩,⟨⟨(R Z1176 u88 88),(R (R Z6652 u40 40) u104 104),(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2492,(R u127 Z3294 127),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4934 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1268 90),(R (R Z6949 u70 70) u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2535 113),Z3432⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z5218,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z7357 u44 44),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,(R u113 Z2745 113),Z3680⟩,⟨⟨(R Z718 u70 70),Z5741,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),Z7737,(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,Z2966,(R Z4052 u76 76)⟩,⟨⟨Z975,(R (R Z6214 u44 44) u82 82),Z975,Z975⟩,Z2312,Z3177,Z4364⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5000 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1364,(R (R Z7039 u82 82) u88 88),Z1364,Z1364⟩,(R u113 Z2569 113),Z3493⟩,⟨⟨(R u90 Z491 90),Z5264,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z7504 u88 88) u92 92),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,Z2806,Z3756⟩,⟨⟨(R u79 Z753 79),Z5871,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z2113 106),(R (R Z7800 u40 40) u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u106 (R u90 Z3010 90) 106),(R Z4114 u76 76)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z6456 u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,(R (R Z2373 u38 38) u42 42),(R u63 Z3247 63),Z4484⟩⟩,⟨⟨⟨Z141,(R Z5055 u76 76),Z141,Z141⟩,⟨Z1414,(R (R Z7156 u40 40) u104 104),Z1414,Z1414⟩,(R u113 Z2636 113),Z3540⟩,⟨⟨Z568,Z5439,Z568,Z568⟩,⟨(R u36 Z1770 36),(R Z7554 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z2872,Z3828⟩,⟨⟨Z811,Z5998,Z811,Z811⟩,⟨(R u106 Z2173 106),(R (R Z7832 u40 40) u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u127 Z3061 127),Z4184⟩,⟨⟨(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),(R (R Z6574 u40 40) u104 104),(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88)⟩,(R u63 (R u15 Z2420 15) 63),(R u63 Z3266 63),Z4628⟩⟩,⟨⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),Z5135,(R (R (R Z273 u8 8) u22 22) u38 38),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨Z1500,(R (R Z7252 u44 44) u82 82),Z1500,Z1500⟩,(R Z2696 u100 100),Z3614⟩,⟨⟨(R u79 Z648 79),Z5630,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,(R (R Z7655 u44 44) u92 92),Z1871,Z1871⟩,(R u49 Z2917 49),Z3868⟩,⟨⟨Z941,Z6130,Z941,Z941⟩,(R Z2212 u44 44),(R Z3120 u92 92),Z4320⟩,⟨⟨Z1187,(R (R (R Z6799 u40 40) u88 88) u104 104),Z1187,Z1187⟩,(R Z2505 u104 104),(R u127 Z3298 127),Z4716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4906 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1205 u8 8) u22 22),(R (R (R Z6864 u40 40) u44 44) u104 104),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,(R u49 Z2524 49),Z3320⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z5185,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u90 Z1527 90),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u49 Z2706 49),Z3619⟩,⟨⟨Z678,Z5650,Z678,Z678⟩,⟨(R u102 Z1906 102),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u113 Z2940 113),Z3879⟩,⟨⟨Z952,Z6166,Z952,Z952⟩,Z2236,(R u63 Z3127 63),Z4338⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4955 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1324 90),(R (R (R Z6977 u44 44) u70 70) u92 92),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 Z2542 49),Z3452⟩,⟨⟨(R u1 Z415 1),Z5243,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7401 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R Z2779 u22 22) u38 38),Z3706⟩,⟨⟨(R u15 Z731 15),Z5750,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2002 u40 40),(R (R Z7753 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R (R Z2991 u26 26) u42 42),(R Z4076 u76 76)⟩,⟨⟨Z982,(R (R Z6266 u40 40) u104 104),Z982,Z982⟩,Z2338,Z3197,Z4428⟩⟩,⟨⟨⟨Z88,(R Z5009 u76 76),Z88,Z88⟩,⟨(R Z1392 u92 92),(R (R (R Z7088 u40 40) u88 88) u104 104),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u49 Z2595 49),Z3501⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z5291,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7528 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2834 127),Z3762⟩,⟨⟨(R u15 Z759 15),(R Z5962 u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2125,(R (R Z7820 u40 40) u104 104),Z2125,Z2125⟩,(R u63 Z3030 63),Z4130⟩,⟨⟨(R Z1048 u22 22),(R (R Z6474 u44 44) u92 92),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u106 Z2381 106),(R u127 Z3252 127),Z4512⟩⟩,⟨⟨⟨Z194,Z5065,Z194,Z194⟩,⟨Z1471,(R (R (R Z7203 u82 82) u88 88) u92 92),Z1471,Z1471⟩,(R u36 Z2667 36),Z3550⟩,⟨⟨(R Z588 u44 44),Z5499,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1813 u100 100),Z7620,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2884 u40 40),Z3842⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6026,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u106 Z2178 106),Z3086,Z4208⟩,⟨⟨Z1148,(R (R (R Z6634 u40 40) u44 44) u104 104),Z1148,Z1148⟩,(R u127 (R u79 Z2447 79) 127),(R u63 Z3271 63),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4918 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1247,(R (R (R Z6894 u40 40) u70 70) u104 104),Z1247,Z1247⟩,(R u113 Z2528 113),Z3376⟩,⟨⟨(R u79 Z340 79),Z5191,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u86 Z1534 86),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u113 Z2731 113),Z3639⟩,⟨⟨Z691,Z5661,Z691,Z691⟩,⟨(R u102 Z1955 102),(R (R Z7680 u44 44) u92 92),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u113 Z2952 113),Z3885⟩,⟨⟨Z966,(R (R Z6188 u82 82) u92 92),Z966,Z966⟩,(R u106 Z2269 106),(R u127 Z3153 127),Z4350⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4965 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R (R Z7009 u40 40) u70 70) u104 104),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,(R u49 Z2546 49),Z3462⟩,⟨⟨(R u65 Z441 65),Z5250,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1606,(R (R Z7454 u40 40) u104 104),Z1606,Z1606⟩,(R u86 Z2792 86),Z3733⟩,⟨⟨(R u79 Z744 79),Z5832,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2027 u104 104),(R Z7762 u44 44),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u106 (R u90 Z3001 90) 106),(R Z4098 u76 76)⟩,⟨⟨Z986,(R Z6364 u88 88),Z986,Z986⟩,Z2345,Z3211,Z4456⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5034 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1401,(R Z7132 u44 44),Z1401,Z1401⟩,(R u113 Z2622 113),Z3510⟩,⟨⟨(R u15 Z519 15),Z5307,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7541 u44 44) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2846 127),Z3773⟩,⟨⟨(R u15 Z765 15),Z5978,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2165 106),(R (R (R Z7825 u40 40) u44 44) u104 104),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u63 Z3037 63),Z4148⟩,⟨⟨(R u86 Z1057 86),Z6536,(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u106 (R u102 Z2391 102) 106),(R u127 Z3258 127),Z4538⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5072,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1490,(R (R Z7214 u82 82) u88 88),Z1490,Z1490⟩,Z2682,Z3575⟩,⟨⟨(R u15 Z621 15),Z5595,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1821 36),(R Z7646 u92 92),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R Z2907 u88 88),Z3854⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R (R Z6076 u40 40) u70 70) u104 104),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,(R u106 Z2182 106),Z3100,Z4236⟩,⟨⟨Z1155,(R (R Z6642 u40 40) u104 104),Z1155,Z1155⟩,(R Z2477 u44 44),(R u127 Z3291 127),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4926 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1264 90),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2532 113),Z3417⟩,⟨⟨(R u79 Z346 79),Z5211,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u86 Z1540 86),(R (R (R Z7313 u40 40) u88 88) u104 104),(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u113 Z2739 113),Z3656⟩,⟨⟨Z704,Z5706,Z704,Z704⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z7734 u40 40) u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R u113 Z2958 113),Z3922⟩,⟨⟨Z971,(R Z6200 u82 82),Z971,Z971⟩,(R (R Z2293 u76 76) u100 100),(R u127 Z3165 127),Z4358⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4989 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1343,(R (R (R Z7019 u40 40) u70 70) u104 104),Z1343,Z1343⟩,(R u49 Z2550 49),Z3488⟩,⟨⟨Z460,Z5257,Z460,Z460⟩,⟨Z1629,(R (R Z7471 u40 40) u104 104),Z1629,Z1629⟩,(R u86 Z2797 86),Z3746⟩,⟨⟨(R u79 Z749 79),Z5868,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2108 u42 42),(R (R Z7781 u40 40) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u106 (R u90 Z3007 90) 106),(R Z4108 u76 76)⟩,⟨⟨Z994,(R Z6430 u44 44),Z994,Z994⟩,Z2352,Z3226,Z4464⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5051 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1411,(R (R (R Z7153 u40 40) u44 44) u104 104),Z1411,Z1411⟩,(R u113 Z2633 113),Z3519⟩,⟨⟨(R u79 Z555 79),Z5311,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z7549 u40 40) u88 88) u104 104),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u127 Z2852 127),Z3814⟩,⟨⟨(R u79 (R u72 Z792 72) 79),Z5990,(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨(R u106 Z2170 106),(R (R Z7829 u40 40) u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3051 127),Z4176⟩,⟨⟨(R u86 Z1111 86),Z6553,(R u86 Z1111 86),(R u86 Z1111 86)⟩,Z2401,(R u127 Z3263 127),Z4546⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z5124,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1496,(R (R (R Z7233 u44 44) u82 82) u92 92),Z1496,Z1496⟩,Z2691,Z3595⟩,⟨⟨(R u15 Z634 15),Z5605,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u36 Z1842 36) u44 44),(R Z7652 u92 92),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,(R (R Z2911 u88 88) u104 104),Z3863⟩,⟨⟨Z917,Z6120,Z917,Z917⟩,(R u106 Z2186 106),Z3111,Z4248⟩,⟨⟨(R Z1177 u88 88),Z6670,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R Z2501 u104 104),(R u127 Z3295 127),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4935 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1271 90),(R (R (R (R Z6952 u40 40) u70 70) u88 88) u104 104),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u113 Z2537 113),Z3434⟩,⟨⟨(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104),Z5220,(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104),(R (R (R u72 (R Z405 u70 70) 72) u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z7378 u40 40) u44 44) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2753,Z3683⟩,⟨⟨(R Z719 u70 70),Z5745,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u102 (R Z1975 u70 70) 102),(R Z7743 u44 44),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,(R Z2986 u42 42),(R Z4056 u76 76)⟩,⟨⟨Z977,(R Z6232 u82 82),Z977,Z977⟩,Z2318,Z3189,Z4366⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5004 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1366,(R Z7043 u82 82),Z1366,Z1366⟩,(R u113 Z2570 113),Z3495⟩,⟨⟨(R u106 Z492 106),Z5265,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1656 u88 88),(R (R (R (R Z7505 u40 40) u88 88) u92 92) u104 104),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u63 Z2814 63),Z3758⟩,⟨⟨(R u79 Z754 79),Z5872,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z2115 106),(R (R Z7801 u40 40) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u106 (R u90 Z3011 90) 106),(R Z4115 u76 76)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R Z6458 u92 92),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,(R (R Z2374 u38 38) u42 42),(R u127 Z3248 127),Z4492⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z5056 u76 76),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1447,(R (R Z7157 u40 40) u104 104),Z1447,Z1447⟩,Z2645,Z3542⟩,⟨⟨Z577,Z5441,Z577,Z577⟩,⟨(R u36 Z1773 36),(R Z7565 u88 88),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2880 u40 40),Z3829⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6002 u40 40) u104 104),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u106 Z2174 106),(R u127 Z3062 127),Z4188⟩,⟨⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R Z6576 u40 40) u104 104),(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,(R u63 (R u15 Z2421 15) 63),(R u63 Z3267 63),Z4632⟩⟩,⟨⟨⟨Z300,Z5144,Z300,Z300⟩,⟨Z1503,(R Z7256 u82 82),Z1503,Z1503⟩,(R Z2697 u100 100),Z3615⟩,⟨⟨(R u79 Z656 79),Z5639,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1891,(R Z7659 u92 92),Z1891,Z1891⟩,(R u49 Z2920 49),Z3873⟩,⟨⟨Z948,Z6132,Z948,Z948⟩,(R Z2214 u44 44),(R Z3121 u92 92),Z4322⟩,⟨⟨Z1189,(R (R (R Z6822 u40 40) u92 92) u104 104),Z1189,Z1189⟩,(R u49 Z2510 49),(R u127 Z3299 127),Z4720⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16994 ok16994)
