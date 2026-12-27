import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s19583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864791188308672536) (lf 57349) (lf 57349)) (node (lf 59927477723173) (lf 115455096930312) (lf 59927477723173) (lf 59927477723173)) (node (lf 138003542139083) (lf 120952453562404) (lf 138003542139083) (lf 138003542139083)) (lf 2105567)) (node (node (lf 95118293049477) (lf 8264979100320919928860) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538661720085) (lf 105015709335608) (lf 33538661720085) (lf 33538661720085)) (node (lf 1925283) (lf 134148204068924) (lf 1925283) (lf 1925283)) (lf 3178789)) (node (node (lf 963870385950048390) (lf 123158187999296) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109979) (lf 101159767834632) (lf 138001260109979) (lf 138001260109979)) (lf 7584210991) (lf 3514795)) (node (node (lf 8191210140627507527822) (lf 9297996781644673400884) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212746) (lf 1062926485121990668) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16577781943) (lf 123154966773776))) (node (node (node (lf 2483134469) (lf 117653516156952) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971407) (lf 76972794044428) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718605901) (lf 91266444918822) (lf 68725718605901) (lf 68725718605901)) (lf 8658034801)) (node (node (lf 9346855575561) (lf 9298167905236374257692) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 134148203995206) (lf 31339772698647) (lf 31339772698647)) (node (lf 7449927751) (lf 1098999263142936668) (lf 7449927751) (lf 7449927751)) (lf 3457327)) (node (node (lf 12550643867) (lf 131955757547606) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 120953259130888) (lf 35738221977629) (lf 35738221977629)) (lf 16175194349) (lf 3482023)) (node (node (lf 303139) (lf 9298167918430513791028) (lf 303139) (lf 303139)) (node (lf 15101190289) (lf 8707628896098669903892) (lf 15101190289) (lf 15101190289)) (lf 140754200477880) (lf 10469212184))) (node (node (node (lf 1188963496369373188) (lf 1135043453861691416) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 32439284441139) (lf 81370840555540) (lf 32439284441139) (lf 32439284441139)) (node (lf 139103322218653) (lf 1062942977796407338) (lf 139103322218653) (lf 139103322218653)) (lf 3187075)) (node (node (lf 10134659219) (lf 136351119769646) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 134153237332072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040960235) (lf 3375425)) (node (node (lf 85837127663781805736280076) (lf 6862999537914772619308) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 76970511859724) (lf 1564859) (lf 1564859)) (lf 16846315731) (lf 3539327)) (node (node (lf 127005875364007) (lf 9298276008120105762874) (lf 127005875364007) (lf 127005875364007)) (node (lf 679957) (lf 945837291111759892) (lf 679957) (lf 679957)) (lf 16846119099) (lf 12214255640))) (node (node (node (lf 13624500363) (lf 7084324429206577840156) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 129757338239012) (lf 1482805) (lf 1482805)) (node (lf 12987084341976450695200) (lf 1098979471933276216) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408145)) (node (node (lf 83417800140907063963435012) (lf 123157516910646) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136901614297269) (lf 81367887151112) (lf 136901614297269) (lf 136901614297269)) (lf 110016824881924623630630956) (lf 3391821)) (node (node (lf 270363) (lf 1116987273641558060) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 828739301277106188) (lf 56630687948871) (lf 56630687948871)) (lf 139104664461493) (lf 810727101253746704)) (node (node (lf 129205167038635) (lf 9298276019115222040654) (lf 129205167038635) (lf 129205167038635)) (node (lf 991319) (lf 93462515236900) (lf 991319) (lf 991319)) (lf 141304224653533) (lf 963864884028997656)))) (node (node (node (node (lf 1106053) (lf 963872580610506776) (lf 1106053) (lf 1106053)) (node (lf 15906218155) (lf 6980100104) (lf 15906218155) (lf 15906218155)) (node (lf 8191345281055680184474) (lf 129749620408356) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056415)) (node (node (lf 774704907278172292) (lf 7896071240443822080028) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 115455096930364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852597349) (lf 1062964968028782662) (lf 7852597349) (lf 7852597349)) (lf 3309861)) (node (node (lf 31337759285257) (lf 13825065036) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 101162049536008) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040943823) (lf 3309923)) (node (node (lf 6509830173) (lf 8043645206227906461748) (lf 6509830173) (lf 6509830173)) (node (lf 1495245658989871116) (lf 828743699055018004) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 66528440393833) (lf 6641602564839673528336))) (node (node (node (lf 1220741) (lf 1008919572671741976) (lf 1220741) (lf 1220741)) (node (lf 16174669997) (lf 860278798225293332) (lf 16174669997) (lf 16174669997)) (node (lf 8389402717) (lf 7748542329347709157414) (lf 8389402717) (lf 8389402717)) (lf 17249050873)) (node (node (lf 1224996691971768328) (lf 102266124582956) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407855638) (lf 111057654505546) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16040911015) (lf 3227955)) (node (node (lf 12550627467) (lf 131956025983066) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 6272559594774731063308) (lf 68723839311901) (lf 68723839311901)) (lf 1974509) (lf 3252619)) (node (node (lf 1368227) (lf 9150666024534118629430) (lf 1368227) (lf 1368227)) (node (lf 1974417) (lf 9002812830075578630164) (lf 1974417) (lf 1974417)) (lf 8389615723) (lf 837755296490422296))) (node (node (node (lf 2885787659) (lf 102265050841116) (lf 2885787659) (lf 2885787659)) (node (lf 102816619602099) (lf 1099000914557960212) (lf 102816619602099) (lf 102816619602099)) (node (lf 1135030266232520860) (lf 9002839868166017318962) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3318163)) (node (node (lf 12013723795) (lf 105565196386356) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 1099008066416705644) (lf 35737953558581) (lf 35737953558581)) (lf 16040943819) (lf 3506497)) (node (node (lf 121506572230805) (lf 7896017206044386557996) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806208975238779568160) (lf 1098955282677268492) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 8389566579) (lf 1335372)) (node (node (lf 1035927981061849222) (lf 8265105220901695832128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 761877) (lf 909808495569223700) (lf 761877) (lf 761877)) (lf 68727329366077) (lf 13825064984))) (node (node (node (lf 15944059559941) (lf 6862999529118679597084) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538661834789) (lf 860288695038050342) (lf 33538661834789) (lf 33538661834789)) (node (lf 1153045214564941984) (lf 9003002001051137835064) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277077)) (node (node (lf 98966516703378) (lf 105565599039546) (lf 98966516703378) (lf 98966516703378)) (node (lf 1116998273120780468) (lf 1062930883167813640) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 139104127639725) (lf 3490127)) (node (node (lf 1319063) (lf 9298167914032467279916) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 8707691942095406694412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1117027414004498612) (lf 1116971880478343184)) (node (node (lf 8633913991695816810658) (lf 9150666042126304673878) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8120885273) (lf 1098971775351734308) (lf 8120885273) (lf 8120885273)) (lf 1153060609606910172) (lf 1116987273641295896)))) (node (node (node (node (lf 1138823) (lf 105558217064472) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852366) (lf 666609717040283660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810525) (lf 1098993765584617508) (lf 1810525) (lf 1810525)) (lf 2023615)) (node (node (lf 5301985295) (lf 963856087936237596) (lf 5301985295) (lf 5301985295)) (node (lf 134702322573461) (lf 134148203995196) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852564517) (lf 945866979402203210) (lf 7852564517) (lf 7852564517)) (lf 3326247)) (node (node (lf 1946378259) (lf 16107044940) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026781) (lf 111055640952840) (lf 35738222026781) (lf 35738222026781)) (lf 16040714415) (lf 3309929)) (node (node (lf 4362346513) (lf 9298023803242437673012) (lf 4362346513) (lf 4362346513)) (node (lf 12322920488879339913230) (lf 945837291111481364) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8121131065) (lf 9297933711458680799248))) (node (node (node (lf 4764803079) (lf 1080981565829988376) (lf 4764803079) (lf 4764803079)) (node (lf 16174817453) (lf 81370236370964) (lf 16174817453) (lf 16174817453)) (node (lf 68725987057693) (lf 828755793951522858) (lf 68725987057693) (lf 68725987057693)) (lf 17249018097)) (node (node (lf 10805715085) (lf 123156845821996) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669491) (lf 115455701016658) (lf 135802102669491) (lf 135802102669491)) (lf 13282196226605860044900) (lf 3424567)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 7748299120674179547148) (lf 68723570745373) (lf 68723570745373)) (lf 7986896947) (lf 3375485)) (node (node (lf 10773348927599370608674) (lf 9298023806540972556346) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 133605361344659) (lf 828743702276407316) (lf 133605361344659) (lf 133605361344659)) (lf 16980599027) (lf 963856087935844376))) (node (node (node (lf 9597722763) (lf 117658213859356) (lf 9597722763) (lf 9597722763)) (node (lf 133603213615283) (lf 14965768228) (lf 133603213615283) (lf 133603213615283)) (node (lf 778331) (lf 909824988243640370) (lf 778331) (lf 778331)) (lf 3211529)) (node (node (lf 14161436819) (lf 119858847760436) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 828739301008310280) (lf 66524816023607) (lf 66524816023607)) (lf 15772246187) (lf 3211591)) (node (node (lf 121506840682637) (lf 9150404810258172526636) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 747674510937079820) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 8389566517) (lf 16107462768)) (node (node (lf 58827831894059) (lf 9298167925027583557696) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839151175) (lf 8707809040083765051412) (lf 5839151175) (lf 5839151175)) (lf 114852675792889672121417788) (lf 16107044888))) (node (node (node (lf 42334217805837) (lf 7896017197248293535772) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412517) (lf 1062972118746890278) (lf 64324987412517) (lf 64324987412517)) (node (lf 106994141370981130044981282) (lf 111057654333500) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473693)) (node (node (lf 1677910035) (lf 119859250413626) (lf 1677910035) (lf 1677910035)) (node (lf 1531963) (lf 4026826760) (lf 1531963) (lf 1531963)) (lf 1080994218402152620) (lf 3359067)) (node (node (lf 1269911) (lf 7084369478396991160372) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 1098955282677465100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986667575) (lf 9150287701274697891856)) (node (node (lf 1417261) (lf 81370235961352) (lf 1417261) (lf 1417261)) (node (lf 8120967193) (lf 97863514603556) (lf 8120967193) (lf 8120967193)) (lf 1056879) (lf 98961147199512)))) (node (node (node (node (lf 872488965) (lf 1008911876090232856) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 122604942311436) (lf 16040452267) (lf 16040452267)) (node (lf 53332555816989) (lf 129749620686884) (lf 53332555816989) (lf 53332555816989)) (lf 8658067577)) (node (node (lf 13892706439) (lf 8043744272225569259548) (lf 13892706439) (lf 13892706439)) (node (lf 134152566751380) (lf 120952655151174) (lf 134152566751380) (lf 134152566751380)) (node (lf 1892455) (lf 9003002015344788996178) (lf 1892455) (lf 1892455)) (lf 3260715)) (node (node (lf 3959644179) (lf 131955220676686) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860085) (lf 129749620326408) (lf 68723570860085) (lf 68723570860085)) (lf 1657395039200723052) (lf 3285391)) (node (node (lf 12953329821) (lf 1135006070465986612) (lf 12953329821) (lf 12953329821)) (node (lf 1843407) (lf 747678908983590932) (lf 1843407) (lf 1843407)) (lf 140754200477940) (lf 9150422809263519252496))) (node (node (node (lf 91269532598407) (lf 1117015860944044056) (lf 91269532598407) (lf 91269532598407)) (node (lf 1080969475363537040) (lf 945837291984273428) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 68725718491165) (lf 1062942977796128810) (lf 68725718491165) (lf 68725718491165)) (lf 17248952513)) (node (node (lf 1543675923) (lf 98967723868206) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 1099000918718709842) (lf 100617327796375) (lf 100617327796375)) (lf 1621361844068098148) (lf 3440955)) (node (node (lf 51131384569877) (lf 138555109113976) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 747674506507878412) (lf 516155) (lf 516155)) (lf 16443662547) (lf 3539325)) (node (node (lf 1368103) (lf 8265105217603160948794) (lf 1368103) (lf 1368103)) (node (lf 133055538421906) (lf 81370840268820) (lf 133055538421906) (lf 133055538421906)) (lf 16846315739) (lf 1134992876326060056))) (node (node (node (lf 11476787339) (lf 136349911810076) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 122609640030244) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1827035) (lf 909828284765143096) (lf 1827035) (lf 1827035)) (lf 3178765)) (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119897) (lf 76972793364488) (lf 66524279119897) (lf 66524279119897)) (lf 68727060930637) (lf 3162443)) (node (node (lf 990879889489084564) (lf 8265006130714777223212) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 581699) (lf 765688909446594572) (lf 581699) (lf 581699)) (lf 139104664576181) (lf 1116998268757762112)) (node (node (lf 102816082665643) (lf 1008923970718318668) (lf 102816082665643) (lf 102816082665643)) (node (lf 122060220809366) (lf 1098959680724336660) (lf 122060220809366) (lf 122060220809366)) (lf 139105067245789) (lf 810742494416699416))) (node (node (node (lf 95117487743115) (lf 7084369465202851627036) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325524332597) (lf 97862910705714) (lf 64325524332597) (lf 64325524332597)) (node (lf 1876131) (lf 120953259130940) (lf 1876131) (lf 1876131)) (lf 3408159)) (node (node (lf 14429642899) (lf 138550948364346) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 93462515236872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1957999) (lf 3375457)) (node (node (lf 1237135) (lf 7084387492795500675124) (lf 1237135) (lf 1237135)) (node (lf 128657491869899) (lf 909804097522712588) (lf 128657491869899) (lf 128657491869899)) (lf 16712130743) (lf 102264245534736)) (node (node (lf 33538124898317) (lf 6375833608) (lf 33538124898317) (lf 33538124898317)) (node (lf 104576584825608357357961242) (lf 1098979471933243428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457138689183988937637950) (lf 1008905279020367896))))) (node (node (node (node (node (lf 155655) (lf 1080963973643681816) (lf 155655) (lf 155655)) (node (lf 59926403915789) (lf 122609640030216) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733373595) (lf 6979813412) (lf 121510733373595) (lf 121510733373595)) (lf 2105535)) (node (node (lf 702640716170477700) (lf 9150422815860589019164) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524299813) (lf 1062972119954849848) (lf 64325524299813) (lf 64325524299813)) (node (lf 1089999768121016482) (lf 1099008059235991612) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3195173)) (node (node (lf 13745439023113) (lf 131954281152576) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260044443) (lf 909828284765110280) (lf 138001260044443) (lf 138001260044443)) (lf 7449731119) (lf 3539297)) (node (node (lf 2214830105) (lf 864790089602433076) (lf 2214830105) (lf 2214830105)) (node (lf 59929625469003) (lf 1098955282677825548) (lf 59929625469003) (lf 59929625469003)) (lf 16577650871) (lf 131951059927056))) (node (node (node (lf 2483200005) (lf 131948912148504) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959233624260750) (lf 1062926485121916940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398229021) (lf 1062940778772791334) (lf 51133398229021) (lf 51133398229021)) (lf 8657969249)) (node (node (lf 18143082815497) (lf 9150666010240467468316) (lf 18143082815497) (lf 18143082815497)) (node (lf 65424767508519) (lf 134155384815686) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986798663) (lf 1099008059235991656) (lf 7986798663) (lf 7986798663)) (lf 3506479)) (node (node (lf 14698127515) (lf 136353804124246) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 129749620686856) (lf 68723839311925) (lf 68723839311925)) (lf 1974511) (lf 3506545)) (node (node (lf 319523) (lf 9298239976024551850036) (lf 319523) (lf 319523)) (node (lf 16174932113) (lf 9002776801278559600660) (lf 16174932113) (lf 16174932113)) (lf 140754200461496) (lf 774704900767711256))) (node (node (node (lf 1188963496839159814) (lf 94568469331996) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 92487031319406406334308386) (lf 122605479460884) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138553499295962) (lf 1098971775352242218) (lf 138553499295962) (lf 138553499295962)) (lf 3195139)) (node (node (lf 10403094675) (lf 138550143057966) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 134148204068959) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16846266603) (lf 3408193)) (node (node (lf 85837127663780156267462668) (lf 7084360466799689891884) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 945832893064970252) (lf 1564855) (lf 1564855)) (lf 16846315699) (lf 12885426211)) (node (node (lf 819750800901554310) (lf 1116998268757835840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6241804309) (lf 81370840350740) (lf 6241804309) (lf 6241804309)) (lf 9298289549712696230074) (lf 12482723864))) (node (node (node (lf 1155085) (lf 8264916049926136627228) (lf 1155085) (lf 1155085)) (node (lf 33538930286643) (lf 134148203995172) (lf 33538930286643) (lf 33538930286643)) (node (lf 17248821469) (lf 909828286778523704) (lf 17248821469) (lf 17248821469)) (lf 3457297)) (node (node (lf 99516339626131) (lf 131953610063926) (lf 99516339626131) (lf 99516339626131)) (node (lf 136902151184567) (lf 909808493555515400) (lf 136902151184567) (lf 136902151184567)) (lf 110016382146554406048989228) (lf 3490125)) (node (node (lf 221199) (lf 8265105209906579554348) (lf 221199) (lf 221199)) (node (lf 12027736550504854511682) (lf 7748461250260765179916) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1135043461982863588) (lf 864770297587499024)) (node (node (lf 102816082649227) (lf 8265123247394833252438) (lf 102816082649227) (lf 102816082649227)) (node (lf 712729) (lf 93463186325540) (lf 712729) (lf 712729)) (lf 139104664527069) (lf 981879282806915096)))) (node (node (node (node (lf 1138821) (lf 1008908577555300376) (lf 1138821) (lf 1138821)) (node (lf 15906218125) (lf 129749620613128) (lf 15906218125) (lf 15906218125)) (node (lf 9224371956933029675162) (lf 945866977925742628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056383)) (node (node (lf 774704907479523460) (lf 8265006121918684200988) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 93091568025198314593222676) (lf 6979838012) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7047258149) (lf 1098993765584617542) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 1677893641) (lf 14362001484) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998013082) (lf 1062950674377408520) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16040943791) (lf 3342691)) (node (node (lf 2214797329) (lf 8265006135112823734324) (lf 2214797329) (lf 2214797329)) (node (lf 1495254456089550860) (lf 81367887282196) (lf 1495254456089550860) (lf 1495254456089550860)) (lf 66528440295481) (lf 6862963493724590800912))) (node (node (node (lf 1105927) (lf 1117005965339246616) (lf 1105927) (lf 1105927)) (node (lf 12953444497) (lf 765693306889125908) (lf 12953444497) (lf 12953444497)) (node (lf 6510321693) (lf 909818391173873702) (lf 6510321693) (lf 6510321693)) (lf 17249050865)) (node (node (lf 9731956877) (lf 105564659515436) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 1062972121162809418) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16577781927) (lf 3424565)) (node (node (lf 14698111115) (lf 136354072559706) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 6789068428839538032652) (lf 33538661785629) (lf 33538661785629)) (lf 7986913395) (lf 3449251)) (node (node (lf 1400995) (lf 7896071256936496496698) (lf 1400995) (lf 1400995)) (node (lf 131956429406352) (lf 828743699323617300) (lf 131956429406352) (lf 131956429406352)) (lf 8389615707) (lf 864776894657298456))) (node (node (node (lf 5033271307) (lf 105563585773596) (lf 5033271307) (lf 5033271307)) (node (lf 100617462112403) (lf 105014500835364) (lf 100617462112403) (lf 100617462112403)) (node (lf 138553297944732) (lf 990889780730888242) (lf 138553297944732) (lf 138553297944732)) (lf 3326211)) (node (node (lf 14161207443) (lf 12080218164) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 666609712007053320) (lf 31339772813337) (lf 31339772813337)) (lf 16040943787) (lf 3522881)) (node (node (lf 121506572230797) (lf 8043591158634331406380) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 6272640659568023879692) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7852679221) (lf 622659)) (node (node (lf 8486322024707295297670) (lf 9150548936441364922432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 958485) (lf 9002920916466635718676) (lf 958485) (lf 958485)) (lf 114852675792889672658419804) (lf 14362001432))) (node (node (node (lf 24740957921293) (lf 7084360458003596869660) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538661834773) (lf 105014501015590) (lf 33538661834773) (lf 33538661834773)) (node (lf 843877) (lf 120952453644348) (lf 843877) (lf 843877)) (lf 3293461)) (node (node (lf 98966046916740) (lf 12482871354) (lf 98966046916740) (lf 98966046916740)) (node (lf 136351858475188) (lf 1098959680723648520) (lf 136351858475188) (lf 136351858475188)) (lf 139104396091565) (lf 3539279)) (node (node (lf 1319055) (lf 7084360467899201519662) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 9002839847275296391180) (lf 1663051) (lf 1663051)) (lf 1135041812513980596) (lf 1134986279256260624)) (node (node (lf 8633859947400709554314) (lf 9150666047623862812768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 991329) (lf 828760191729549348) (lf 991329) (lf 991329)) (lf 1139548161054703836) (lf 1135001672419213336)))) (node (node (node (node (lf 1204359) (lf 927847081589604376) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594819598) (lf 1004384090159480844) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510321755) (lf 120953259130916) (lf 6510321755) (lf 6510321755)) (lf 1958111)) (node (node (lf 11745222795) (lf 1116978477548535836) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 111057050353734) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443613413) (lf 990902975675990090) (lf 16443613413) (lf 16443613413)) (lf 3162411)) (node (node (lf 1946378251) (lf 16643981388) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311931) (lf 115454224334856) (lf 68723839311931) (lf 68723839311931)) (lf 8855513644349823500462) (lf 3178861)) (node (node (lf 6509830161) (lf 927840484519936052) (lf 6509830161) (lf 6509830161)) (node (lf 16040714443) (lf 81370840072212) (lf 16040714443) (lf 16040714443)) (lf 8121032761) (lf 7084360451406527102992))) (node (node (node (lf 4765048839) (lf 1117010363385823256) (lf 4765048839) (lf 4765048839)) (node (lf 105564794618000) (lf 122605479182356) (lf 105564794618000) (lf 105564794618000)) (node (lf 8389369933) (lf 990885382684377130) (lf 8389369933) (lf 8389369933)) (lf 17249018081)) (node (node (lf 1187981) (lf 131952938975276) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 122609640210514) (lf 101717107859607) (lf 101717107859607)) (lf 1621357445551800420) (lf 3506487)) (node (node (lf 33537051025421) (lf 138553498501216) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714816837451367415836) (lf 666609717644263436) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 7718199347) (lf 3391869)) (node (node (lf 10773348923200854310916) (lf 1116994970222952506) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 133055538446547) (lf 8707691946493453205524) (lf 133055538446547) (lf 133055538446547)) (lf 16980599019) (lf 1008892084880637976))) (node (node (node (lf 10403029131) (lf 119857237147676) (lf 10403029131) (lf 10403029131)) (node (lf 102816619585683) (lf 6375915556) (lf 102816619585683) (lf 102816619585683)) (node (lf 778327) (lf 990889781536456754) (lf 778327) (lf 778327)) (lf 3227913)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 76969840574472) (lf 66524279136281) (lf 66524279136281)) (lf 1941613) (lf 3227975)) (node (node (lf 121506572181645) (lf 7084387488397454164012) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526433) (lf 8707610877302113878028) (lf 12953526433) (lf 12953526433)) (lf 112434676557187077582389300) (lf 16912769148)) (node (node (lf 90068884532267570048622626) (lf 9150666030031676768320) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5839052823) (lf 990873288862040084) (lf 5839052823) (lf 5839052823)) (lf 114852565098911132447113276) (lf 16643981336))) (node (node (node (lf 81000834017446539126980612) (lf 8264952078723155656732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987412501) (lf 1098983323579875366) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892581) (lf 1098989367538040892) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 3691192343) (lf 123157785346106) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 129749620129800) (lf 33539064487979) (lf 33539064487979)) (lf 1135039063399415980) (lf 3391835)) (node (node (lf 1269903) (lf 7896026217641687826484) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 945832893065248780) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16712130803) (lf 94567664025616)) (node (node (lf 33538124898341) (lf 6375637000) (lf 33538124898341) (lf 33538124898341)) (node (lf 1549304248956272664) (lf 1098976173398310948) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 1007735) (lf 927840484519739416)))) (node (node (node (node (lf 1409359877) (lf 1080969471201902616) (lf 1409359877) (lf 1409359877)) (node (lf 11745419407) (lf 1004418175020449804) (lf 11745419407) (lf 11745419407)) (node (lf 6241869901) (lf 134148204068900) (lf 6241869901) (lf 6241869901)) (lf 8658067569)) (node (node (lf 13892968591) (lf 8265105201110486532124) (lf 13892968591) (lf 13892968591)) (node (lf 134152768102548) (lf 6980100166) (lf 134152768102548) (lf 134152768102548)) (node (lf 7986815079) (lf 1062964968028962898) (lf 7986815079) (lf 7986815079)) (lf 3309867)) (node (node (lf 6107389979) (lf 136353267253326) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 134148203708424) (lf 33539064438813) (lf 33539064438813)) (lf 1657395039200723048) (lf 3375473)) (node (node (lf 15100813469) (lf 8855364995867386429492) (lf 15100813469) (lf 15100813469)) (node (lf 1974479) (lf 6789167512429386874900) (lf 1974479) (lf 1974479)) (lf 1153058410315284664) (lf 9150449830861283524624))) (node (node (node (lf 13745036271623) (lf 1135030259721961496) (lf 13745036271623) (lf 13745036271623)) (node (lf 131954281660560) (lf 1004418175557320724) (lf 131954281660560) (lf 131954281660560)) (node (lf 139103322218715) (lf 909820590197129258) (lf 139103322218715) (lf 139103322218715)) (lf 17248821441)) (node (node (lf 3422724115) (lf 113261375242286) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 120953259155548) (lf 135801968418983) (lf 135801968418983)) (lf 7315742795) (lf 3506491)) (node (node (lf 51131384569869) (lf 6641611587432091074604) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 765688905285795852) (lf 516151) (lf 516151)) (lf 16443662515) (lf 3359103)) (node (node (lf 10847144907794593103878) (lf 8855401027962940342330) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089990970954113170) (lf 1062930883168141332) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16846315707) (lf 11543085080))) (node (node (node (lf 13624270987) (lf 138548935098396) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 120952655151140) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827031) (lf 990893079265771576) (lf 1827031) (lf 1827031)) (lf 3244301)) (node (node (lf 1946361877) (lf 102266795671606) (lf 1946361877) (lf 1946361877)) (node (lf 66524816023577) (lf 1062926485121237000) (lf 66524816023577) (lf 66524816023577)) (lf 68727060930605) (lf 3195211)) (node (node (lf 990879889489084556) (lf 9150449846254446313516) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 614467) (lf 8707628891700623392780) (lf 614467) (lf 614467)) (lf 139104933028069) (lf 702640708586242064)) (node (node (lf 96218878664843) (lf 1117010363385823308) (lf 96218878664843) (lf 96218878664843)) (node (lf 1108007568553951382) (lf 9003074038853966594068) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139105067180253) (lf 819749693805658136))) (node (node (node (lf 95118293049483) (lf 7084387479601361141788) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638464533) (lf 1062972119552196658) (lf 31339638464533) (lf 31339638464533)) (node (lf 1925351) (lf 1062970465587003452) (lf 1925351) (lf 1925351)) (lf 3473695)) (node (node (lf 12282159239) (lf 12885524544) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 1062942977795899400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7584211051) (lf 3408225)) (node (node (lf 1564823) (lf 837768491838160948) (lf 1564823) (lf 1564823)) (node (lf 119860593516682) (lf 945832894541742092) (lf 119860593516682) (lf 119860593516682)) (lf 16577880279) (lf 105562780467216)) (node (node (lf 59927477723179) (lf 6375915528) (lf 59927477723179) (lf 59927477723179)) (node (lf 104576584825608357357895706) (lf 4698112036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105595) (lf 1080962874132037656))))) (node (node (node (node (node (lf 155659) (lf 1116992771199516696) (lf 155659) (lf 155659)) (node (lf 59927477723149) (lf 120952655151112) (lf 59927477723149) (lf 59927477723149)) (node (lf 138003407790235) (lf 129749620326436) (lf 138003407790235) (lf 138003407790235)) (lf 2056439)) (node (node (lf 774698310208405636) (lf 9297996768450533867548) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325524299797) (lf 1098983324787834936) (lf 64325524299797) (lf 64325524299797)) (node (lf 1876069) (lf 945866977925742662) (lf 1876069) (lf 1876069)) (lf 3227941)) (node (node (lf 31337759301641) (lf 136352327729216) (lf 31337759301641) (lf 31337759301641)) (node (lf 855786745484361882) (lf 945857082320945160) (lf 855786745484361882) (lf 855786745484361882)) (lf 16175194347) (lf 3162467)) (node (node (lf 2214830097) (lf 7600923348458071916596) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710733) (lf 9003074034455920082956) (lf 59928551710733) (lf 59928551710733)) (lf 9150697582724241866934) (lf 136349106503696))) (node (node (node (lf 10000375941) (lf 136347495530520) (lf 10000375941) (lf 10000375941)) (node (lf 12953444525) (lf 81370236092436) (lf 12953444525) (lf 12953444525)) (node (lf 68725718605853) (lf 1098969576328626214) (lf 68725718605853) (lf 68725718605853)) (lf 8657969217)) (node (node (lf 1224996691971784716) (lf 9298275991627431346204) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 65424767508503) (lf 1004418179181199434) (lf 65424767508503) (lf 65424767508503)) (lf 7986798631) (lf 3522863)) (node (node (lf 12550627475) (lf 138552827412566) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 134148204068872) (lf 35738221912093) (lf 35738221912093)) (lf 17248952557) (lf 3539313)) (node (node (lf 352291) (lf 8855301946572114755638) (lf 352291) (lf 352291)) (node (lf 1974497) (lf 801722101559345172) (lf 1974497) (lf 1974497)) (lf 2056315) (lf 810733698323546136))) (node (node (node (lf 1188963496839159812) (lf 98966515908636) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 92487031301390908245950482) (lf 1062930883168428052) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123160135155868) (lf 9003074050948594499626) (lf 123160135155868) (lf 123160135155868)) (lf 3219847)) (node (node (lf 12013707411) (lf 100067638165556) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 134155384815720) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906726091) (lf 3440961)) (node (node (lf 85837127663781805736230924) (lf 810742496027377708) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 76972793561100) (lf 1564847) (lf 1564847)) (lf 16309182643) (lf 12885450816)) (node (node (lf 1035927981531652258) (lf 1135012667535753280) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7852417045) (lf 1062930883168223252) (lf 7852417045) (lf 7852417045)) (lf 2072701) (lf 12885426200))) (node (node (node (lf 15944059559947) (lf 9297933718055750565916) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638579237) (lf 860280998456541222) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101304993) (lf 8117513249515194957880) (lf 15101304993) (lf 15101304993)) (lf 3490065)) (node (node (lf 99516339626117) (lf 136351656640566) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184565) (lf 990873288056143880) (lf 136902151184565) (lf 136902151184565)) (lf 110016824868412175078228012) (lf 3359055)) (node (node (lf 86441664369572614215221262) (lf 9150548925446248644652) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 8117396131735627300876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9298276040563618513076) (lf 963849490866044944)) (node (node (lf 129205167055019) (lf 8855446079352376918102) (lf 129205167055019) (lf 129205167055019)) (node (lf 8120967255) (lf 990885382684229668) (lf 8120967255) (lf 8120967255)) (lf 1153060609606975724) (lf 1008900880973791256)))) (node (node (node (node (lf 1204357) (lf 1080966172666970136) (lf 1204357) (lf 1204357)) (node (lf 129753983303820) (lf 129757338238984) (lf 129753983303820) (lf 129753983303820)) (node (lf 9224371956933029609626) (lf 111057654333476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023663)) (node (node (lf 3154255887) (lf 9150449837458353291292) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740181) (lf 6980100156) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852630117) (lf 120953259130950) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 3825410069) (lf 14630469708) (lf 3825410069) (lf 3825410069)) (node (lf 35738222026805) (lf 1098979471933243400) (lf 35738222026805) (lf 35738222026805)) (lf 16040911055) (lf 3178857)) (node (node (lf 4362346521) (lf 8855301945472603127860) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 81368558370836) (lf 1695823) (lf 1695823)) (lf 8121131113) (lf 7084324422609508073488))) (node (node (node (lf 1543577607) (lf 1135020364117164056) (lf 1543577607) (lf 1543577607)) (node (lf 16174817455) (lf 1004396185324437524) (lf 16174817455) (lf 16174817455)) (node (lf 68725987057741) (lf 990883184466690086) (lf 68725987057741) (lf 68725987057741)) (lf 17249050849)) (node (node (lf 1187983) (lf 11543347244) (lf 1187983) (lf 1187983)) (node (lf 101717107957927) (lf 1099000918181838922) (lf 101717107957927) (lf 101717107957927)) (lf 135255904018598) (lf 3522869)) (node (node (lf 14698373275) (lf 138553095848026) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 666609714691473420) (lf 68723570810925) (lf 68723570810925)) (lf 7852679251) (lf 3187075)) (node (node (lf 1466531) (lf 8265006138411358617658) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 828743699994705940) (lf 6107619411) (lf 6107619411)) (lf 8389615675) (lf 85767007469592))) (node (node (node (lf 2885902347) (lf 10469605404) (lf 2885902347) (lf 2885902347)) (node (lf 133602945179827) (lf 91265840758820) (lf 133602945179827) (lf 133602945179827)) (node (lf 138553499295900) (lf 97863514685490) (lf 138553499295900) (lf 138553499295900)) (lf 3350935)) (node (node (lf 12013756563) (lf 113261777895476) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 76968229961736) (lf 66524279136309) (lf 66524279136309)) (lf 16846250187) (lf 3547567)) (node (node (lf 88521223348365) (lf 9297969755648862617644) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 747674507984289804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8389599349) (lf 15033172003)) (node (node (lf 1400875) (lf 9150566950839874437184) (lf 1400875) (lf 1400875)) (node (lf 7852498965) (lf 8117513229723985657876) (lf 7852498965) (lf 7852498965)) (lf 114852675792889672658419772) (lf 14630469656))) (node (node (node (lf 42333143965709) (lf 810733699934355484) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524299827) (lf 945860936248999974) (lf 64325524299827) (lf 64325524299827)) (node (lf 876647) (lf 6979895356) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 810733704834072708) (lf 113262180548666) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136352328261814) (lf 93461307228168) (lf 136352328261814) (lf 136352328261814)) (lf 139104127590573) (lf 3162451)) (node (node (lf 1564833) (lf 8264952088618760306734) (lf 1564833) (lf 1564833)) (node (lf 50033081294923) (lf 76972793757708) (lf 50033081294923) (lf 50033081294923)) (lf 1135043461982748852) (lf 85771570872336)) (node (node (lf 8633913990596238000266) (lf 9298276037806919712880) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 794649) (lf 97860561813540) (lf 794649) (lf 794649)) (lf 1153060609204256988) (lf 819754091852234776)))) (node (node (node (node (lf 1204363) (lf 963875879145439256) (lf 1204363) (lf 1204363)) (node (lf 11745452199) (lf 860278797688422412) (lf 11745452199) (lf 11745452199)) (node (lf 53332555817037) (lf 1062970465587003428) (lf 53332555817037) (lf 53332555817037)) (lf 1958079)) (node (node (lf 13892706443) (lf 1134992876326453276) (lf 13892706443) (lf 13892706443)) (node (lf 101167217918100) (lf 115455096930374) (lf 101167217918100) (lf 101167217918100)) (node (lf 1941733) (lf 1098989367538286666) (lf 1941733) (lf 1941733)) (lf 3195179)) (node (node (lf 3959660571) (lf 16912449612) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504365) (lf 120952453562376) (lf 33539064504365) (lf 33539064504365)) (lf 1974385) (lf 3244397)) (node (node (lf 6510092321) (lf 963869282075770932) (lf 6510092321) (lf 6510092321)) (node (lf 13893197967) (lf 1062930883167944724) (lf 13893197967) (lf 13893197967)) (lf 136905775554745) (lf 7896017190651223769104))) (node (node (node (lf 11208351879) (lf 1135024762163740696) (lf 11208351879) (lf 11208351879)) (node (lf 131954281660588) (lf 909808494965243924) (lf 131954281660588) (lf 131954281660588)) (node (lf 6241755165) (lf 93465468174378) (lf 6241755165) (lf 6241755165)) (lf 17249018049)) (node (node (lf 1319057) (lf 136350985551916) (lf 1319057) (lf 1319057)) (node (lf 135802102669479) (lf 1062964968028889170) (lf 135802102669479) (lf 135802102669479)) (lf 1621361843598311524) (lf 3178809)) (node (node (lf 33537050976269) (lf 136355548954736) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714830349899516968988) (lf 8707529812508821061644) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16577896691) (lf 3416479)) (node (node (lf 10773348927598900822020) (lf 1135009369000869946) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119861130453138) (lf 9002839851673342902292) (lf 119861130453138) (lf 119861130453138)) (lf 16980599003) (lf 1080949679992307736))) (node (node (node (lf 11476770955) (lf 123155772080156) (lf 11476770955) (lf 11476770955)) (node (lf 133603213598867) (lf 111057050353700) (lf 133603213598867) (lf 133603213598867)) (node (lf 778319) (lf 8707854092572713254962) (lf 778319) (lf 778319)) (lf 3293449)) (node (node (lf 1677893651) (lf 131953475846196) (lf 1677893651) (lf 1677893651)) (node (lf 35737953542169) (lf 945832893064773640) (lf 35737953542169) (lf 35737953542169)) (lf 68727060930667) (lf 3293511)) (node (node (lf 720662262378037388) (lf 7896071249239915102252) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17248559289) (lf 765688906493804556) (lf 17248559289) (lf 17248559289)) (lf 139104933028083) (lf 98961147199523)) (node (node (lf 90068884478223274941366282) (lf 9298276011418640646208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804116164759) (lf 9003001981259928535060) (lf 135804116164759) (lf 135804116164759)) (lf 114852675792886373586534460) (lf 16912449560))) (node (node (node (lf 81000834017453136196747268) (lf 8855247889082935050268) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538930286629) (lf 93465468461098) (lf 33538930286629) (lf 33538930286629)) (node (lf 1925349) (lf 115455700910140) (lf 1925349) (lf 1925349)) (lf 3522845)) (node (node (lf 5838921751) (lf 131953878499386) (lf 5838921751) (lf 5838921751)) (node (lf 33539064422427) (lf 91263491948552) (lf 33539064422427) (lf 33539064422427)) (lf 1135037413930598572) (lf 3490139)) (node (node (lf 1564827) (lf 9150404814656219037748) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 76972793839628) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130791) (lf 98965710602256)) (node (node (lf 24741897609229) (lf 14965571592) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 101159096746020) (lf 1794139) (lf 1794139)) (lf 1007727) (lf 963869282075574296)))) (node (node (node (node (lf 2483101701) (lf 1116998268757737496) (lf 2483101701) (lf 2483101701)) (node (lf 16040452263) (lf 1004423672578670604) (lf 16040452263) (lf 16040452263)) (node (lf 8389369947) (lf 1099008059235991588) (lf 8389369947) (lf 8389369947)) (lf 8658067553)) (node (node (lf 7600842263877932630150) (lf 8855401011470265925660) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 129749620613190) (lf 1499191) (lf 1499191)) (node (lf 7047274567) (lf 1098993765584797778) (lf 7047274567) (lf 7047274567)) (lf 3326251)) (node (node (lf 10537361555) (lf 138552290541646) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 111057654333448) (lf 68723570860061) (lf 68723570860061)) (lf 1657395039200706664) (lf 3408241)) (node (node (lf 12953329809) (lf 9298086853637220974644) (lf 12953329809) (lf 12953329809)) (node (lf 1695889) (lf 765693304540315668) (lf 1695889) (lf 1695889)) (lf 1153058410315284664) (lf 1116971880478769168))) (node (node (node (lf 9739988966106397196292) (lf 1117024657037197336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131954281644176) (lf 990873288258060308) (lf 131954281644176) (lf 131954281644176)) (node (lf 123709890977949) (lf 990885383489945642) (lf 123709890977949) (lf 123709890977949)) (lf 9482761497348356702400)) (node (node (lf 5570207763) (lf 123156980039726) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 1099000919389798492) (lf 135801968320663) (lf 135801968320663)) (lf 7315742763) (lf 3277117)) (node (node (lf 85837127537679366701088780) (lf 7084333445201925619756) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 828739301008506892) (lf 516143) (lf 516143)) (lf 16577880275) (lf 3383707)) (node (node (lf 10847144912192639614982) (lf 9298167921729048674362) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 761939) (lf 1098959680723976212) (lf 761939) (lf 761939)) (lf 16846250203) (lf 11677319192))) (node (node (node (lf 11476885643) (lf 6641602571436743295004) (lf 11476885643) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 6980100132) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827023) (lf 101162049568824) (lf 1827023) (lf 1827023)) (lf 3293453)) (node (node (lf 3556974613) (lf 105565330604086) (lf 3556974613) (lf 3556974613)) (node (lf 11511308765289750364184) (lf 81366276538376) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 62129722466349) (lf 3244363)) (node (node (lf 990878240020267148) (lf 9298023798844391161900) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 9002776796880513089548) (lf 680003) (lf 680003)) (lf 139104933028021) (lf 9663873040)) (node (node (lf 129204361732267) (lf 1135026961187029068) (lf 129204361732267) (lf 129204361732267)) (node (lf 135254830145686) (lf 91263491948580) (lf 135254830145686) (lf 135254830145686)) (lf 141304224719085) (lf 864785690750451736))) (node (node (node (lf 95117487743109) (lf 837755297698627612) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864357) (lf 105015708975160) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990887) (lf 1098999263142838332) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 14429642887) (lf 113262583201856) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 97860561813512) (lf 102816351084699) (lf 102816351084699)) (lf 7584211047) (lf 3473761)) (node (node (lf 1826967) (lf 7896044232040197341236) (lf 1826967) (lf 1826967)) (node (lf 128656686538890) (lf 990868890815528972) (lf 128656686538890) (lf 128656686538890)) (lf 16577880247) (lf 9664299024)) (node (node (lf 59926403964941) (lf 14965850120) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510733439179) (lf 111055640952868) (lf 121510733439179) (lf 121510733439179)) (lf 2105591) (lf 1116991671687872536))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864793387331960856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234445) (lf 122610311200776) (lf 11611234445) (lf 11611234445)) (node (lf 9224371956933029675210) (lf 134148203708452) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056431)) (node (node (lf 774704907479523466) (lf 864776895462899740) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64324987297813) (lf 6375915580) (lf 64324987297813) (lf 64324987297813)) (node (lf 7315726437) (lf 111057654333510) (lf 7315726437) (lf 7315726437)) (lf 3260709)) (node (node (lf 18143619751945) (lf 138551351017536) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004372998078634) (lf 990893079265738760) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16175194343) (lf 3195235)) (node (node (lf 4362346525) (lf 7896071253637961613364) (lf 4362346525) (lf 4362346525)) (node (lf 59929625468941) (lf 801722100888141844) (lf 59929625468941) (lf 59929625468941)) (lf 2039929) (lf 138548129792016))) (node (node (node (lf 1155205) (lf 138546787221528) (lf 1155205) (lf 1155205)) (node (lf 11745468561) (lf 122605478903828) (lf 11745468561) (lf 11745468561)) (node (lf 6510321741) (lf 1062940778772873254) (lf 6510321741) (lf 6510321741)) (lf 8657838145)) (node (node (lf 1224996691971784712) (lf 98967589650476) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 111063493050442) (lf 65424633258023) (lf 65424633258023)) (lf 6912794663) (lf 3162419)) (node (node (lf 14698111123) (lf 123159932829786) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311917) (lf 666609713080860684) (lf 68723839311917) (lf 68723839311917)) (lf 17248952557) (lf 3277173)) (node (node (lf 417827) (lf 9150449851752004452406) (lf 417827) (lf 417827)) (node (lf 1843345) (lf 801722104512135188) (lf 1843345) (lf 1843345)) (lf 8389615731) (lf 819740897712504856))) (node (node (node (lf 1138699) (lf 100066027552796) (lf 1138699) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 1062972117538930708) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1135030266232520860) (lf 828760191998033970) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3293443)) (node (node (lf 14161191059) (lf 102266661453876) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1099008059235991647) (lf 1515577) (lf 1515577)) (lf 15906726059) (lf 3473729)) (node (node (lf 86322065875085) (lf 7600869300864496861228) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1062926485121433612) (lf 1581121) (lf 1581121)) (lf 2007157) (lf 622627)) (node (node (lf 1035923583015338118) (lf 9150512907644345892928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 958557) (lf 1098959680724058132) (lf 958557) (lf 958557)) (lf 68727329366109) (lf 622616))) (node (node (node (lf 42332338626571) (lf 6715425576528734748700) (lf 42332338626571) (lf 42332338626571)) (node (lf 64325255864371) (lf 860285396503117862) (lf 64325255864371) (lf 64325255864371)) (node (lf 141302345474209) (lf 990893080071340088) (lf 141302345474209) (lf 141302345474209)) (lf 3522833)) (node (node (lf 85771907383428) (lf 138550679928886) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897460) (lf 81370839941128) (lf 105565532897460) (lf 105565532897460)) (lf 132507057873069) (lf 3408207)) (node (node (lf 1319067) (lf 9150593961442522431532) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 828739304229896204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1135043461982863540) (lf 1008885487810838544)) (node (node (lf 6862972516324592599178) (lf 9150593984532266614870) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510272537) (lf 1062942977795899428) (lf 6510272537) (lf 6510272537)) (lf 1153060609606975708) (lf 1080958476085461016)))) (node (node (node (node (lf 1335429) (lf 1135009369000722456) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 134148203995144) (lf 1433647) (lf 1433647)) (node (lf 9224371956382669815962) (lf 1062964968028782628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023647)) (node (node (lf 5301739535) (lf 9298023790048298139676) (lf 5301739535) (lf 5301739535)) (node (lf 134702591025331) (lf 129757338239036) (lf 134702591025331) (lf 134702591025331)) (node (lf 7315693605) (lf 134148204068934) (lf 7315693605) (lf 7315693605)) (lf 3309863)) (node (node (lf 3825410057) (lf 15033172044) (lf 3825410057) (lf 3825410057)) (node (lf 35738222026797) (lf 4698112008) (lf 35738222026797) (lf 35738222026797)) (lf 16040911023) (lf 3211625)) (node (node (lf 6509830169) (lf 9150449850652492824628) (lf 6509830169) (lf 6509830169)) (node (lf 12322920488879339945998) (lf 909808493555646484) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 66528306077753) (lf 9150359758868735950864))) (node (node (node (lf 2617319431) (lf 1008923970718318616) (lf 2617319431) (lf 2617319431)) (node (lf 12953428113) (lf 1004400583371014164) (lf 12953428113) (lf 12953428113)) (node (lf 53332555702301) (lf 1062940778773151782) (lf 53332555702301) (lf 53332555702301)) (lf 17249050817)) (node (node (lf 10805715085) (lf 117659287601196) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 1004423677276291154) (lf 101717107957911) (lf 101717107957911)) (lf 13282196226605860044900) (lf 3359031)) (node (node (lf 8043618171440365453450) (lf 131956428636256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 666609715362562060) (lf 68723570810909) (lf 68723570810909)) (lf 7852679219) (lf 3219847)) (node (node (lf 10773132750418740527108) (lf 9150449853951027707962) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 102158438020456222074355730) (lf 8117396136133673811988) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 8255135803) (lf 927827290380009496))) (node (node (node (lf 5033517067) (lf 113260167282716) (lf 5033517067) (lf 5033517067)) (node (lf 102816485367955) (lf 101161445556260) (lf 102816485367955) (lf 102816485367955)) (node (lf 794719) (lf 1098976173398392882) (lf 794719) (lf 794719)) (lf 3178761)) (node (node (lf 14161240211) (lf 117659824472116) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558553) (lf 765688905285599240) (lf 35737953558553) (lf 35737953558553)) (lf 16846250155) (lf 3162439)) (node (node (lf 121506840682645) (lf 7084369473998944649260) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 7748380185467472363532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 8121131061) (lf 15033172035)) (node (node (lf 32438747504683) (lf 9150593972437638709312) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761367) (lf 945837292588253204) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700) (lf 15033171992))) (node (node (node (lf 42334217707533) (lf 7600869292068403839004) (lf 42334217707533) (lf 42334217707533)) (node (lf 29140480991253) (lf 1062954526560845862) (lf 29140480991253) (lf 29140480991253)) (node (lf 942183) (lf 129749620408380) (lf 942183) (lf 942183)) (lf 3391773)) (node (node (lf 98966516703364) (lf 117660227125306) (lf 98966516703364) (lf 98966516703364)) (node (lf 136352328261812) (lf 101158828146696) (lf 136352328261812) (lf 136352328261812)) (lf 1135039063399416036) (lf 3227993)) (node (node (lf 1826977) (lf 9150512897748741242926) (lf 1826977) (lf 1826977)) (node (lf 99739700883462732043010058) (lf 1062926485121630220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986896983) (lf 6641530507245635469328)) (node (node (lf 8633913991695749628042) (lf 76972189384712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 991257) (lf 990889780730806308) (lf 991257) (lf 991257)) (lf 1056891) (lf 864790088797028376)))) (node (node (node (node (lf 729663413244969092) (lf 981890277923356696) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11745452175) (lf 76972189859852) (lf 11745452175) (lf 11745452175)) (node (lf 68725987057755) (lf 1098999263142838308) (lf 68725987057755) (lf 68725987057755)) (lf 9445859000902036996286)) (node (node (lf 11745222791) (lf 9150512887853136592924) (lf 11745222791) (lf 11745222791)) (node (lf 134152768102578) (lf 122609640030278) (lf 134152768102578) (lf 134152768102578)) (node (lf 2007269) (lf 990907373722501202) (lf 2007269) (lf 2007269)) (lf 3244331)) (node (node (lf 6107144219) (lf 123159127523406) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 6979813384) (lf 33539064504349) (lf 33539064504349)) (lf 1657386792662171752) (lf 3309933)) (node (node (lf 10805813393) (lf 1008905279020564532) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998050958) (lf 1098959680723779604) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 141303956283577) (lf 8264952072126085890064))) (node (node (node (lf 11208417415) (lf 1080987063388209176) (lf 11208417415) (lf 11208417415)) (node (lf 131953073684624) (lf 1004413777510744084) (lf 131953073684624) (lf 131953073684624)) (node (lf 8389369885) (lf 1062942977796046890) (lf 8389369885) (lf 8389369885)) (lf 17248952545)) (node (node (lf 1204243) (lf 138550008840236) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 1062972121699680338) (lf 135802102669463) (lf 135802102669463)) (lf 1621361844068098150) (lf 3359035)) (node (node (lf 51129237020685) (lf 138554572243056) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 9002677717688710758412) (lf 532543) (lf 532543)) (lf 16846332147) (lf 3506557)) (node (node (lf 88255274414894044026257412) (lf 9150512904345811009594) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 133055269986450) (lf 81368558567444) (lf 133055269986450) (lf 133055269986450)) (lf 16980598971) (lf 1116978477548142616))) (node (node (node (lf 13624254603) (lf 131951865233436) (lf 13624254603) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 115455096930340) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843423) (lf 9003001997752602951730) (lf 1843423) (lf 1843423)) (lf 3326217)) (node (node (lf 1946329107) (lf 136351522422836) (lf 1946329107) (lf 1946329107)) (node (lf 66524816023605) (lf 990868890009567240) (lf 66524816023605) (lf 66524816023605)) (lf 68727060930661) (lf 3342663)) (node (node (lf 8117288054694580748428) (lf 8043645201829859950636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231119008) (lf 765688907164893196) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 136905641320629) (lf 98961147322420)) (node (node (lf 90068884532266470469812234) (lf 981902372551442508) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135254830145746) (lf 1062930883168501780) (lf 135254830145746) (lf 135254830145746)) (lf 139105067245805) (lf 783720896249823256))) (node (node (node (lf 86321394720907) (lf 9297969746852769595420) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538930286613) (lf 1062972119015325738) (lf 33538930286613) (lf 33538930286613)) (node (lf 1990885) (lf 1098993765584617532) (lf 1990885) (lf 1990885)) (lf 3359007)) (node (node (lf 12282159251) (lf 136351925076026) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 828755793682972680) (lf 67624059232299) (lf 67624059232299)) (lf 1135039063399366828) (lf 3318163)) (node (node (lf 1826971) (lf 9297978767246163886132) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 1062926485121712140) (lf 129207314800843) (lf 129207314800843)) (lf 16712130775) (lf 100065222246416)) (node (node (lf 59926403964965) (lf 105014500835336) (lf 59926403964965) (lf 59926403964965)) (node (lf 104576584825608357357961290) (lf 1062950674377408548) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 974959) (lf 981883680853491736)))) (node (node (node (node (lf 1409392645) (lf 1135012667535654936) (lf 1409392645) (lf 1409392645)) (node (lf 96218744414351) (lf 76972793782284) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241869853) (lf 801731997163995174) (lf 6241869853) (lf 6241869853)) (lf 8658067521)) (node (node (lf 1187857) (lf 9298140883638609985564) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 129757338239046) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047274535) (lf 1062970465587101788) (lf 7047274535) (lf 7047274535)) (lf 3359023)) (node (node (lf 10537361547) (lf 123159664394326) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977645) (lf 1062964968028782600) (lf 35738221977645) (lf 35738221977645)) (lf 16175194349) (lf 3457393)) (node (node (lf 15101075617) (lf 8855446060660679245876) (lf 15101075617) (lf 15101075617)) (node (lf 16175079631) (lf 765693307493105684) (lf 16175079631) (lf 16175079631)) (lf 136905708437688) (lf 9150548910053085855760))) (node (node (node (lf 1188959098322862084) (lf 1135039055815114776) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1466419) (lf 1004423673115541524) (lf 1466419) (lf 1466419)) (node (lf 139103053766813) (lf 8707854088174666743850) (lf 139103053766813) (lf 139103053766813)) (lf 3162371)) (node (node (lf 5570453523) (lf 131953073193006) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 129749620686943) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7181262891) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 6715425585324827770924) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 76969840771084) (lf 1581247) (lf 1581247)) (lf 16577880243) (lf 3506559)) (node (node (lf 100617059360903) (lf 9150666026733141884986) (lf 100617059360903) (lf 100617059360903)) (node (lf 958547) (lf 909808493555925012) (lf 958547) (lf 958547)) (lf 16846250171) (lf 12080021528))) (node (node (node (lf 13624369291) (lf 6862963500321660567580) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 129749620613156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843297) (lf 1062950674377441336) (lf 1843297) (lf 1843297)) (lf 3375377)) (node (node (lf 3557007381) (lf 12214435894) (lf 3557007381) (lf 3557007381)) (node (lf 106115288719541) (lf 828743699054886920) (lf 106115288719541) (lf 106115288719541)) (lf 68726792233005) (lf 3293515)) (node (node (lf 990879889489035404) (lf 1008900880974053420) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1867908) (lf 801717706465624076) (lf 1867908) (lf 1867908)) (lf 136905641205941) (lf 774698303697911824)) (node (node (lf 102815948431499) (lf 1135030259721961548) (lf 102815948431499) (lf 102815948431499)) (node (lf 794711) (lf 1062940778772611108) (lf 794711) (lf 794711)) (lf 141304224719069) (lf 94563100622872))) (node (node (node (lf 95118293082253) (lf 7896044218846057807900) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864341) (lf 101161445589048) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990891) (lf 129749620686908) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 14429905047) (lf 119859653066816) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 101159096745992) (lf 138001260109995) (lf 138001260109995)) (lf 7584211023) (lf 3490145)) (node (node (lf 1564815) (lf 8264979113515059462196) (lf 1564815) (lf 1564815)) (node (lf 128657491845258) (lf 8707854071681992327180) (lf 128657491845258) (lf 128657491845258)) (lf 16577781975) (lf 119856431841296)) (node (node (lf 33538124849165) (lf 111057050353672) (lf 33538124849165) (lf 33538124849165)) (node (lf 138003542139091) (lf 115454224334884) (lf 138003542139091) (lf 138003542139091)) (lf 2105583) (lf 1135006070465789976))))))
set_option maxRecDepth 524288 in
private def p19583 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3433b46cb8d9a1b2a356c6cd0d591a9636686a48ccf1b3433341658e020592339c7010ce51b8e38086e28dd31c0437446bf8e021bd2332c7010cc9001e35f80068d171afc34546578d7e195a323c6f70c8d197637b865c8e3f1c8438f46a18e421a82355c72b0d551c6639a87328de71cd437946e18e6a1b82383c73d0e0d192e39e864a8de31cf437846e58e7a1b9235bc73d0d6d1abe39e86ae8e171c6439346bd8e321af236ec7290db9196e394865a8e0b1cb4382463f8e5a18fa376c72d0dd917e63a085f88e131cfc2fc47078e7617e2238c70708e11c1638284708cff1c2c238467d8e1211c20b2c67d02c919ee33d81648cef19fc0b2464b8cee0592003c64b000d191e32380068c87190c003463f8c7e001a337c189089e118437d87350cde045409f87330b5a173c37c873d0d6e09cc17c4ccf834212346674d2b80520d7a17cc33905f10bee19c82fa87f311441fc439188aa0e421b7c35b06dd0dce1ad83729a4306ac6904d1586823452077c45901dd0d5e19f83569a1f06ac687465586821952694c1930d5133863138ce0877715141dd4ccb891e332a66fc33919bd335e1ac8cd69987009c6614cb9868232e2111c34504450e5e22e839683cf06ac0f341eb835607aa0f4c1ab03d1101e22c84068adb06b42b642bf86860afa161c34305850b161a182c4860f0d04183430586820c120e4c1a9039107160d481c4839706a40e541ed835607b2400c1ab1001095e0d6825684b706b412d41c38352070a1eec45b07b90f6e22d83da85830d0c160425f835a097a12cc1ad04b109760d6825c83df06ac0f743d788b60f5a1ecc45b07b111a622b8468881f1164207440b88b2102a204c4590811103622c840c997f116c65f4cdb835a336a662c3431989349e0148caa8cf319e40b246b18e561ac2692c1d90609348e09081549a43085c02c81ea9a3f055409184429a3b06b42db85b104bd024e04b8093002d346e2da843f0bcd34660c383111a2f045409f46758d9a19d268ac5b7060d20be1f783eb07c220ba283c5070a0a120a689cd130f8a0b443e04d1385b60b4c46e4ae580fe057256bcd1315ae04e409d8aca95af2b9409a8ad69a272b845698137162934462a28d1091cb23943e94d1181a20eda687c4d109050c261a083088d3b1afc34e48e5920a0b3c4724d0d818e0ee2685c1290615342622c845b0765341e25584a90c2d09160d38244931f031c1db46558b6e0c221abc62f06ad193624e8031096a010438885318dee1952133c6110c1e099a252c08d04250a9e2528531054e11c40de864d0e150c2e1a0830a92eb0d042db830a92e304840ad47fd8a1e142c24147ed834a01240eb42cd859a1fb43fe897105b625d23fec2cf05a6263a3f6c2cd0ffa1fb416887ee9a0b18142fd85a09a07186c2e7466b8dee19aa680c33f0c76067c1ab4cff8c5e17a267ec501067a0234108434f8c3a0cdc0ca8327069d334630f834c8d53113c31184608bdb01fc03d85ed006a005a121c48d003a33420e9c1a50a5e0bcc12186a903a533ee349868099f3013c0ea46a78e5a1a9a4efccf909b613744ef4cf992be13644b443bb81a20eea154c33b0551338619b8ce099ef015c1bd469f8e7a1a7a67ac44f08c204f437d8cf38e6a19ba045c5b30b62120a043c0870016022a0e3c1a9038d33c602b837c99df0cfc1ab4ced82c60292675c5b5087e17a2674c11707f5339e02b837e99cb10fc2f54ce3889e065467084610d921bfe38086fe99c306541a84cdf8b5e046c17c4cdd88b20d042e0861699b71514068825a82bf14d424185750ad105760ae816702bd336624581b499af129c019836899ab06cc669c03f0e5f1a0c328c72f0ca133460d08ccf850608040db45a382620fd42e2844a8b3f168c2fe859e999b1c5434245c78b8e0e1c2724ccb8342008410181b6999312ec27147158e521c52663c515046d33162c180ff05811b6636c872d0d01330e23b835e9983124414381b6997f160c07f83da8cd31a1c38c8668997b1b64396865881df16d420540e981de00340744cbb89a201841be4cb98b7e0c1a654c0c301820602624c45d0a220e5a5f2c1fb17c917b60a3814d00f606040608c488bd717ac2fd85ec989306a40418017028e05346544691835a0a44624464d8c9a1a4236ac6f70da91b3e39686d88c8319043674cb7818a03aa65ac6cf0e5a1c32349c72d0d2532ce24a835e8c931b5425a86490e211c3e36886da8c8b19143874cb1818e039a657c01501cd1b4632286d08e27139436c872d0e2532b630d851a9957125c1af46df8c921b7a346c72d0d191ad6346872d0d691aa635486978e521a5a4d3c49f096902a605486638dfa13de390866289e703e407e801681f713dc23a84f281ef03ec07b8016900b0cdc1a7480180b2085c0f7456d851a031412d45678ada11dc2b342cd900a269c16c82cd1001269e40289a705962072402c2d705920b54402483387da0fac1ef88329893031429d825a97d705a40b8815a84cf05240a78180836706840d9426384c631241338c0704ca313a131cbeb04f2098c13a8bf284cf099c13e8bec989332ac5f5cc4904da0a0c5f54c4997f209a46244cab97ea311c1388c60995300dc0c04ca7804e0d7a076c02501d92b766528add003200745934add994a2b740108aca994b006c00f80231599) (ReplayFast.packedGroup 6 0x102704c005048d381e23a847f0ac535e60c88d789c0b082c0424e0380220212700c00d002a020a6ffc4d90e7537f600680150166020a6fdc345067e08ea6fcc2030365333625e85c689c7333427144b3893a12ca6fbc70f06e1378634d865d1bc137d629c83b69be7043c6e94df188fe07ba33ec6d50cf90b4e16982db129d37be2988de89bdb11ec27744b18c8a12c26f5c3e906d13776249856308fe13ba678c4c519e123166ee88c49bd300c40204dd1804604246e8456588fe15926f3c009002603aa6f2c34106860d140e1801304be11f40e24de38026072a6edc0b3047529b6268806103dd02f605e8343068a29b423981c49b3b007413886cc9ae3367425a4a85801a0d7a536ca6d01792a062458d6b0d9929ce39781b28c871b443214a6d86860d141af80090385191e323868894d729ac2c98591158129ae540858d1509292e2628ce69453004404149f780961a2432e8074817b27dc53680bd1452349c1df8a7293ef02f451489f71a55285624e836293ef02f45148477131e26960bd861107b902f605e83cb14e509961fe8ce6817b02f4132826113ee292c01189a50d1219ac070870b142927de08589f694cf012c03a49a59496099413089a51ae11c2e24b8ca68aa71a1c3858552934b26945354a15942a04d453540bd817a02ec5368a6706820d0c6aac0d10a8a097a537c4c509dd29966ed8072934b292c0f8820103e629924adc9d305a626924a8c95b059e2542532ca6f14ca0d041a28d5493030c444c04de1809201d26edc65b0d0937664358869062621da6d2c58d11ad29a624e803106d109961a18a6904ca299c6d288c484cb292c1a1833f04ca29a41a188c485d337641744a6986860cfc1738ddb067e37745344ddf8a7234326eec7bf059e23226ecc6030686184419f82e70b3509961328dd89bb736945338a4b04d229aa6ecc2e714d136961a0834304b2369429d8a2914e60a1c5254dd78a021462357c6af0d8133b6312819119d935be2a18d6e9bab16b42e84d71804606ba6acc06d030a0502472c0911ae1105e20b85ab0c3a06246ac832f11c9374e00e849104fa3746020872f0369373e319859c9b9b18cc6e44dcb822a16b417c4dc9833611a26e3c6b10d71371621c8d3b863a34ea125c0f7002e092c1604dc389fe14626e0c71f0ce1033e08e81548197033c06581808fcf1fac26c87e69b7f137441f4dbd831a0c8c30f82d50699354630f85ab084235426ddc341024206026dcc121061515c607a85709b6f09846d282629b6b00a40754db3824219526d8c1731a420c2a6d7c1850c3601b46c4473f830a1994339873e8cc7198c0524dad83b20c2a6c1cd83014936ae24985649b5300bc0de4da78312356266fc24119bd1ab635687389b4b031412b4da381fe0f72472c8e50b9d25be047808d12dd368609081588ae315c41544cc1814e330409f4d9f8cea050269dc1150b5a34ec0a04d1389b6344a337c4310cdd0fe608b83f89b3b19142384d9b83ae00bc323869a9967009c65945bf8b7e07841854d99824610f40ad4d9788ea11fc2b44d958b6607b26c9c0db0279364610d82c29b1f20140a08d8d8ce61b226c5c08f0149362626c8d5e9aaf04546ab4d87823a047c00b4d57863a355a6c2c12302b50ae60c082b90445360e27b867a8dcf1bcc3734d81824225d26bfc5fd0c0a17a26bec5b303de08326bdc62d0b6e17a26bcc61f062633b26bbc0c701d535d62bd86169ae70db46b8c503071d35be29f86169adb140c1084d6b896a35a632286829acf16fc1854d658b6a10ec2f44d638c7e1a040db4d6186622dba6afc08d0a021cea69bc3291a6d357604680a49ab718341114d59886218742304d45865235126abc5ad05f5355626381e89aa7187c6a8c8051a9f17446a6c7190d851a760ca869c9a97058c6764d4999fa1a7c32f45af8b5e0db41fd4d4781ee0b0a6a2c18708621a726a1c5c1081d01f60dc82aa80f301f403c80169a8311342064ce989fe33a269fc025010533b64028ced014934f639285189a77174433ac6750e7134e60a08cc1014934de30f88049a6b048c2064d3389fe0e3a698c5ab07f534be2478203199634b666684e49a27186c6898d289a4b04b42e0840c8be3036c09f451d8c1a0f7228bc51d0be2145a689c6fb0dfa1c6438f8cf499f318944024cf58ba217d428c4ced8cca1b2234ec6270d3933a6047838e99c71c7c28d47258d961c9266cc46119a31bfc3914cc189ee19c2472c7190df51d066948663014d0fde1b683f68d3b201436486ff08c119fe34e867e8e7f33b40a040a9815234a239ec1650e111cee05285190cce1c9239ac08f014d1cce068854504b917b62e7848d0ba10a9e01285ec8347068c153472d831233d20e9c26d03a5171e24685c68e570cdc671472986823492252c33d09491c9e68988e48e430cdc6684701897e33e237bc45119d11bd60118cc08d9b068466c41af834206ba1a8c33706a1084619e821083af06940eb41d5834a07521bac35b06e91186227846086c70d641b1436986b20da2155c33b055506f60d181bc8377068c0dd4213867a084a1b8c35b06e106d60d081b4836306840d841b7834206da123c1a7048d0d3619b834c86970cdc1a54349866e0d221b2c35906c90d9e1ac8366875f0d741d743fb88a20fea1c7c455071d0fde22883f68cef)) (q (ReplayFast.packedGroup 6 0x101c09383b6959312745404abd9952040255cc01d1c992ade0668180927f0b54167893e956704b409283b8955f0074509803119a52ab607f82c2955700740108ada954b129c71e496392c6259236cc18706521c820b0c6d906e5050e0a1816102892a8e01181b293d7181c2ff8e128cdf187433749e993d620f41f389e8953f00dc0e44a978fa2240c16788e2951f1f44541c3ed125d29de53b883d07da27aa4e7c81d07da273a52cc03714b129ee26d84dd122929de1f783eb106d1f863f283e50fc129c616c88a692c70fc41f4896292cb1fa44b383e712c9298634786d519ad296615981c894a30e141c747db85a21f6a524c0c504b5291e45887bb07ce22ba51fc28d02a928ee0908308946f01540424a338192096a517c19702a928b6459891109be24da513c9070662212a50ec8b710860ca44554a1b802207aa153c1a9054d20be13d8dd08cdf0c643374627905e189a299c1930a6528660108df88787008c1e145af812235ca08dc11b0b5d27f60fe89fc942700747194a0d863a372a503c1871a6d280e0cd8d988e03069438046f583421bd24fec049097a07524fac3fd06fd279e2c18da293c714ec147856893b3076472140b1802a003405881510105102e091840a93af0b840e241bb893e06ea44ccd6f04b922460c38191031a1d6a438c0dd0f6d20ce41980df01b61fba419c7ab01ba21aa395c815102e1eac1d6841f17991c5e186831110e5193e186831110e1189e419883910660f8c4f3428984820a22304c509090514ce04686631a511176313872a88b3136c30d8518888f023c27f83908833067c31d8468876b017c201837e870318a42cc416f833233ba0abc3b508ee2a12015ce4b0056055c7248aae82af00ac22e870b088e0f4422d816f02ee3924693838102ae116420c8a0702161ec222cc38108b6281c08588208833287400f806d140e00c40858369077600f2015c45d0e16115c22d816f02ee1164208802b07a2349c0ab85330832276421189e28833116c22c84188a67115c22d84591122226420a889a80571c2c725802b143514b6147825a883310bc20c89d6878709ec0da402b878600aa1e6c1a10dea33ec38043c3879a11dc68484970786125430443cd88ba116c22c8ca7079a2a141da43cd879a0f0450143cd81a62b741e683c114b10f3601884470916042c6f4864d0c9e19041f0836887870f0c55e83c5155d0f0e1e683c31571117629683811c8e2a5c22e83bf154514b64fe810b08ae116c238c7cf07be1f2a223c49d088e11c45514447893a0efc1e58447152d11c624e8e4b152e0f0422ec02b0e162862223ce4707010ef61468cb68777195c36b43818056284c1c08a4708ae117429483bc870300ac5098447144e06841c0852d14920eec5218a3309160d6c23886450056284c0598a43144e122c519845708ba0eac2c68515095d14b624b852c870312ec25e8a37070228b2296c02b194e284a223cab3146d0ef605983aa8777116c22c852d0a5e28ec1dd8a2e8153064c054402b9cae00aa0bec185198100ae1de8459147e115c7318a510056111c1c2817d009612ec52184870a66171427287170cba01d409884448a6739641de44479c922ab472383bf15490a7e0988446848f127c01781ba82fb008400c89f4805700ac0108a6080572834555802b148629842458e3502fa012c1ad81a10c7e02dc6da402b80960d6c7238ab714860984015828d14c229ec0d080211cba02fc340863f141a05f60188a9e805709847238ab7148605f43078a8315920a445478a61058229ec0d0848b0042397405f8533048e1a0431f82f30d4e00ac53b8245053e399c5384ac99c8e2adc1df8ac894a3398c5288a8f03fe2982528c20504062942731ce5b147d398626381ec947f0ef40b7817700c6055422b845908890ef673083bd1cc628fa519c49d1465398e1e38a48877b39847318e47077a0f1c55c4e67842a070a732c0c504b9398e7308e47155e0efc55e4e619a4e392c51f83bd147539762458021036d2b1629d80c505220972559c45908ba33da521cac51a4e2b147258ab30782290a724c70b08ae05bc0bb84591a4e3922562cac51cba0f2c5214e5f8dba387272ecac51c8e0efc55946098c12180422b84590bca110a72dc4951a5533360fe8ccc8703116422e806109a20e02223c5c5088d396622b84590885395e22c845d06f60de40058e5588ea0d7a6b6c0911ad9393e72784608ca7196c3294e538c4a13fc0c88ce399c60d42728c6231a52393e668851a99c7338c3634e4d94e60112723c45b08b2391a725c5391a1139260aa84449c8f031c1da4e45898a0de26c7c62d088237226a5c43900da061430d83291a96363a721c5c1025a0c2a720c329063a201a71fc6310b4138f601981ba9c7707d457d4e3980520f041df8aea9c6f131c2784e358d0206ca719c48b036538c629484f09c5f13141be4e2d89a20dfa715cd6903652dc61008b7080e7012c1c280729c53110c091844c9c4f048c2074e1d809612ec70e4e25893a388e01883668fdb12f40fe87ec9c4316dc2f24da9893e36a270fc49d096938761c283709c370ab412d4e198c0a17f4709c5610bc91c4e02584bb070a1c4c1b84247817e09a41238e13036d385e00a80889c2b00540424e138d4e1a02708c1871b1d383e05980869c1b124c2b54e0b8216) (q (ReplayFast.packedGroup 6 0x10742e5409381c60394049434999e61b0c1a44ec78aea15cc2414ec58bea1732741c4e91d053b0631a82e502dd32f60398cbd1c393af62da85b10c0a3302748c62f05ca3a421d8c555070101162bb83dc80870ec42074001808a0004021454f8a9e235c2a889389ab7356c1624a4383222012472c50311ca290c1094669804606d433480e09d7314e41d94eaf89fe3b0a6b6c4ff06950de626683789a7b35b44728a438dd21a8a015c02b14850d2e3128d3d06953a9632381ae9d47082471b4e6f82c60e3a6e5c313109128be7148a2f0899342e24a84ee937b212c483831d11d120c64de883099b3249c499842510a931062158ec083bf077c6854c378a3e3af250cc1531d5d1b3600e86cc92cb123c50c42518b7609424b1c5b51b950ae61a282b88fc325944b187e096ab2ab461b4b3b909a23ac18888fa955b2cec5564b4b983231045c04b3b840a07ec1008b3a955b2ab459f81f716a92ab61018ec69367017417e80cd025d224e4b089b30636224a1e6c1f50799184e29183a70c2512a625481c4901b0c44406467f897e19fc38049eb8c46336428c4613969602cc309820d0c0e17fc2f284cb13d6089c2ae85e908223ae4117835f001607bc73787271d4a185649883ef0f9d184e5a58eb91d460e74260822f0166185430386130bfe183411385131a0e3b142f18ecb0e4e2ab43134ecb89a613e472d815d138229dc4e787258e4a0d42762ceb91d7f396c14d491f87c6247a75cc60d1d522d2c1178ead85da3a9e4f386269d4b11743e283f112093a8675689029d031f1c47d82cf11bd2d2e7408b4b1d7e3af41d38ea31d42334475284dd1d713a8630385ff1d4210442f44ea591561eec16d88b49d032d2c75f8ea5043208d25a5cea7074e3af474e8411058e2d2c740822b1d433b147654b4b8c1a3aa40598b4b159e259a5a5c0b30c1a3aa4750809f12ce09845a58ec7167e07ec59d4ec59d921374481845d125d2d2e1018b4a9d4f3af475282191d013a960598ebd074e3a84130809f0c1a3aa476289671c763a945a381f917cd3a966698ea71d493a0630385ff1d013b1e0fe820517c13a062658e6b1d0204a2567cec7159d3b2e455845d11613b2647d845d121d3b1e0fe820315d93b1661b8c23180a2c640178e7c9d871c9467c4cd1926a240c16d87d08e4b1c946684c9987820f2464c4bcd87960f1c1df8bcc9d83104c4294ebf833a0d5a75ec4951c953a862548ea1043a067411a472f8e5e06ba75aceb505d93aee1ef890a9d731f1c48982db11f53a5614d8e95052d3ade14d8eb5855a0a62759c01d007a1cbc0db4eb18952071a540c49f1501334e74f8cd29d5f00946584e17801a385a756c8f50622215a755c6070bfe17944f585590a0d393e3118e4e9d5315741c04ea1843a08d40e282df06ad2b3e56781f715992d2e75081f716953a9e2458c4183ea3102752cb4709162e0271dcadb1c762bca750c02f1d413a8e2ff860d1d213a862478cd3803a334c0da4e9f806200bc6134e81851e1792696c2031a59399e2a28e809383270473342d385a61f7274ec6070bfe17a274bc4450bd11f6e16987db0fd139ee0c682db06a1273e4e783ef1d2d399e73d8e669d372db41018c02986f2dbc61b81f518093a660e78d6c86a318941a84e9787d62062668c6250a31145e66885169d2b03140734d938306364a749c10b17553a462ae859c825334540948654938339ec0c681870f6526f64de8313065222024dec9bd0622228233ac1d91b7117462d681150cea1742452c25f0531220e45283130652220a452c8a506222702747c6ab05113a3621684609d1713241c98378837b00cc0de45f1886e17c26eac4d91ba93a262ac82989d0f0c5c18c888e9a6b10f469a414581b20512742c4c109dd311e5d58c4704de2fd2741c4ed0905391e38c85ca8a1314247234e8181a20ee23c9c7931d021e6c16c87629d030b5416b87688f27235c3c982db0ec139be303860d156f0924737830894e729cc0204a29801228a251fc0e302a927a66b481b093cb048451f83089353185430980c9156d20c644589ad063a27421f2c9e910620f9441b483187e20fa44f243e587ca20c2438c53b04b5200e06f887085a3200c168881a92b726a44ad4e7f891e20ba73ec01d19a606ba73dc1950312063c3d54e79899607ba73bc4731ced2216186832106462212733c8190306222a0a2c3211cce36340a24e7788ea144a029c05300a2060273ac00900160272739c4cb03d539c602e81809cdf05c41604e6d804a32bc0444e6b899607a2734c0db108909461288a3a9ccf061c190834c9cc711f423f85129c7b0b5446b485f90be2174188894090bf0c84186885e825304a40f549679c7a1fa41f689669cb309241844e57835206b415f4e4d8c0e17fc2f24e4b898213c2304c50d0c11392619788609c8f391c65f4951804a039a169c2d312a1391e0d685450905342668487d901be1e8a279c4f307b938f61f783eb0fc938d618985ad0a9a173a660c3dd19820f5a709c05903d537e608d86e70b5d19d633a813e90c70ca44314dd181b6050a6e5c43f1a69368e00a8013013936661248cc49ae703fc162487581b6037443a4d378bfe18342cc4d0981b6037442e4cfb831e062c3c04aa5806229a401fc3bb007d29865308aa493530b6c16789a8998303e41dc4cb7881a) (ReplayFast.packedGroup 6 0xe0c63c406180c213440f54a4b94960dfc26685e899bf13fc26e8ec28d731ae466f4273980e09cc5f64ea58132005a3a0c5391566195233ec1930e8115ee1eb89e70af6096a1d1c057004e021424a84c5074613c21b3c67d06cd371e2da85e49a63108427f8d30831306246e34bf383423a92329c459014e02940188019009601043298074897310b45f944b7805235da235c4b908d612da705c01b1c151b6619486d91e0f35342e945cb884213fc26c861b0b5634c439b85ca9d0f10f420c4e518862394271ac5771c7d05de0ba81769b13186c6c44885868e221229ac45b0a6933661708cd88787122c1e14767832a1d9a2f8c0571df9010e0938042876315cc1d845d1818a3c1a286c31d0ba1060e0c185f0828b06340a245098a1a14226c2c61f1c6932661e58c989acb0c347434a3f823a28fa17dc62d1ac90be60b482c483470be40d182fa83a306646c241a383a2068a7b7c19106a13abe0bc822298fb0644757447988f2003c1af4339830a0ce233fc36d0cfd312e63e8c0104e2312a7b6c5b50bcd3dae217869c8bab186c26d85cc8a17142c11145d38baa17bc2e94c7b8c0a17f463d83088ea7085411a4751893e122c25a47498e921d4426c87529ed30c8c44a4f67863a2642204c40f081216d42264ce38c4a338a71dc42708b933be0b48cee959f2b3c71d4f658c0e179a7b1c579058539be30285e69abf18846af46398c7205ba698c6e90d7e0db47378d309a2f0c7468b4e479c8e1bea7b0c63308d13d7e2db85e68d5f33f40e6820c85531abc1544f5d80da14ca7adc187022e04fa7acc5ab0c3e173a7abc5791b9d05de0bb86169e1b14a411e498182420c12442c9811109367e30285fb0b3906f625381bc9b3318142f24d57882a37e25d4c08d03260292331c1930cc611825d2cba5175130ce61981549a770ad40e44c7b82ce33ba619c12104bd30560cc83568dcf0b94680467f9a661b9c37b414180da050220ec54d08390ce618e81150b5a0ce430d84ff011e115421b81411a76367c33684d70d6e1b9438385491aae34cc22384a30cfd02a603680a897cb2f9463d8c3303ee30025f2cd9917ca30526ccc1f3040230fa31bc6371b91312604d8c4899b309247864bf389b227aa4c0c3291bb122166ec888513012e1e1708d9884d709ac1418ba884d709ac5cb826d170d09ae135828517e531066208cd89eab17842ed86169ea7157c2cf48dd85aa0b2c46e4f518982130c30b4f4f885224527a6c2d911913d2e29c856a9e93241447b831312713d1e1f588d29e8b18a42d04f4387020bba2b2c4750ac93d0629c83b89e7f18342ff85a09e7b15542ad84829e2318d478849b1865e26c279dc90f0f8e0fc44894f3981f20f6a710c62f1c4138262bb83da97e32e4c1358bf085e70bcc70481d69e6f178c7784de18c52179430283809b8f137421789ea9ae7160c6b945719bc21fb2120c3190482337c6e385709e6b043c6f44f33841a08da798c30914d93cbe02d839506f53cb60b7823a880310041bc4f2b892e15aa6f7cdef0d113ca629c8c4f87fa0ee25d2c27105060a1c5d24ba9975209bc1408c4e97532ef41348ba88a9f09842a743ad875a17d41fc4d5f830a01b46af4141822a0c740a04f2788ea11fc2b54dd99bb22214743887a9e4b11dc6954d7588b635d2791cd6f04bd37fe30d8dfe9e4311dc2774f1f8436071a78ecdb3061216ec2b5483d92b620f2676c08f19d933fe2db8cfe9bab186c6ea4f1b8c6a06746774d4f8c6a353a78cc47308fa15aa50dc1c5038611ec50d4f178c6a05ba28bc5171a513bbe31a8eee9e2b14a407d4e058246258c21f8ceb02b238140ad4e7183ce01647384f1385ca15742cf4f1185c63c3e2bc85a09cef153446c48259cee38f44124e7785ae0b6c3f84b5b9cee3a1259ec4c506fd2af655e818093b72d1c0f98b5a8fb7081459e42d38fb60b4a410c82113b60f8c412482187c20fbc4104481890211e42774f0d8af20b02785cd8702a93c2624784e312c93c1e1a08343051a095a3edc3470fb51d9e0c681910ecd3c1625e84e49e070694024863e9e030f445344ec58c3e136c762834a9dff12545374efd804e020a6b4c48b142635a470f4e8f90ea1f4235cce8f0d713bee091819b087a05621fcc41f07f13be60468d829def15dc1eb4d4f85ca33ba287c3450a1e185a077c43b01dd04ae0958d4e9deb016c1be4d9f9b3e173a779c6310c56158a778c49309dd3bbe171816e9ddb0b7c6804ee9825a350c6888ee89dd704b4774c5c106113b9e39c86cb1009051616a814488a3124c22845358a6e14e429a817b07b53b961e58a409a9f049c00b4a3d878e28f21a6cd4f06993b8e6c6834c9a8704b46a145bd8b7216f42414caf801632ba770ca1513f53b7e1e589f0947b0f2c51e4451898a120a1bac45508a2013c25f83749dbb11ec2784edb8c623b662bb85989daf004c07347018e02083c11b4e0580ae0094702436f88aa11441b74a1588aa114c50a436f80960dba66ac64114d104660188364809b1a4c02681d7023218fa472c4bb06e5022600e8089010607c404f8cd489c3172424684e081230244472467f834a19fa76ac5550ab61822769c3430af2185a716c0611c5938560068e149da315fc1ee4ecf9ade0962766c5410a7a185a765c57b0c2e15041ed45378a6e14d430b441d8b56)))) (q (q (ReplayFast.packedGroup 6 0x38b47758a6c9fc30c4c4794fb58f860c4c3ea4fab9a220a52228c47908a23d9e62483aa9ebf18a47f0416d82da0552768c5971da13c8624985dd1ea213c276ec4731db93c2e23f8f20974f3c2c1408269174d3c2e626826f177125366068c5104de2f2242ec85d129a0c744a04c7b82d20552447c32f18f5217e23c8f0a861f0c3c42f4865911e2192187c31f061d3c760bd8fb49e1314ec7be452d8a7614b2434c62f1ebd16e62a18868808716e40214ec587fa11d41bf801508ee0ee2755c4790905341e0dc8d069caf048478e41a5864e3b12026c1a5009915c60fe85709b97080c784424b9cae092a5f7c4791d552ed6140828317690956092825484db0a0c1368bee838f11ec00881c69aaf151455987329a8f263c20749899cae351a4b5c96b12f226244c58d571309095623c8255061526f60668180935b26f46e548819f561f5238bc8810e2e262c18b89ac8e2f1c5c190897e9103222c38b8880937b26f4194831111f1372e42d8dcb109539261278304869b061c30f834c9c8f234c499832f10a909560f08255061135967b38978936335944d84c6b98d62c52532c38514c935d62138d7498d731e46008d6918d535d6214842b1129118630e8e4708c125a66ba861692bb25344b48942825b18ac2db8fc30bd20a3c096865490cb2194724895c935326a412b49598c5617a2431c86312b13f867638fb90bae185a7efc05f06f53f7629c82988f471e8c3ee4969865221723efc5b71f8510b63f5842d0fbd218e431896881cb038c07280168f471fac19487a290cb0c8c19088649fb722c41f687ba9a0f02f46834fd98c3e17346a68dbc9faf223c435832710ed3f5618d886a9da3165476848698602033412f430f861e0c944344fd3861604945ab83069fa3124c2b14b5589262d52717c0151c5d30ce61982989da33d447c049258f9e240416788e087cf24943ea83e712653b2e65480e697cf10ac213884c96ab14dc2b14afb9d963b44241457f8afe12b257cc341030107ce57981f315f52bb657c8aed03f62bc257cc1f704022be24edcb5513b607e40ff8be683e707cc58c412d825a11127e7c4cf03d13f360ff8b689f9708041018b609f6f0d0417e8fb696972ab45a54fc9888a371c2264fc78f7e1f1416b87d29f8b2adc3dc4fc38c5617927e0c5371ade0a62447c31f06560cb44474fbf8aee04027dec8f30b5a24ca7ddc3d90b093ee676385989f6f06047dac0c916ad3e860088fa09f673b341db4fb18786070a6f1cde304b53ebe2be86169f5b18a476940ed9c2e03b23bbc75d059e1dda7d5c2cf11cd3ea668381c89f170ad430b457b99b615ea2ddc4c30b76120a6bacd750afe120a0f6c47f03d927267c583ed07c627226dfcecd18d3032c1db44df89be36fa632cbaf18d20f14632457d8b0215f4241440d825610327d3c50f1e79133626686169f4b11fc2c24fa38b2a165c30b4fa1802a04027cfcd6f0ad93e76198881e9f37043c7cd45919f3a164c2c88c808037006c62f4f9d98c2163462e44f59ea23d5427a4d3b895634ea7cdc10d15c13a4e7498afe99e306e405e8d6f05763d44241401b803631fa204c40908890e8e1d18cf082a3157431485e4829705440a581809f33195c7054f978a72343a7caceb505dd289e5138325064e216a51bc027146d3e4e63082871755095612a84829f230e5c1d5427f84fe301a7a5c053010938fe02b8084815f38fc2cf84931d8d02ae05780ab030130e624b8f4a8edf1dbc3b080df0eb51dbe06d80dd0edd256e4ad8b47090e2d124adc48b091e2e0241ec0c902010b464ad82d1107925ce4c387f5059e25ca0b0c4bb02c12d5e6b7825a906b2adc41a4b4196822d5c5bb81f518712d5e0fb820316ad2f8e2de840c86070c0c0f74a65809629925a0cb41181207f45f14c6f824a005a5d2ce431ccd09ce5d2827317150b0612482c08ca318b421d84688ba7153421b85d280c3085403043c3806e00d40c0401b97762c64637801b0ca21a0c1e18c04803700c400d49a78912269a00dc109003601027c7c01501d53e360cc8d229d9f15dc2d0402b80563b3a7a8c02b1ea13d560158f54957b00ac55e4e71805639c2791c02b1e45143e015850e9d9700ac765489980562262029c02b00a53b360158ecc8a6f00ac29b4ed380563b4a6b7c02b1add36ee0158dba819700ac06542b980560ae2683c02b1a0d0a9e01582a6995300ac65446178056185a0c0c02b03013b8e0c383111dc634627c5c81907be2052238c471123f0fb448f4ed98c663b62532cccb004229927c4c6830c8a12ca7c3c215041920961dd88249daf0074017804093bb00540f6482587a2335a307c0091dad180604784ff09b61cea22dc8251386204416c8982882710a420989dc88af11fc23b84f0805700ac300845708b6183c2cc86269f0b12542784e038012380a7c1c207146d39061dc85390b62179a677c42d08b931ee2a884370b9d2ade72087a906261eaa160c2df18f62adc16085fb19dd31165c281f51889051630f843900da05127c0c55f0aae120a30ac6151eff0fac1f687d28523031414880ea9efb390c12f457b8af603e41ec4f7b99b6350a7bcc42d0d393dde30d84d91bad16762bb859c9eeb07f460e467d811a19f27b9c4d90e4905060c2843902813d762178f5c8e7f01b439f4e59825a170472c4f7198e2) (ReplayFast.packedGroup 6 0xcfc11284cc912322443924e2f8bc6377265bc3b3076e38bc65b48bb8a0213fc45d502b9a0e3a0a80ac3b5202940a6280834aa04f3e741ed40438086095a80cc34304360acc7c7c14f02920602399c733197d315e0058f8e80270b7c14690190026315a80cc2df067e0a3462b801520313f9e1a184ed1fcd40962488553036d408e625823a8feb0f841f787f4a04311e4276808b0bcd407e2a18db8860306041808d1ea03b03dc162501b91ae236446a88cd119623442a685ca87430e84670823a9fc33f8421b843512293f8642d84331099227e21984350836227a6f2c223047525a62fe8968956732fc313454192663f8448043079c86399c18383050a822aca2dccde50b713d9e7b3823a989733841d549698c0a18344b447338e66399a48fc91f0f7d1cce721873284d309a462545b9838a3ec42dc8d069df30cf477c4dff867e165420c8f511e6d25ee27f8dfe90db2664436831d12f53f7673389d90e650ce603683389e9f3c2c7a7844a98af0cfc6378f8d1c86112a60bce631f8109b646a88d30eea22e47ae884484d309b460b826918ad3e76302860d0c2225a257ccaf904b53d3e721825c9e970f643134ba5974a355273bce671fba0ee24eecd3716ae09aa4c2c8d70fe60b6c4c249d1829a3d2a17fc4cf05fe2774791454f8a9e39dc46b48a19e9e243a431c43710a90c9e19388629117245421b884c864f0c9c4e8833111150c9e193832511410dde1bb84449133031444c47b99f3a1ee43d54f9d864a3e7280cc09d0191405e47088d305961f3a80ac3950301404e480832312651ee619387b8a0231e1c3bd83130ef1170e17f85c295db3bac22141f395da07ca3bbc7770ef5403e2648ce6807303f401c4d3f82a634fa01cc0990071402e3bd876d06521e1a02dc05b06fd3f364538fcd11b10de66dc8e4306f13fe64ba8e431fbd3f36198884483bf077c183824f0616005c0b88fcb82e600e279cc25f1aaa3ce27e2c0830c6216841d28f9281070e9430a405380a6020a55bcfb50f89138e24784e3036d231607182a68f831f04462480f956e3f1440f8311101d3c1e4598f07116d3dd62f180fa821b0434680897e8b87133c2e14c698f8e0fbc48943d587aa31a20fecb9d165a07f45dd4e3b916238ec4554f0789b222b2086c10d1fb5353671b8e4b044533862888bf78136088a0e3c215143608cc16081e9038e079a086c6151a9a043250dc21514350afe2be82be97d32d247ba8be894f702cc51b482782d6142a411c82309b6209a22cc45914f63f345fb4ac58192097a3edc23d046602b4111445994f63f2c3ed434f8bae17744b48626834b02cc4e2410d8c2a11640868a8f0b3e151c2ae84711ff215dc26d85a10c6a0fb43e28429069e0c9c783410d834a11643e7810f021a167c2ae8471126615dc2d08635124a24045c38cc5064e2b1457041a588b2167c2a3855d08e22a3c2bb85a10c6a06947fc8ce107da1f120d2ca8f0f9e24cc480818d034a0d427eccc1504793d1e732826288b3116430a4e359e8e235a22ccd6b1fb611646a6ce3508e111662cf900b0a8e353446e8fd90f9e1f443e287d5069e1b0c36387190e3e11627ecc2d51d9f0fb44804d4d8b3e151c46e8ecf1a9a1f3a767c8dd0b3e0fb42a3892f120224cc26d831f031a3f642fa872491bb18d476747c191ba1f02806c055043239ca6a6c7d10f8a33843ea44ab997e0f5c1ec84ab153d338667081a59a9a0692805cf931e89175619f83450465116619684590bea1752804caef15fe08045854f938aee11c278bcf9317e9347e064825c98bf3c6c78b808694f72d845fa820318bd28b653d8a2c98df3c8c12f84771d09268668f815c83c7078c183497f874e0e9411e41e38612078c637423592fe0c4c4d0423384660ea411a5007874a189a228c52915f6114411d4aad955a15646ee41518aba3f8c0a842738b2e14dc1394f69874a11c264ece9b18fd220e7be8e66906b205444183e107de20d2556c4930ffa158c274900293b70efc1e58b909397272c64e83c117b1272e1df83cb179d207674187fd0959205640a83e107c6207240ac9cb07de20523e5c3ef0f95226e44d83e30f65271655689da8f5b037c06e87ac910f221c4c1886d06522662139c5c31f4509ae1358272910f3da44e2832f110d3da61908f68a00b2e9c6014e89849a3a22801c5dd0bae3eba63dc17118f504ae095840ea003167c2bb8ef71e8a30e27ffcdb904bd26f612e8e631131032606489bc9e433c8407d4ffd995203aa787c6331e1d3fee2bc85988f831f0416487c49ff30fb43ea4d6b91a60fb43df4c4f891635ac0d949f593ea11fc627487190e214ec57cc0cd01922be412c494992920f8c3ec4ecf9d9e11c27fbc4c906fd159679b85e30ac929c645a8a710f753fd6249855508f218247af44cd9cc614da264c4c909993fce2b28ef09c57065c69147518ea2122c7154fc79e4e3bc27a6cfc71e9a38f616d8e3c9e9b3d344824fad9f5a0b9a7f8c3b10ffa3d7a4c8c331064a264275dcebb121d3fbe26784cb1f4537b61a185791ea12bee2398dec8a3b147457d4d538bea354a7f6c6330b313fae31485e6934b26944b44faf86863eba7f4ccc10c4d3f9e274857d0c263d5221fc43f02b9220644089069be30bf46f8825e849715e41254fe591d623ec18989149fc718142fd859894db)) (q (ReplayFast.packedGroup 6 0xabc6d88f8e823f047c175817e823f31ec416815d0026115c07d834302fe0bbc0cc8f8d02aa347c11b811f1cc2356c15a821d1ea905fe0098fd901f5004e105817f1cb6004c63d80cf02ba05047c6819905be0a6451f8d551e1614fc220826387b6189a0dcce45167a14440dc417f9cb605fa0dcc26317ed05fe14d80cf802605fc067849509de131c2618db902823bfc72d8f0b037218ec69a87b504d609da0dcc01302fe033c0a081991cb6082c4d040bd837202f415340cf8416033c0bf801304ea280c13bc399203509d60678e3484db0f0c0e4426380220722067c01302fe3c2c06782631cca048452482091b721814303826d1d4e066c15c81791b2109b60bf8f0b019e098c7328013041236e42fd8f2c819f094c0bf8f0b0026082c63d826d03363bec06783b907b21fd2136ce3504a709b4129827504fe2e2a13ac27904ee2e5a136cf17176a2fe41428b8882ff004c276817f1cb60d7c00481410c5e0cfc105815d0bb611040cc80cf18f608246c0822509da13a423c82eb0afa3ebc75882c5137a1424313417f8026363c71a817f0756026c288826304120f34111417f8026305411d401382fe082413a8013092a119c78584ef1d0a09b472d83550f321ed4135822511ae134c1f5879684db125423384ef09863c2c57d817f04ea0894009826d04c63a9c3994467892a09d419f80130c5e13a42f3835702d211e4217c51d0c4d05fe0098ebf0bce3c2c13a82df15f60d5424a84ef1d0a396c0bf829884db09b4465427584760824009875b1cb60a6c13a8263075633841e6c62713ce336c2554275853638d2054c42f0151094e13d827504fa2ef2009c4d308fa094c31d8d011cb6082424a84ef1d0a004c17587990ed609ac28640138c7634040cf820b0412089472d829908320e6400942539022205472d814104a609ac66287f484a711f472d88150476083c105820910223d340a08479092a3bfc2778e85079a221c44289d91ace05cc111825313ce344444f8c64879b2fd45b08bab186231841e68c5884a71254742820906863c2c57d8cf10436119c1298d1e902320547a6847d1cb60504105886904d62042434c2091e16096c12c80cd1ace342a129c2531e9d1cce12d825504b111f6399847d106b279c3cd47338e6620560a08ebe8e670504316847904163d3411d881104c6082427684e91fba20547ce873307b605c40b481791e3a25d44d4481581d23c5c40a83210c31204646b80e9102220d4422806d119520d61f7876090232dac1e58b2a8e671ccc66247cb90d60b6c3d2447d88fa34022f3cea708fb0bac0a08e5b05be11f43178299092a0d7c0068d1d0bce10ec19f8209044a13a423c8399182e0c1c4ba81711abe1e6e3cd892307c61f4a3cdc3e10f9511f672d8811028218bc810847d10d20b7c24a879b053120460a082df1cb6204414c82091749204624a835f1cb60a640a082df001a11141048f7d0a7e142e1eb862682831d6c0a0819b0416125428586331b1e34ac6858f0b1bda1cee51f82e68a171d6c0a0820b0412125472d815d088213bc177882d1d6a142c11d45d3830a01b439d41419022125427781410eb6174c3198ded05cd204624a875b09d211e461985d382820bba183c00d005222920a0c4950ba613bc1048d2b06be00340a08811060e359c40ec17107b1204614c8f0b0743279c12f4141892a34ac14c85d309de1d6c1048d110282390c6b3844b02ce11a431988df1041050624a835f001a34ac14c85d31e161d6c10481f109a60b1c12f82e11d6e08ec1d0820f106a3f840a0480d912220341f1889d062226ea3acc9db18220f045cb45d38eb212546958479092a08ec2e982ec8eb71d6c77f8f668f6b1dac12c417f9dfe08240bf479b950a097a0bfc4c31f2205cc0bc817f06163d446aa8fba8f33130c1a08cb91fa61dae1a182b11ea11d8e2268443174a389a3adc23b068a13a41048479092a3fc472d8ea48eb3125423c84e90c523ee2327c3c1079631da2e9c4e90afa3adc744881c869b16342448e1e867325f4327898682831d6c3b181410ba616b41a689c313a61e6c4e3875906711d8e3b583ef13c227546b689ec8ba726dc4d789bf18fa1e620a0c3ef0a9a174c36c873710221d8c403867302811d6e44b83ef0f561d6c3d78c7d0f69225e3b8888d114631f444b48df913e32645e68bd4872f11e41cb83aa843f087c0e142e986860ba2120c915121a242c46f88eb0482232a3fac7f511ad273e1a082568aa7066c0aa41b18aa606c23b3ca770ece273a6afc62d0772409a406c80d0f691d961f08764936b3dec12c47678ece1c92049c09310592036406881a8c3321641f787a08a1b236442284370f7e036c46b8775108a23644638619030a14324cbc5f513d521f64da887c90e7188428c479791ae25b4439899f132e357c3cb4d6590b201b43c24c338c663ee24d8c4631ea213ba4c1cafb1da2377200bc07b0102005a4b5c5d70bba156481548c5837202f4462483f92d6260a416c17302d605523b5c82d0ed6207c63e883e912b0abc1588301860205dc0c04885912a376444289b0912b22146b28dd890fb225418c887c872f02541cb47098a021c224dac32f062e26d251fca3f18653a9617782ed1d6e408a04ac0951d493d96304857e8bff17fc7b25031845e0bba817c0c91e4539be2fe8e6ea05b) (q (ReplayFast.packedGroup 6 0x13cc44ac3810c4d22461038de482eb17f46cc416d82ea05b2444c08106bd221e017842e910b0e9c05740c1818202aa43ec02113ee1772411c4ff104521ee6128bdd04e2307a1eac3d5030121b617788699ff60b9a432c89515f1218e7698fbe90c30db432f86e519d121261b68ce89063186c26c8dc2904f13fc7b94823811e062c16d8e7b103b1c9436486650dd2294405240eb81d60b9440ac3a70c290c6e3d087c306361eea075c33f0052067407580ad19512046014819d067e3ff2407cd8f01d120364e28966901723ec3e382d51195075e25e81d68ff32ca459a81f7164d06c624881b08feb10f46e447b58c2e0ac401545dd804206ca217c01d14e508e621780af0a5208e2217c7f5015e1ed4249842f0bba175c61b835f0c2e002469d8529046e0eac04d8d4c8feb02bc3da8529047a0b9471784188f97363c22847b5815e14a478682e500251e5e15a81c4827b0614036813c8ecf0f0c69d4763945a3c1a3adc6f30e391cce27f81888e5723cc48b88bd1bf2249a0cac1950ff206344c541eb83d6079c2678a3a8c0301c406c8b2c8be72ccc1e58b828bcf179c64f4195831e06543f7458398f639c463d8dba83db0abc0f6818089bf2d045a58aa5159d0c3e1d484df0752208a13ac5770701098e18782750b06098a2e1cd6f0b86185a2b5c87d10d90dfe6d98aec8607123c696896484f316dc31685e482ef167c7a2856a80bf017c1bf817680bb01740bb84cf060509de02588e4849b09dc12682791085179e60981f7187910161028af086ff10141bf42fd843a3e2a0f6c05d05fa07b468f45bd892e278a286c8650a1a25722ddcba717e240121a7c34f1f99100e2018fde8b07254c18b886084eb09d4131457d931a11744cf457b840a2d122b2c4951d4514fe65181f718850d9e0c080c906cd14d6497890f09b224ca207c77d0f0613643c3412b881e3f2c0954315862a0cb447c427f84fe210a293c1f716b914860c58ef88a1f279c2bd4239867e08e2286c9911fad13e64e78b5689df251c4a2893b129637e44a044e7810e00944e84451874a03ea217c529015e03ea1abc2e504790d3e13f832d10b50ae62c0850e849b0cac18a8848835335d4431893282d7404c469415f93720f8c40540ef8c2e12b42de40cf8f96235a057c0af019e08c41aa80ef02d6125419f84791bba178c274841902be15641d58609069d057e23c856902be14e4285416b867e0b942ca8dff1f8e3d447fa83aa81df02bc0678231092a0d5423c801301de13a47dc40ef819e08c400980af06aa16642bb8f0b04120b9424a8e8509de1e643da8e5b04d61efc1f188ce819f02bc06780ef0a5211e411d82ef155a0bb2077c0cf015e14a42ca859708f208ec29f83451d52260a067c0af0a520502057c52901de033c24980af041211e46ee85e309d217740d48559049a340411d87fd044605ac234424d892637742ac862708f2120c7b283aa81df14a405780cf0aba124c1048ef1098603bc1ab8345049a0d7c00482b90c6611a47878fa9104d0ae606780af06ae08942ae855708a109362ae8345052a3bc42618afb0aae124c23c835f001a0ae43198f0f18de3c24126844a85730a545378afb08f20ae44f3876286af08ec68088dc81df349c067c59f0a52004a057c0cf092611e405784e71fe603bc27485dd06ae0cfc6808169085d139e29384eb0a4236ac29a900681df02bc06784930412134c2b28ff3047613a42ee834509ce3724234816712ea03a4234816902ce37247a684790ad2057c29c853b0a6e03bc1ed84f90fea143462344e784760d1405780cf1fe617747a6849309a615a429b84f90ecd02be067849308f202bc7e384e91d8e3d12057c4e7015d14fe23c8fc7047613a42eb8fa6819f14a42cf80ce8a23231c46c83131191143640688330e560f8c284c889062e26aa265c80f07da20c2263c48b13d212d215cc443089a38a471382b91f5511f60148e9488cf3d1c129406780ce00ec5f944418c3618021f5cdb704a5024e23c8092835306a44b5437999760de21e6ccbb1ff10d9e02e8df084970b8412543018406299210fc035043d0b161058e0e858701fc715417f899605fa0d1c5f303450ae62de8d46854f061469c428586b20d9a02bc057149509362dd8db8827709342be82c30ffa3aba09cc257027604e4595427f865e0cac45b4279862e22a213ac32b061e0c5443d42579756316c09b8b6083730314524901f04ad004e72d8012823f35246ae40138372004c07d8275023e3bb419f82210c5a3b7422b82991cce12547c2835f1c6e3d441838975103a16120dcc0130372125471b42598756312411b41b98756047c14c801304b209d416f833f1dba115c11b83531892026c0648f7d0371096614d811e84730d1411c411f84b2047c0744277908a229c18d88c684eb004c11e4259802603ec12c8275047a0cfc68082eb0c5a12542788f510b061fd213ac01301f60964316826b04a60bac3b58f8484b3004c07d84571c6a09ac12983ab05d60bbc15782b10c5e0cfc11b83530a22026c18040cd84b60964066897484c70c3c4bc8fd512850886316843b1ed905fe1108e12823f32cc00980fb1b1e004c07d823d0c5e0664702811f08ae05fc5f58e6f1a1a098a0bfc0fb047a3054175862f0baa08dc22b85db2032315c0bf8db31cc2312a0bfce650ed6) (ReplayFast.packedGroup 6 0x14ec0068e1a800b32ec5ac8b75094e2d44237849908da1a4c37681d5000a011c1be837b08ea11fc1fa835f075e00240068b7b0392279c1db404d821600c40118359091e287c51084d31c460da41c683cf07a20f4c65d8b7b16962d6468884bd16be09bc05d81b71d661a04344808f009a19ac6c1818501c1007e00f8385029e013c04480e784022db2044c01f070a013c0a7848f034212ec1ad80891666349c6958b8308e611dc56c8b75003a00c42888b6701ce1a04349868d0d4e043c0ca8b5f0a5e1c142538b5116da0bcc1df8b5916f6263c4f3821503890656062828d0ada386c14e81bd16a1043e1418b6c81cf333c5b6408995b202245ba40b7892e14e46fa8f4113ce0ffc7d4835508c6177c77985970c79013e087870b029e123c269804f15822c9405b80e70a3a323a073c70b0216039c16240c18182254205bc1f114f614fa027c3cb009d0226085851c809f043c0618ae7029e043c0618bc3004e007c0188089016e00740d0835b01663e0c5cf8bb9009e191c1214089821e330c0a780c3178600c46f9870b003e12ec04481311772080412182830b921a0434386850c821af438a83bf066a0ccc2708bcf068e0bc41db83b9079e279c21e83691aaa128414c819519c502260878ca708e6330c0a7848f01862f0c013870b003e12ec13683cf13ce383c0f88031003a06cc0448681008e004402a86930c822e7c0ea8cd7041e072c5cc426d876e272a061c0270185043e269801f0706053c1c28b7d052e009c1368d2719422c8400e84c1021e319c7b882830b920efc64b8d77051a314c29783ef2049130600f838304da349c65084d3029e0e145be8297091e02cc4438c2d191a00c46e98c67017a0efc64b40bd804e031c1af847308ee29644c784c113ce02f451481c8852f02cc0f88a370bcd09b600f8383070a2df40138bd306be125c1e58ca0829f007c1c18c13003e0e145a28027029e030e14b80c2829f007c5c98385168a1c2c1e58c1a803f303400f85f516f2123c1018c63163a14440188c86803f17d45bc838719262a9c00f80291a4e34ac64a847308ee303458e8c71190e090c3408641077e3244658898f0292053c1e789e719ae09b4615401f8bea2de4606848f04062f2460683c119222c74085801f110e321c61583590062190c61d8215079632546558539001200341db89e70385190e0e680490c86034415685451105190e60681a1179231444a680bb1ac5039e01280c382a6039c060c0c301823802305c0b31f0517d6013835f092e32542fa83c7192517d605983cb1792054c6578d3e861f0c3c1d487e68ba317447cf4161891e0582285c1ab0a15139e308876689830a5c27342ff8bf60bfa01ac0351e3d04960928e4889270ea42b2445184c227720efc47903bd04ee0d6813a887f13043cc434186823f4a212c23120590bfe30382fe83c711e40f143fd8f721e8a1c7c49320050d0e44284508607023c08b836d027a19b437286f1071e17d437b4257887e241c46c832110b504e609c825716ca04d45d742659cd21efa058c26507fa11fc79783b90162032a105c20b15d505861c2804b12ca058425d8385040621f4212830284172f641058b37172e122c5e383430ba90b165ec82c5172d0fae2c9810f0c990b165e3848707d5082e5ec8b9709160b141058bdb07d62f1a162cb97004e182c0598e3f146e0b145e58ba317b607dc50986810d261c02305cbd90a522f6c3218b37172e080c57585150c15190e1d486431746009c7c146438a522f6c575851517b22e5c0fb860b8d2e2f1a301c0af04190fae1f585d58062007421781b31ad21a041f48cd48a23043c21743eb84022ef21a1c1ff1779010e66d89b51a86010a174c0310c8629a2166c1530bd50a5e0598dfb0c06182c2ea820b1a4e179419f8341068618442cc88f9052e0ba416683eb0a2229f214bc6030c2216641a1833f05da0a5a47cc6030c22349c2ea820b0b32182c2f28345067e0ea41a080630ba229ac47b8785120a24e41cd896f1af1143e2878d1091bf026c11d442191be24cc210890e91bf105420948dd88223d6449441b9824206e418248cf9a761f6a452c6131f81228e2bb8cab0b3121966b78864913f227c10182011699227e61181ff16a5227679f8f5e912f13147c2433b86760cdc4a7489584a6235a444c0db01ba21123cbc4331ba91a661d4877500de08c445345818aea160417543738c0a17f46838796853f1dd446988d50a6622e203acccb0d12197434086cf004212ec02583731a5e01d41fa829e8cd325a41eb4003800600ec33443a3826a210a13ec491003a09f40da42c58a52082c16280fb004e0e8c70a8c371b1e0e5a34bc48b1f12284a32dc48b1f122a8a28ec031085d12c64b28dcb0d0611b425844eb80921a5c32d87150fda01d418e8f04887f10fc1978329119110fe422832310950e0634c86bd066505b61c08e5b070202bc03f84e909da13ac23c8d8f15ca31ec0b68f370bc214747dc862687030e0421f84971111142e3fe8e78887f0e04285849706be003463d843f1e820f646c784708a17349c1c0cd8f19ca05d444a8d2b08ee34341c0850a912b225412982611c9a05d444b820d113a3d0a44ac175112e31ec6728d8f112a0e0471a48958532399c0ba83db112922763178199044a01740aa489780f602040ba84791b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f41df8012817b02f432081191dc2282208cc0bd0c8204640098647153628541e38a19153104662298a01156229a454a40bd829e004c34080bd14022ad452b8243151102f63868681004e053c009835f090a11dc4c789e7036602f408c8abf153a06762c68e1e817b009c1af848500262974529858d033a269c52780bd149906ce1e38a191409046613e824314fe2a342b68d9d14f1031e06381f10232053c0098a9d157e282c2c68d6914bd046606381f100260efc08c8a9514022ac42c68d6914ad046622a83c7076e04640d98e1d0dba1bba1dbc45513f628245028a1500461b4c72f89fe83670f1c1e5848d08aa114c2278019023238743898cbd0db6153436883f300760d945188029076d046622a845303661a0432081191526008c54c43b788aa0e1470e86cf0cb232c40988a6683670edc55d81b314b50ede0118aa903662952063c14f0026031c54e8abf142a12242c684ae818f004c22a8453018e2a6c504803106ca1b4c36e8e1d15523b941df83c71a562ac47628aba818f004c2c686490026113c1e583bf078e28c454a8a99018e008c6958a9308ee294c1c283b70406257c76c89608c9316342468a15095f1274324437594aa296c0118a568367080c509414f892a193c00981b3029e19a20d9c1b30796396c51841b388aa114c0d98a1506ca00c450441b38da6190436e870d06ea12bc0d98a74895f127424484950b1a12bc1e585151cb638dc51546698796396c51a45258a4a178407d451f8a3e392a327c64f015d13361d482ef05da0a64158876b099a18f2327c455089e0e9c1ce89168b3b18cc2ce41b38a521592009ca0f15422b0c531801d091606cc5638453142a2a94320809f0e1a387c25985870a2a004a0d9c1b314c5191e22a8453023106ce507801d091e193c34086470365193e56184550c823894550464784022a42321c39d015d185e32781bc82af055c1d944a799ce11ec6738fa5094d07de79381f68c233a7c02046018d96290a07fc0ff1ae632fc1708d57030117d630d8dc48be7136c4f5403f9c4a00c401f45e7913e2ce2023cd7f095a011a09cc4590272210a2eecc99179a082a2e1c843030e06143c6417b8d9a00746f740b782f602da048c17b0121011e0bd8046816305ec058458f82f62b122c1c17b1ff914fe0bd8eca8a6f05ec44e452f82f622921eac17b07a914760bd8668811305ec044451982f61ed20f6c17b03d914460bd886489eb05ec2e142fd82f60bf2270c17b16a90d9e0bd836681df05ec07744cd82f626c2228c17b08a113260bd902e898305ec80a44bd82f62262253c17b201d052e0bd814a85ff05ec17f44a382f63eca250c17b1a3d11fe0bd8ff6819305ec064447582f63fba239c17b099110860bd84cc882705ec790440582f63d7a1ffc17b1f810fa60bd8fa2878705ec1e143dd82f613d2055c17b015500ae0bd802a87a705ec7a843af82f62af21c4c17b1e450e0e0bd853686d705ec6b740cb82f6032a1b0c17b0c2d06060bd8180868b085c73a433f82f636fa19ac23f0a8e034c14c433382f6398c76642f3862e06f2178c0cd1a290b160c884ff011e20747b740e781ce108449342b382f6379c04e8ffc818305ec06042ab8656036606c81bc853b15642b0848284e704c406d87ad0fe107de0bd82730acd06f65dc8b8b15c2007415581bd17760acc59680271f062e740fb829d1c650ace5c581bd1776259414ec6830c8a1a2429886810c822e2c570801d037a2eec247829c8557027c0de8bbb01662b845968bb717722e2c1018aae837b2b840de8cb3165906f65c580191772122c2948565173a06f434086890d0619042988645053b2edc5348de907d2387a14bc233009e08da146c28d052e301c1018c82852f07fc1028c1c851b2d245b88b84850b215c03588b284db108c33f4245867a1c22029c17b004e014a0fecddb041907560cc82e683971e8406f87be838b00743a841bd891607d42ee417b8c2205ec1ee8345067e11c41d383a5047506762c78e1e832b14ec7954107820e040c39e4189870a33220b7c3a512cd053e2628e30821f12ec14240eb83fa07ec1028b2881230acc7d84089905a160a027c3a9033a08bc11580b3073a0224056804f102203ac1f687d10f761ef43e48623117613740c485190f421c6c691869f012103ae04483ed0f8d0226117810d009e0e9c05680b3045e204446987cf1162243c044885506561802044c3a7121e02cc056804f06aa20441ce822b033a02240ae81550822048c395404f809e2052073c42708250386566840515e502ee5c081ff1831024674c87c2811305bc0758f8c809f0b9478d404d8a02084a023c48301163d442f44005800a2d12011cec506be002c00689f4800b007c0028b3301ce008c693810f1705008e5ba848f004600c456c402396ea008c1b58d2b15b211d400e81b70d021a4c320836519ae0da41c6846d19760df45ac804701220752011c3cf07a22dec792898e800b2dd456c8031000a3e6436b4005891e007c5ba8ad9006220bc1b584d3009a126423784a7094600141b283cf07a20f4c5bd8d1116be09bc05d80230d4e091415586b30dc60f241c440238046034c34081b70be62d2c24b8f96800b2dd42538b5115b200c44178b6700460dac1c6836119762d2c04880050d021bd40db8b8304c209bc24b8b5f06be) (ReplayFast.packedGroup 6 0xa6c14c80c9055e097a045c8a100ff109c2198932807b0a04141820a801f003c44b808b04b200f403f800f1f0a130c07d8c37009e031e7d682ee807b01fc11c800f009e159461b8495007a1f6c44b8e5b06be00241d08d3b082501fe086800f807a022c00780c700fe049c0aa84950b3e34146538d2706be05740068471008a3bdc0b88d411e8105567a98a6e824f01fc063800f1e1638342cf40c7815e013c00784951d0a342c785803d0116031c31e84e10986190c0aa82ec818f02bc00784951d0a342c26183e90b0e089c5378afb09023c2c249864303e200f4045819713ae0b8409383bb188231ac4d685bf03be09540b880291cee3824063412797c6049c7be8e5b0531065e00784951d0a342c26183e91e16190c01e82e702ab279c063ce5b196e1772007c0af011613b411784e9018e0d7c0078155080a184c17389e708e1055627680c7015e0d7c0078e5b045e00f40aa82ef05da39bc2ff8f951d1212b4741415589da031c057835f001e13a4117903105da184c1c740c788f213b4274853700ff022c30a403d9cb601fc045803d018e0a6c129808b0b3e38d2063c0c700fe08dc0458e5b092a124c226844506be08bc2f085e31c86003c4368fe70a5e0c1a063c07f046e124c04584951eea149422b84f1088a1314721810d009e21b406382990ed6097c6aa81270811031e0868237009e125428f852507ba01fc249860f119d01fe063810d02aa031c2cf823702da01fc0458d27145d05560b68f0b1fa2022c063823702da013c1ce822700fe065c2088e5b05860554129829b0246235c7a6883f0b22117411a40c7846e0e74063849502da396c685824d1c5e08bc266424d82da342c2618f0b044e2d6c72d819700fe348c16384110116134c1f4822f049a0b8441681550942048c135883f0afa117411a902912d9093603f81970e75031e0cb8493092a3dd429280fb1dba115c278851f009e176c1e980c70fb632cc01a886d0af20c2c1338a3e846f022c05783ab092a13c428f84c51f22026c11b408b874e02bc08683a7015e125423c83430a523b74045862d09e2147c3e58565047210fc28c823d0832396c7ba826b049a09940de4521944e28721d0c2990bba034473385451a2234941d0450f8faa1f4426c87c683bb08f40ee823a8a07123c101887c83f32ec42818bb3196614a42b28adf16562e6c5d581f91712122c287450397121484595870b0a06082a290cbb1090e14822a5cdf71c4914e60cc8da08a07151c129829b0a05148656f82030a1f2eb42ea8bb08a07151c5d8859f1b4912be16c89c6891b1f5416d8906878735fc1e18e6e890b17642ef836088ef346c1e18cea88ab3bac2878d4288a7076411e430b9a0e296212ec7c3059e236a0eacef70a723302028c63104ba01441188fc50e1621a20e5c88903950146318830b075238540438e0304ba11e4086870b004e3fec2cc8fe3010a361c0ea805110c60602185c70b1a6d097612e855f194d097676d8f6884132b6c566820115a507b65938b95070a2e3a0e7ccbf1e7106b6733874082cf013c3ba87bf0316059c46a822d0d3208c445c88a7011a06b446685031aba197c34f86e5042216bc0e681cf11a2390c46341ad82ce0e7c46a41679b1e23640b38f77117208940d688a682cf363c46c804f0eea1efc0c587230dd206b44538225117236240318a0311a216bc0b341ad9b1e236402787750f7e062c037844102cf0e6446640ff851e07b443840ab809e0a3c2de862905ce0ab41d385bd0156059c0b980ff08e102ae2de83a7055a0abc158828f092e14ec0d680ab08a60d843fe823308aa0824185825c88ab06b429d84970c1209141478e9d041a143c65d840888a7125c29d81ad0c0e17642eb804684bb097405a80ad0191113e3db87ab05ae1e92217c21703cd0fce24b83f3048a278c7e243f3848a14ec2b4828f182a05b411e40c78fb6031c1194245848a0f0e2f183bb9966396c0ae43b788f2141a1bac4790ff90dbe10c8e6a848b09140b6810c848b363c23885950c5233ac2aa8cc08007000c12241078006041a17ec0030a4109f6001873c8487000c33c41c9800619ea0b2c00302c906ce001864a829f000c33b4137800617e208cc0030e0d043e76a83e881af0f0c0e440c785fa0bb205ec55b08f215542838fc507d20e9475e847081630b9c4f38f6880830094042403f8b36367c2bc8ffe8027144413540038026125c6538002807b178c226400788f22692001c0c7000e2b7400189f11462290451286470062122c24e86d70c82195c386804107de12d2001c0bd007a00fc0588a9b150e042c24581ff050210bc0018ab88163191c36b86570062382a01fca530162191a01eca0913e627ec50a86d70d1627e40ff82811cb9001e05e810f15ba00fc09a89f9026a1044543810b07820d64323803101ae1b5c36986570dba00f4036806506de001c0d08374821f02f456e803f026e296c5028a991576042c06f817a807f11544f88a3114822894245803f00d61752063cd27002502f600980bd1a4e284205ec9ef194a288450b8a150163042c1dd8de88027031c05889ef018e02c45108013029e288c246858d142e387c65a86468163053c0098455004e02f41af8485147a3b7c77283bf0b1a0f2c5228a39144a28c405881a1003a2b2424e8031146a152c08740bd8166)) (q (ReplayFast.packedGroup 6 0x49c3e881470f06062c39083ed125e1b0c38c8c5b087a24a47ac8547044102060e88a8e80f7020403d824a83a3053409381470f063bb4481861f03a223d42d6815304220b1c66885791b9e151c18f4211824e16b477689030c3e051c3c187d103161c8436187190b9e36142a3813d05c23d5a0e8ceed0282215c0a3838f04750536547814110ae05340ac813d024e240c18988f504a21f4431983e30fea24842bb8cc0829b050442b87d11d8201520a0c2110fa2049c0a38903028223d41dd81171252276411d4141824e1f440a68902824f08ac481893703a2215c3e8814111aa0c840934141951e24dc0df855d0fa20504110c59d07c624820a0c93703a2215c0df855d044224a420f82c70456240c3e8893703a2215c06d81470f06062c0a0827911ea3a841a48d18845724dc0e888570423026454741d19b1e2a3a0a1c5a91b9502663e880550262051c3c18099050a22cc0cf81851a9e2354488832b00ee037c0a1867109ee043e0a387830732362c48c4099826206fc37388d50fa2043c04c8936821f06fc37381311d1e1f4446a8d01028e1e0c23c80af1222049c17d8317125223d413685b704f2043c48c41bf827a05661f787d082a701dc488414d822a0eea0a3c3a7151d03ee08b806d1ab2384433685ef0de20fea07bc009002206fc4c440e797d2080c29340e38b3e04f2065cf9b1d25003e1d4800e800b00145c040c5818a36d204dc4390e7d02661978126810b032c133407f830a01b4185407780ee01fc6c78411084e106c49385b50c2a09147f5407f80ee1044042807f013210cc3c3819b074a24dc7b08907027a123404ac3990129026604d807700fe104404c8d00813710cc20d892c8133066409181d1004a056204ac2c5123902161d3808a80ef3f8421a8be70822215420d88530c321e8403b884507320e9c20c83a5109e1db4425885705aa0b1203bc55d044101561f7813c808312946cd82108073036c3dd40258166054c03b80250c6e00e41188eac80730154020402580ee015423c8153029a00940428039083211a417782ed0bfa0ef4462901c807300e4012805508f213cc03b862680730154012808502da349c1d58077029a051c23c81530bfa181430684e701320bac2e880e301ca02541158397007203ec2534099828e05343028055004a02140b68d27075611e407b82b1012a060203bc055029a051c0a9802500c6373402883ab00ee349c04286050c1a0f0c2b9857909ce15b404a83dd044a3b0425b80fb01cd025623c8153004a018c04a8099072a026c071840d01cf039c134829e80ef054c6e68051075601540128d27010a34dc2cc863511be0ec41ee405580ee0154028807b06ae315a02ac07b00aa054c22b8d2719660b34220896688af01ec0a98451883225fa220c08b17c910fe3178cea874739541be431f8b9e180439c4205840a0e8a13bc3f504ed0b0e190831f108509361268e9a84cb0b0c6cb41ab83560992217c3850a0502460b88090884715d42d0405f88e6017a02cc059085d102e6dc81210a860c12033c06f00cd10267fd845087bb224411e4075870a01d2174c35905d10f56431836083f707ec27543039f6e1322136c423060508ae29e83d4830f163c14c4071846a1e3c0388770827b244c09e88b51efe24c40c383dd118208b449a826d127208ac3c2806f0fa6062c220840a84db3dfc4988187033e19447bf8931030e244c1ee88c1045a24d411587851b1e04f445a84dd10b224ac20584ff011e09b42f785d287bb3dfc49883dd074e1e121eecf7f12620f741d2893487bb027c1078cc7027b061c09e89390fa608c449a822f044a1e14460818b015e244c188cf771b121c6c031869f0d5d04f67bf89311b1e216420481871efe24c46c78859045e1e140c289131aca0894460808d014a198467980af086a0bec09e81171255061e4898311120a0f740c387d3031a24d4203893886230f740c389051efe24c43e9818d126a24e426c86251e920c8c46b83991236209c6e187270e463964698892a830f3dfc49883a71efe24c46c78859120a061c19288b507ba24d43c280af05f624ac188866d0dca2124205c39912350c467bf89311b1e21640c38905064a22d405782fb1256045c18888f71af610446b28d930fa5061e4828f7f1262363c42c818707ba24d431288050d92102c3c28413886a1cfa205cf7f074e24c2204c0db0fa5101e26c840588660fce6a98ec287bb3dfc1d2893087a7187474643bb940e0ca46c6818287630204462814d0b050e863918cac871f0484124872884e709cc426435f8c5e38846ca85e484e703a4139412d875204b43ef83f31b650d0e2bb8edb0c623af41d8855b0a0e0d82199c0290a7d08260458ec881c30824070820303fe2c62185c4d90be90c1e3db82d51119097612e88e8858703a41228f2684e709cc0de42818016004462b885e80b70ed423f805b1f420602133c3330771032e6d180ca84cb11d479e425f8c3e3b9c7ac4259891e12c212ac29b0b22167c44a40bb993a02ec126c2010af507260e486a1042108e60ae8ad7109908de11281ef0c0505060a0823c846b01b4037884283eb03a441981f883bf342407481f8832f14a400741558e1e2392093c87501d206f2075c0eb0ff22e540fa8ba0806700cc4128e0a81f7101c20585f08027098400982528193) (q (ReplayFast.packedGroup 6 0xc406981bd1cfe300a069c2c71a4e1644071407396da034c6018c7f0176259434086850c821c540398145186a32ec58b8c6d071a349c01883651c4632041e8846d0b8e31d40118c78828b259434287150d1214c4340802100522c5c6368d2706b200c479a8c811e0631746668c79004631d41de80bf189901ce4b286850e2a1a2432e86810d9e123c0108c71003e058402584bb00e6299c70e818909ca23940c2811709fe04fc6e08cac826f081c53d412388ea365a07ecf4d0f82341476940b9a02203f2016c02d017218fa08ec3ef0f8d03f63bd869d0f0103e60368d8a80bb024402e818081df0cf40e440cb811a04dc13e86a505421292063cc57056502d60598ed5032902ce2ca8597092e12141c18f271e32120a056c0ad17820f2c64540ad87820efc1054075840601d2055c00f0475027e4cb846080f31f1c06d884c809f2204189825c803713d414c400f902a02ac1ce83a7009e051c007801b044e241c47d87c5120222ec063401b873a0e9c48388fb0f8a240447e88ab00ee063c27f85f2801f003c00d8079016a279c055804f008a05a40a3839d0b3e0b9c1e782c71fc60e9c059809f015a089c45d8725069627040c689e51f6902b61d388ad015a22da04fc0b304c2161c1d4809f03e20a5c10781a51436032c55580ef19462c8c2488cd281df2b245408c26819730245308bde816b006c055859f009e0b1c05a40c7831e12e205ac39d074e0ea402a8ebb13920f9c056c07708ba1f3c16889168157006c0078de1102901e61d3861500360e9c1d4859f1a6e3f8c02a80791d76137426c8a4701560f9a03cc01b0b3e0b1c7f18d37074e0ea4022827502e205a407e80f907aa1d8c3a4863500f20c1c208815b035102ae1178145018d006e40a80b3001e006c1068cab0016032c0b683a7028a02b43148227001e02ac23a81ef0b6e3bac74b40ada00211c200dc01b016a02b40598d27019631ec0c08123023a09141d38f411e95006e065804f073a003c1d3801b102a1574314815304c617a41e684550889006e00d8d2701de210c06d81bc81df006c0598d27001e06f408580e08037013c1d389c1073a0ea43e380ef0036104434e87dd10361eac399881280371f1c06580b3009e349c00783a7075235fc0ae801b02723d1410889e70591057669381bd01960e9c1ce804f13821f1c077815d0aba0754176415d87523424747883319be3dac3d740ef87521f9440c883719be20a2065c3a702ba07f40278d27001e03bc065832707da0ff2065c01b01960a12077c0b31a4e2b7416381fd02ba013c24b800f074e06a422680ef1872159c2868ef705a503be1d380ef03ab279c170862681df013c119847901660e9c1d4809f05da161c2ca85970aae0dd41f48471079e07542e080ef09961d4c26f8c6a83fb089c02783a702ba125c1ce83a90442161c0f8839d001e0e9c1d481a9089a07f46358cbb099611c4692830b8aee0752169c04f074e27041d48ebb00aa0f9c4e482d307e5088631e822082bb02cc69383a7145e02cc693815c860f3b24169c05509b214d422e890680231004201837b1d163cbc0c08011002a0f52168c18d104d0b3626c83f2852300a414842cb890e175207dc36d01f50b261f284dd0fc10ab6156835306aa16e20a3c3a900a9012602481470ae10ac616b882a853f1f5419187be851712bc4c24285861e1f1a0dcc0e903710a06140886b0f4a0b3c433428185021eac16487a685030b541658878819f033c22782d9060d09fe3b28768809b0594351804c8273057409c426987c60fbc3cf42678fea03a2125c01d0e5e3b5a115c1f1010e0382110c4210ac5075e27f81d684230ea416984dd05a1075e310851a83a338e4582418785be061a0dfcd310e46370a076c02501d906e62a781cb04150226172808882b30094074415384c616dc28640d9865e03620a8c0e90ede07e20a6c45319c1051e26c838103ad0516057815082870e7c6d140af801e02ba093c1270112072a093c055011208c40de80999f9a0d3c13f408980aa014402a8231024e3bbc31c81990c6208b414080991fb602240a140998132079c7ed81438a5227120a0c1990a7200944b84127874a0152087c167119502660dc8e730ba207aa040c315116e0c644544055828e1e0c3e8818b024e020446a805507da24bc04c832f06320c8c196885711ea240c459819b044a244445f8419073210f448c892906da16bc69e86eb039a199c0dc810f00c6348a04cc1270fa20154471808111aa0b2c1f6892f01ba15440a089030132215c0a1843d122224a435c88f5073224641bc81bd06da349c63941438282240c3e883ed083224ba0a0c1270fa20154471808111aa0b2c1f6892f028e1e0c1f7813d068e050c17388571b9a10440e840558fa201540a387830fa2049c04088d502820534481814302a6215a0a1c2d50aa203746de86c50d560a2c36187190d9219cc30f84370db2374444781450285054e54786330fa2049c04088d5029a240c6de86c30e3205042a88dcd0fea23720a6ca8f037e0b8c6804141824e020446a87d1065e0c8c42b89031dde0152040c159027a02040a3823d0fa21b9c54140818fa201543e88081029a050442b8127028e1e0c0c58ec112062a5c39086c90d861afc38c83ed125e054c31987f5122224a41cc85ab1eb224641df83f683a3) (ReplayFast.packedGroup 6 0xd842bb83e91da6156c2ae824501ea078428481f505020c5c1f1880681eb156c2ec862906c206dc2bb83e91da615542ae824504c60bc40e684d103ca3ba407a832b050207d207ac843127a0cec0a2820b129e25544ab808d01ea045c12180ef0de60eb212ac86101f107867698361068207840db4169861a0c843d440f9830a03e2048c1690121081e103900c849b14a457d4067832e10fa00ec01d00cd07be2eb8d7c827704ec0f7423d867e087c251404d867a0a8c152804c836b06d40a841278a5202bc069407180e221344b0806b024d058e39681630cc508ee1ba80aa846f18a42f44231839606f2064c0c90301053e19e808d029d01762218ce700ba1112117c44b0aa6110a023ce9d008d01761228d96801f003c02e40b9801e02e2059c4790165031e00780c68457003c115414d801e0532116c00f1e6505460078150810b003c042422788f20a72038c00f00e108860078236843f003c6d141dd801e077200bc479002d084600786028417003c2e1404788f2011a101c00f0689039623c80e480a7003c02941fd88f21472095c479025507ce007840e83df11e415f41eb801e1dda0f4c00f1c05079e007900a83ab003c8084075801e01d20e4c4791f01070e0078e14836f11e476341b5801e1e4a0d3c00f1451069623c86088343003c67d409d801e02720cac00f0f290626007876082ff003c3b9416f801e1df20b6c00f0ee90586007876c82bb003c3bd4155801e1e420a9c00f0f11051e007875e828b003c3c64143801e1e3a096c00f0f1504a60078778824f003c3ce4123801e1e0207fc00f0eb9039e007878681c7003c1d540c5801e1dfa05bc98505aa0a2a05ac7f301be1eba044caab036901d6134827e8097037c179402d805a065c58c402d81122b4c0168b15070e08e469383c7163500b60448ad315e2008426980e1005a02dc6938497195606f4006804b04c209ec1378aff15fa14ec70d89e315ea161c3a8404b816e32ac0058b0f00ea0e640448ad315e2008426980e1005a121c6658ac90d021a2434285870d9e197438a80b51622012c25d838511ca299c2d184e4816b0df41bd82fb1c0d01d657880e30a2a0224569802d001e0eac1c68b0f093a02dc05a8ccb00ea1a04588864100460d8c1e88b12816b349c0de849708f2098413d826f15fe2bf405a89e2816f2c3c578808915a600b458d80c5079609c413080b681c7022426980e115e200b456980e3070a2c440118b0f16260efc58d8d270cb606f2071c08909a60384578802d01c6163458d8d27037a196c58740e381122bc4569825900590226013802d011204f42c68cab1635022607381bd01c60222073c197001e039c0f88a3703e5039e01681971632121c2c38af115461a0c3228e1f161d02262cf8aff1a4e0222069c00f047903161018021091e06dc3418645033a2c6a02ec21506e608ec16f835306aa087c254805c816f06f40628afc81130b1c3858254810f1454043808901d2049a043c231016e14a411680d306a6039c04389c519560e94005812d03cd039e2948087138a039c31581231a4207a4288812881cf14141b7817f01fe04a2069c47902de0e941a18a46817f2fa40738c44816f02dc05f829b017e14a40ba8e911c4208b41188fc31f9e18ac5f780b705320dac04383a906a60b7c0c389c51a3a3ce406940c394e2077a05fc231045a14a471080bf08223f0c7f180c305d6279c80340d382861f82061c5291f863f3c2d8862b1b8e021c23389c5073613ba05fc5290bd502de118822d0a523884043862b0a4602fc07484bd18ae363c0ba81eb0b3202da05fc231045a14a471080871e263f0c7e789c502dd02de1188529021a0bac4e289e70fc1021e1d285290c56021c05b870b1f9102de028870b0c5614a46758d8f1f8605d4051c5b11fd1021e7e283a50a5217ac05b85610752028c70089590b6a18ac7208e9d010e08a45148051070611e455981c3008d02de1d480a3010e08c402882ee814714a42f58e9d1b1e01444ac85b50c560e0c6bf8fe8814311f414d40338066065c602403389a62bc40168487016e2cfc00c8bfb07d6003c5fa80c30d1e1a6c38880a30a2a051401980a117fd00ce5788b3f003200b41e880331e6608ec1568bed14da069c05f8bfd00960ba2019c02d15e22f741a68033180e349c0de40a195e200b405b8b3f17f6030c347869b028a028c28a8019090e0284007802317fa0e1402584bb0a960e341d5846308ca034c0428a6907ea05520a2c20f13fa091c5f0821517b9034e01683e307c21932061c0a117f602dc59f802d15e21b5436f8a691e020f3c5ff802317fa055c1c28276814700b45fd84870e2212ca050cc01014634ac0508c00816f02dc60080a3194d02de3858c0701860f2c0de40a3892e0f1c60340a1879206f2016c02d028a018c0cb8072805b051458b801900c6065c63f8a8b037a054c638801f06b6012c25d8c03049a068405b8c81050e1bd418084e31a5e1a0434480a301421b3c016865d11ca0dc4533811709fe05941d040b781a631740cb8c7f1806123c0a28063049a051c0de8b1719560024006810b0782221c63a80b71841054e0a381bd00460f0463a4145828a2db20a3c1bd079231e20a2c0d318ba003c0a281bd004a32bc77e41458e160f2c64040e3804a0302069c0d3032e31fa069cb1718da)))) (q (q (ReplayFast.packedGroup 6 0x142c003810080b7065c05183c1163d00e601080b7032e011c21d84650c5a363c14c82790bca39342d985b1018200e410689b31002032201cc1970c5a011c21d802102ea0a6413c8e670bca16c40e7804b104202dc0cb8d8f0c5a011c232843b004205d414c82791cce17942d881cf1c9a03042d9804b01223bb417f805b138a210c01c8074817f03ac1e580be818337f402982af071102de010829b00423404023843b08ca18b46c785e30bb215842ac8cab0e160a541cc80091cce04341068147015626cc1018eab03fa060415c883c816b32fc3cd4021808e10ec2088d8f0732030406f8d01036a02d413981bd019620cc010813b019e03ec05b40b59b1e34040da8399008e10ec05a88d7019607e422d80cf016e0c8413689cc816b363c68081b50732011c21d80b503f2116c06780b704da04ec46482d9102d04ee16b82db0fed02d66c781ca8043054c01082c5021602d203ac1bd03da01d411a895b000a2cbc5658b3501a708042ea40c1809620d41754047832e17ac31685e91af6011c228870b01a607ba057c293101d011e02380af08a1011e0ad862d1b1e17ac2f485b302be1584113804702d237f406082951a3a070409d4169808e083422840478bd6057c2b0862d0bd216c410a804682bf17ac025862d0bd216c424b856882b7065c2f5845102b61c2c106415b88a2089431681970bd635fc025821505de0a3c23482f905d9032e40188d681472cd45ca8bd117ae2f145748add07a2122c2ea806f15490136280808d067a013406540678a02394202fc063026608440e680ee80af024402f805d00ad017e02580670c5e363c0cb81750146179202bc1971afe3a74033862f0332015c02f815a81fb07c40484045808a03f2007c045001d0536022814c80ab011402a4155808a22ca0a9c0451d1d0546022850e828f01140ee4139808a1d8a07ac0450a69038e02281f281af011428940c3808a266a043c0451345017602285e3010e0174058843b1c5a3cbc111822d016210ec1cc8cf68163004430a40ab808a02aa030c045052d01762ef85d91a0e017404383830bc6121470c8d0f002201846c7870b016101862ef85d91a0e01741138061018610ec1bd80d3801632aa061c5df0bb2341c02e822707320186022837701c5017638585df0022021c6cb83b50bb2341c1c184850bc601741088f871e620aec6f1405d8bbe017423b8011010e17646838d97076a12142f18061138a024406182b506a6035a048c04501a5017604880110bc6017471680b1841a2032048c0111b2e021c24285df0bb2341c23280f5057a2a7a043c04507263a2c21d80e28107125c1488e5680a3038c022c3a50106011476d8470808b020c29180b104523f1404380510a520fa410684cf08e2072402280910afd02c60588529010e3f1404182e50466083c2c38147058e014428a80e1017627142358077038e1c3409c868d00de091c2f340b18106021c7e282e5058e38ec0a34087874a02c47e28151010e0baa0a8c0b11f8a0b8c75341478f8e0fb40a340b181623f120a3c3a5121d05162c6813c82870f04607413982ba1174091413787fe061a028c3a500a21852093c00b0a7d02de05b89850562204a07ec0d313b202aa010c021032e2c2a010caef09a640240108ad1004e2c246558b0d0b1a00b414185c9036211bc26340219612123c4b286830c8a00846558b0d0b1a387c5804021961203f401481f9001a2594342802100c62bdc24784d3005a08340fd8139070a050c58140fd805a04dc56880fd001a00a40fc8135085e2c0c0938b070287050c01181d082873ca41e08b04824f10441c3823881fb2b446558b0112ca1a0c322848f033a2c3207ac3b509823bd40c040df8022167a066c08f12f502f60a28147017a0fbc0a140bd828e04c417280e902a603640aa804b8022065c6f04011817a00442ae819719fe10640b482450c5217a475e891f01fa012c0a840bd817a00442aa855b0c52037c2db85d7194e32ac023800b0199037e0938011046d03360698f8703dd0046008855d048a03a4118408585aa1172008c55d0022021406683ed11a50336008855d0f7d021600885550ab603d41db81a50aba091421d80850f4a06243fd87f30f8e09543fb40858ab6155407a81a5087600442ae824507c6211406d8085036e0652042c8d1119a09b44654011802215542ad80f5076e08ea008c5550ab603d41db81a501c6004407a8555048a10ec3d081b707c62142008c5550aba156c07a8f11048a03a41db8375034a18a419580df062e057c0cf843b0022021406681b7194e05dc17888ef07c61f0a0bbc5550ab6157430681770bc6161c0d585bb15ba126462781ed17222e341e8890a819b033412d8a33043e0d9a0dbc60d1981057e07a85550ab60edc0d280e282a3057c1ef83ed101103d62ec83e901ea34043148f9306c103f644d83df07da1ec207ac5d90c520d842bb80fd0ab6157476981e101ea0fa42f1824502a20a044b981b7064a24fc3ec41b787c61fba0a8ce0f08b2077a07ec0f50bb218a41b085770aba091419c80fd07be1c5a07ec55d0bb218a41b0857701ea091419c81690ab60fa421d8b3b1d7203f40fc815107c6329c1e087a500da2d8a0b4c55d048a03a207ac55b0bb218a41b085770aba091407a82c3061a0c840f0887f07c605a207ac5d90c52) (ReplayFast.packedGroup 6 0xc0c2048eeb0a8e007c00482ab0132310442d885502c2344c02a401f9086007c3f287e3082e1faa00fc0d9116d0076172800705c618d4182852d0811005e129829b000d002e084816280131f1c02a80ff00120074010801f0046009c00587ab103200a4000881e8017002400f8023004e008407f801d001620e43d980170053186c21c833101361c8c39b8cf48017002400f8023004e008400e8e0f01fe08d400080051e2a1edc6b0800a804f1f943ee80050fd1007e010801e80470d1c04840218012136426e87e500021faa00fc0090f9e00043ea80011e2a161c07f801d046a383c219854d16fe2e1422585671702164c5b4828f16de3bac18d401d8122007400f80010fa9007e00487ce803b002400e8e870f9d00763dd801f0f9a00743e4401f80120e643e7401d8c3613740df40199a621c8a00bc04b1075002e42080011071002607f800900de1eea004c0ff0012109c26e8016801303fc0c9800b0fd610b426c800907a5002e00c80ff08be014400580570fc610542998c490fad006622f801909b213743f5804b12cd006607f8235084e03fc00bc0091a5100566d386fb0e3233cc37c86b7086216b418e866f141a345c6818335000d00460cd81210e5236b41c781d9049e181c0088dbb044600dc54f8017049a0832008c097002e024a003cd6b0002236400a8d6b0022232400280010ace001c46b40159ad6004408788c88023005402a862502da00441a38d6b0002095c52140158d9219940b680111ad6000400a8877133203e41cc899c802b35ac363871f00aa004400c884d1062005200cc05502da352c4654015873221ba008cd6b073235ac00080110ffe00744ce4011802205b40c880150186101c4c94015802a235c30f8011026205b40c8808f00aa13fc63e8ced1486136c26c86c90d8e1994374871f0e6a34cc22381d7003200c43298a67093a19643208dea802b00446b58dcd0822007c02a858702da06441a383f3002a1364405401f82da064406182cd132500464668d6b000200443ff801d933235ac000808702da208c16288d7058e0b3c787897680230d1c0488313118e35ac0cd80110b0e18cc00e82c7002a015200ec1210b7e341433a8a3b1b72108c06b8ed309f2087c181401582da3dbc1628e530eaa1d5c00787c6802305b446b805500220b1408e401182da235c6b58191068e38f422d854d019a172c0318a030fed003e04784ff0c4a064419b86c90d821b1c33286e90e3e1cd41c88dc30076127426b84d51ae212d42d3870d023219042b78368801b1aa437c869f0dfe1c0c28089eb1c9e188c299867d19fa129400c804905ea0bdc0a78003009a04142c582dd0d6a36a2005c05712c5002637d86e10715001e2c385c503710016680841900160b8c172863b0002003413380e9001e0044002800d05ca03a40ac800b032e0024003400598ae05640cb826503ee08841b780048023052417283090c0e02cc7f1400f8d2234dc2e8400d8732002c17182e50002003422582730ad63bac7218cbb0085003677d800b0f8e0b940cf8001001a3fb476c857307661d6430b803d07c62652006c2e305ca0b1c385830b1a460902005c00d05ca0564171819f0c76009c385860b114634dc7f18341001600ac1358166801b003400082e51e323c9c1cc819f0c7611a40cb80b31e5630e406b84251dee08644e288af07c61eea006c39905c60b942c38fed1db234dc7f1800d033e18ec23481970002379c62b80e90292174469d83af061202741128217138a25240408073006600b40e2887a801b0b9420c8fed0b023f8c69b8399033e18ec000800f00261024135817302f200d4006801501a208bc1d1812a801f34dc76c841907320b940cb8587033e18ec000800f0046055c11e833f1dd23a1c1128217046202fc42e400f95ba065c0568759000201540b381cb11b22b2426c8bd68017069c6fe810100a50026112819b00520e64063400780c218ec1638001000e280c0048ffb05ca3b647f18d371bce174401481e304810026456828d028a02ea003c061033e001410b8332800b271445640018002065c003862d008e05d421d800500960f5c3cd4007800202bc0008d8f101e349c05040059a1a377c2d885e48003008402380b70072000421d828f0caa05c40d683d900221e6a000c0011b1e001c01c8011000a01e40de4005823a224a000c007016e008402380390e160174008819704c210ec2088d8f195600347a080090002065c0de800b001e00144ad8b3501a62cba007c2c7046a07fc038812d02aa210c3108ee30179002e5658ae3070a2ba2000c001005a08ac421813507822b52000c10b00020f0464d817b19110006085801f0d9a05ec34485310782000411a8b72801300cc0f68143040a0f045a14007804200e405b80470e16065c106800f03e215642b085d900ba0044130843b08ca18b46c78cab0012002c0068399025e142c7a082030302121415b800708f616141e78c6915ba065c00e81ed02860f046058385168500760cb81af0d021a24320853100ea016c3088e9f1cfa028c1ae80c116ee2f1406a801c818329a466b8c2e8147326c5348c8880eb06bc340864100ea007c1e081af0d021904051838515c60b2c5df40a3959629a4597407580ea0e1456a8b4f0496042c59840759852335c64240078ac215643858197041a)) (q (ReplayFast.packedGroup 6 0x48a001c0050012004c00183ed1161000e02a861b0262002400281a100160004007874f0022006c280808d005a005400b89270b56000c47980191c8e0b0447080f300be0bf200cc05503421d3c2d58003011a140419e874d0026186c153806500d2006400f866d0e361cc409f851b1bae340c2f68107093613542c4852b1ae1007e0468501067a1a7c37881b319fa0fec07884bf0081000e0468002802f02343a781a100aa005c4798fbd00070c74001801981b605f2001c31d011a140419e861b0076006435186bb0e6e000c10985ed0345006633981650206345a00bc08d00aa140409881a11c86073400b80ef0d4603cc33988e10582391c0c14015811a00143a6874f0012068402a81170222044c08a892711e6390c00b86a30d3e199438d80a5014e375c0348133007618fc340896500650046112800a801f015400a80291b4e1bf438f84f70df21a7c30d850100ce2ea40468cfd1bae084c243849f0fda1a5432283f10969003600d831100c1001600580050045002e0048055004206340058023002200ac006802719f21b1c38f858700aa1d1c3a58399001e2422006c02b001a002c01186330042000402a83130fea0e6400f8fe511e20064476401f8002002c0068091004200ac191801f000d00ae011800b00220084000891500560b1c78788808057025402a400d80220024010818d000201540068cf90d9200ac42d8413122900ae07e8021001206340068027115a213402a8cf90d9219cc055802b01b63d6c68b890d13b223aa015c0210012063400680270002222a013c40700a900360558023001200840c6800100aa095c4d6852103b200340138329109a211c26c82cf01e61c941a888270bee1b1442786b100fa0532013c0230002095c4d685210156076400680110016008402a891511020252008c0fd02fe000407380090042063402a80ab002233e43618719004e04a43cb816e804f039c4ec816f01c635440624011800200840058027015603f40bf80e7064600440ea402781560024010800101ce05840c680fd02fe0eec0138115005500460088006805703144ec8128804704f41f78008801b092466c81710609002e0108001005e001c018800b1e7600ac740800d1fca022c34e400d970e3aea005c031005e001c0cb80090042063402a862501fa000403b86a90df21a7c01a82cf0d3a024400689ad03ce005c72180ab0892083c011800b10b6211c26c84b9013e092427d81d318a9002e036800b0151008e03b819700aa30fc26c885b00da008a00bc1cd03b233f400d400d81fa0024010818d006204c403b8001006a0b6c34e802f00aa00dc006801b000e0b1c167813d0072005c2bc80f700f6065c01e821503b63d8c0728c7a807b15e407b807b041900e603b805504a204841c781d90cea1ca447381250b4a17ec26c84610a8e00fa01bc009004200040c68031006a01dc017800701fa02e40bf81eb071e02aa01ac05500ee1aa438186cb06a20082018c02f000e0024010818d01fa000402a80f5121e24cc09188b100ee352c05583f310aa1504090838f03b20c1449288e1047e1c947b780f30bee0aa2017c00900420634000805504c20b540158077005e03d4499816b07e500be042802080570824000c001006100a6112801a801300a40158225001100a601b80350042012c55b802f0f9e01543ea8d450f4203f43dd80290f8e054403b8cef013e0b1c05585471b3e19d201bc02f0c2900d60178031005e1f3c010869d08521f52017c009005e0894015402f801200040108035156e0a7c3ea805501fe1f1c6a5802e806b03fc0c887d500aa054420287c6805f1e8400fc0110155004e035803500aa004c0cb818512b6271405d81cd003e047c00d401f81c2007c2f3802f03e2083c0dd81390d1a2dbc5a386810656022201ac1f10262383a016c1310351004e07e80b1032e07c4098810d0026383c4e2401386a618bc72681751c4207c41af8059024e004a015c02b005a00c60258614805b015401587cf0052006c28087d509721f1a015c7c701fe0014000801b00aa05443ea813d0a0221cc6d7861b0e3a1e8438c8e87083a1f32011c42b01b6058a007c00f004500a60c9818f01fd006e055801b117a001409e83ef0f79006e1f687bc802f00844928e81009e3de44404013802e004c7108cdd0036001a013ca070d921afc3398329086e16ac12f8f5b078a0fe2012c8b7044a230a011c4ff1959008601083ef0f8900860ae87c50316015447d807700422404012890709b2145c04f8489097213f427d87430e8a15246b8402180aa0094483815d004223a447d807f109601dc09e86330fea0e6447f88fd02361d6c4184021808a00840114025809604f2011cecf0f89008647f80550002241c47d839911fa006600c8830803b00747c6401f803e00840cb89c4804307c410a8060803f1c2c0f8809100c2007c00e821d0436005e00b835506a6004c09b8006803f39b4012810c803b00740908e0e803b04347078a7b003e260409282df1b72018430386050816390c0a0801d03d20ee4010817907b61e6a010c14b044612ac41e401f803a102c72181c3077202d4175401d800a18d462f82e305ca03b400f8199028200840e1801c80430184103821706060dfa00fcc5f05ca03b400382e30c6a001470b801d00c20d4c10382170096) (q (ReplayFast.packedGroup 2 0x48c112800d121d00060028615000a004445880550002277c0018855001e186c0cb800b00123b040038f11065a154406e88e1202e004c4798fbd05121ab42e64013803a020c641401187da0022007c009000200141f6893280070004001800501ce004c02a8933001624547ae802480070024002800307da) (ReplayFast.packedGroup 0 0x907da000402a800f001200140d081970016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19583 : (runProg 6 (evenMask 217) (s19583,get4 s19583 0) p19583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h42 h44 h76 h82 h84 h88 h94 h98 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u104 (R u100 (R u98 Z1845 98) 100) 104)
  have u108 := (R u104 (R u100 (R u98 Z1855 98) 100) 104)
  have u116 := (R u104 (R u100 (R u98 Z1856 98) 100) 104)
  have u68 := (R u104 (R u100 (R u98 Z1857 98) 100) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s19583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4980 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1094,(R Z6007 u68 68),Z1094,Z1094⟩,⟨Z2329,(R (R Z7244 u82 82) u94 94),Z2329,Z2329⟩,(R u127 Z3251 127)⟩,⟨⟨Z290,Z5134,Z290,Z290⟩,⟨Z1305,(R Z6482 u116 116),Z1305,Z1305⟩,⟨(R u113 Z2536 113),(R (R Z7731 u94 94) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3488⟩,⟨⟨(R Z562 u76 76),(R (R Z5264 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1492,(R (R Z6820 u68 68) u99 99),Z1492,Z1492⟩,(R u63 Z2815 63),Z3763⟩,⟨⟨(R u79 Z757 79),Z5531,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1923 u97 97),(R Z7034 u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3062 127),(R (R Z4780 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5023 u76 76) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1171,(R Z6091 u116 116),Z1171,Z1171⟩,⟨Z2356,(R (R Z7350 u94 94) u116 116),Z2356,Z2356⟩,(R u63 Z3269 63)⟩,⟨⟨Z354,Z5189,Z354,Z354⟩,⟨Z1349,(R Z6599 u99 99),Z1349,Z1349⟩,⟨(R u49 Z2606 49),(R Z7850 u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3540⟩,⟨⟨(R u79 Z647 79),(R (R Z5300 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,(R (R Z6878 u68 68) u116 116),Z1512,Z1512⟩,(R u88 Z2889 88),Z3830⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5583,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2065 104),Z7080,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R (R Z3122 u108 108) u116 116),(R (R (R Z4904 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5056 u76 76),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1236,(R Z6159 u116 116),Z1236,Z1236⟩,⟨Z2390,(R Z7486 u116 116),Z2390,Z2390⟩,Z3318⟩,⟨⟨(R u65 Z434 65),(R (R Z5220 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z6706 u116 116),Z1390,Z1390⟩,(R u113 Z2727 113),Z3614⟩,⟨⟨Z695,Z5328,Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6908 u82 82) u99 99),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2955 113),Z3886⟩,⟨⟨Z961,Z5707,Z961,Z961⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z7139 u99 99),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,(R u127 Z3166 127),(R (R (R Z4924 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5077,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1288,(R Z6228 u82 82),Z1288,Z1288⟩,⟨(R Z2478 u40 40),(R Z7642 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3393⟩,⟨⟨Z480,(R (R Z5243 u20 20) u84 84),Z480,Z480⟩,⟨Z1424,(R (R Z6737 u68 68) u94 94),Z1424,Z1424⟩,Z2775,Z3672⟩,⟨⟨(R u15 Z726 15),(R Z5388 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,(R Z6971 u94 94),Z1782,Z1782⟩,Z3009,(R Z4737 u76 76)⟩,⟨⟨Z1058,Z5837,Z1058,Z1058⟩,⟨(R u44 (R u42 Z2245 42) 44),(R (R Z7191 u82 82) u94 94),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,Z3217,(R Z4946 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4996 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1106 88),(R (R Z6019 u68 68) u116 116),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2343,(R (R Z7263 u82 82) u99 99),Z2343,Z2343⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z298 u102 102),Z5142,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1311,(R Z6511 u94 94),Z1311,Z1311⟩,⟨(R u49 Z2543 49),(R Z7785 u99 99),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3495⟩,⟨⟨Z579,(R (R (R Z5277 u20 20) u84 84) u102 102),Z579,Z579⟩,⟨(R Z1496 u94 94),(R (R Z6826 u68 68) u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u127 Z2846 127),Z3773⟩,⟨⟨(R u15 Z762 15),Z5537,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1946 u34 34) u40 40),(R Z7041 u82 82),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,Z3073,Z4785⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5032 u76 76),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u88 Z1212 88),Z6106,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u42 Z2360 42),Z7371,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5196 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1364,(R Z6619 u116 116),Z1364,Z1364⟩,(R u113 Z2633 113),Z3557⟩,⟨⟨(R u79 Z658 79),(R (R Z5304 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,Z6886,Z1516,Z1516⟩,(R u104 (R u88 Z2901 88) 104),Z3854⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5650,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z7106,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u63 Z3126 63),(R Z4909 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5061 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1262,Z6168,Z1262,Z1262⟩,⟨(R Z2398 u102 102),Z7577,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3326⟩,⟨⟨(R u65 Z446 65),(R (R Z5224 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z6712,Z1395,Z1395⟩,(R u113 Z2738 113),Z3618⟩,⟨⟨Z704,Z5334,Z704,Z704⟩,⟨(R Z1627 u24 24),(R Z6916 u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u42 Z2971 42),(R (R (R Z4218 u20 20) u84 84) u102 102)⟩,⟨⟨(R Z967 u84 84),Z5739,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z7149 u116 116),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,Z3195,(R (R (R Z4929 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z258,Z5103,Z258,Z258⟩,⟨Z1293,Z6246,Z1293,Z1293⟩,⟨(R Z2503 u108 108),Z7684,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3417⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5247 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1442 u84 84),(R Z6746 u68 68),(R Z1442 u84 84),(R Z1442 u84 84)⟩,Z2788,Z3686⟩,⟨⟨(R u79 Z743 79),Z5414,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),Z6980,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z3015 u106 106),(R Z4749 u76 76)⟩,⟨⟨Z1071,Z5860,Z1071,Z1071⟩,⟨(R u44 Z2252 44),(R Z7201 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R Z3227 u94 94),(R Z4950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5003 u76 76) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),Z6031,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2348,(R Z7282 u82 82),Z2348,Z2348⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z320 15),(R Z5159 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1324,(R Z6531 u94 94),Z1324,Z1324⟩,⟨(R u49 Z2550 49),(R Z7805 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3506⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5282 u20 20) u84 84) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1503,(R (R Z6831 u68 68) u94 94),Z1503,Z1503⟩,(R u127 Z2852 127),Z3799⟩,⟨⟨(R u15 Z766 15),Z5541,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2002 u40 40),(R Z7047 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u44 Z3087 44),Z4798⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5044 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1223 88),(R Z6135 u99 99),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2364,(R Z7423 u94 94),Z2364,Z2364⟩,(R u127 Z3295 127)⟩,⟨⟨(R u104 Z394 104),(R (R Z5204 u20 20) u84 84),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1371,(R Z6663 u116 116),Z1371,Z1371⟩,(R Z2669 u20 20),Z3575⟩,⟨⟨Z671,(R (R Z5308 u20 20) u84 84),Z671,Z671⟩,⟨Z1520,Z6895,Z1520,Z1520⟩,(R u49 Z2927 49),Z3873⟩,⟨⟨(R Z886 u20 20),Z5662,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2128,(R Z7115 u116 116),Z2128,Z2128⟩,(R u127 Z3151 127),(R Z4915 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5067 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1268,(R (R Z6192 u82 82) u94 94),Z1268,Z1268⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7609 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3352⟩,⟨⟨(R u65 Z452 65),(R (R Z5230 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,(R Z6719 u68 68),Z1401,Z1401⟩,(R u113 Z2745 113),Z3644⟩,⟨⟨Z712,Z5350,Z712,Z712⟩,⟨(R Z1631 u24 24),(R Z6929 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u42 Z2984 42),(R (R Z4242 u20 20) u84 84)⟩,⟨⟨Z1038,Z5749,Z1038,Z1038⟩,⟨(R u44 Z2191 44),Z7161,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3201,(R (R (R Z4934 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z267,Z5109,Z267,Z267⟩,⟨Z1297,Z6288,Z1297,Z1297⟩,⟨(R u49 Z2524 49),(R (R Z7709 u94 94) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3455⟩,⟨⟨(R u15 Z513 15),(R (R Z5253 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1447,(R (R (R Z6753 u68 68) u82 82) u94 94),Z1447,Z1447⟩,(R Z2802 u102 102),Z3733⟩,⟨⟨(R u79 Z747 79),Z5510,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,(R Z6991 u94 94),Z1894,Z1894⟩,(R u63 Z3037 63),Z4766⟩,⟨⟨Z1076,(R Z5959 u68 68),Z1076,Z1076⟩,⟨(R u44 Z2261 44),(R (R Z7224 u82 82) u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u63 Z3234 63),(R (R Z4970 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5008 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1159 88),(R Z6068 u99 99),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2352,(R (R Z7290 u82 82) u116 116),Z2352,Z2352⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z344 79),Z5178,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z6587 u99 99),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2594,Z7839,Z2594,Z2594⟩,Z3522⟩,⟨⟨(R u15 Z630 15),(R (R Z5289 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1507,(R (R Z6837 u68 68) u94 94),Z1507,Z1507⟩,(R (R Z2883 u24 24) u40 40),Z3823⟩,⟨⟨(R u79 Z787 79),(R Z5558 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z7065 u116 116),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R (R Z3118 u108 108) u116 116),Z4847⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z5052 u76 76),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u88 Z1232 88),Z6147,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2368,(R Z7459 u99 99),Z2368,Z2368⟩,(R u127 Z3299 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z5208 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,Z6672,Z1381,Z1381⟩,(R (R Z2673 u20 20) u36 36),Z3593⟩,⟨⟨Z690,(R (R Z5312 u20 20) u84 84),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6901 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2946 113),Z3879⟩,⟨⟨Z917,Z5694,Z917,Z917⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R Z7125 u94 94) u116 116),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u127 Z3162 127),(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5071 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,(R Z6212 u82 82),Z1283,Z1283⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7635 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3372⟩,⟨⟨Z471,(R (R Z5234 u20 20) u84 84),Z471,Z471⟩,⟨Z1410,(R (R Z6728 u68 68) u116 116),Z1410,Z1410⟩,Z2767,Z3661⟩,⟨⟨(R Z720 u94 94),Z5369,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6943 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2998,Z4547⟩,⟨⟨Z1051,(R Z5803 u102 102),Z1051,Z1051⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z7171 u116 116),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3209,(R Z4938 u76 76)⟩⟩,⟨⟨⟨Z276,Z5116,Z276,Z276⟩,⟨Z1301,(R Z6407 u94 94),Z1301,Z1301⟩,⟨(R u113 Z2529 113),(R (R Z7727 u94 94) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3462⟩,⟨⟨(R u79 Z551 79),(R (R Z5257 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R (R Z6782 u68 68) u94 94),Z1470,Z1470⟩,Z2806,Z3758⟩,⟨⟨(R u79 Z751 79),Z5521,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7013 u116 116),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u127 Z3051 127),(R (R Z4772 u20 20) u84 84)⟩,⟨⟨Z1084,(R (R Z5987 u68 68) u94 94),Z1084,Z1084⟩,⟨Z2318,(R Z7237 u82 82),Z2318,Z2318⟩,(R u63 Z3247 63),(R Z4975 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4988 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,(R Z6008 u68 68),Z1095,Z1095⟩,⟨Z2330,(R (R (R Z7245 u82 82) u94 94) u116 116),Z2330,Z2330⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z295 u102 102),Z5136,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1306,Z6488,Z1306,Z1306⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z7732 u94 94),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3489⟩,⟨⟨Z567,(R (R Z5265 u20 20) u84 84),Z567,Z567⟩,⟨Z1493,(R Z6821 u68 68),Z1493,Z1493⟩,(R u63 Z2826 63),Z3764⟩,⟨⟨(R u15 Z759 15),(R Z5533 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1932,(R Z7035 u116 116),Z1932,Z1932⟩,(R u127 Z3063 127),(R (R Z4781 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5026 u76 76) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1181,Z6095,Z1181,Z1181⟩,⟨Z2357,(R Z7351 u94 94),Z2357,Z2357⟩,(R u63 Z3272 63)⟩,⟨⟨Z364,Z5190,Z364,Z364⟩,⟨Z1350,(R Z6600 u99 99),Z1350,Z1350⟩,⟨(R u49 Z2608 49),(R Z7852 u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3542⟩,⟨⟨(R u79 Z648 79),(R (R Z5301 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,(R (R Z6881 u68 68) u116 116),Z1513,Z1513⟩,(R u104 (R u88 Z2895 88) 104),Z3831⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5585,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2066 104),Z7081,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R (R Z3123 u108 108) u116 116),(R Z4905 u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5057 u20 20) u84 84),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1257,(R Z6160 u116 116),Z1257,Z1257⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7487 u116 116),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3319⟩,⟨⟨(R u65 Z437 65),(R (R Z5221 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,(R Z6707 u116 116),Z1392,Z1392⟩,(R u113 Z2731 113),Z3615⟩,⟨⟨Z696,Z5329,Z696,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6911 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2956 113),(R (R Z4209 u20 20) u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z5723 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2143 42),(R (R Z7142 u99 99) u116 116),(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3175,(R (R (R Z4925 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z247,Z5084,Z247,Z247⟩,⟨Z1289,(R Z6231 u82 82),Z1289,Z1289⟩,⟨(R u104 Z2494 104),(R Z7664 u116 116),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3395⟩,⟨⟨Z491,(R (R Z5244 u20 20) u84 84),Z491,Z491⟩,⟨Z1427,(R Z6740 u68 68),Z1427,Z1427⟩,Z2776,Z3677⟩,⟨⟨(R u15 Z732 15),Z5404,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1786 u36 36),Z6976,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z3012 u106 106),(R Z4740 u76 76)⟩,⟨⟨Z1063,Z5853,Z1063,Z1063⟩,⟨(R u44 (R u42 Z2246 42) 44),(R (R Z7193 u82 82) u99 99),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,Z3220,(R Z4947 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4998 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1118 88),(R Z6023 u68 68),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2344,(R Z7266 u82 82),Z2344,Z2344⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z299 u102 102),Z5144,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1314,(R (R Z6521 u94 94) u116 116),Z1314,Z1314⟩,⟨(R u49 Z2545 49),(R Z7786 u99 99),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5279 u20 20) u84 84) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1497 u94 94),(R Z6827 u68 68),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u127 Z2847 127),Z3774⟩,⟨⟨(R u15 Z763 15),Z5538,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1950 u34 34) u40 40),(R (R Z7042 u82 82) u94 94),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,Z3080,Z4787⟩⟩,⟨⟨⟨Z88,(R Z5034 u76 76),Z88,Z88⟩,⟨(R u88 Z1216 88),Z6111,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u42 Z2361 42),(R Z7374 u116 116),(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u88 Z382 88),(R (R Z5197 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1366,Z6624,Z1366,Z1366⟩,(R u113 Z2635 113),Z3566⟩,⟨⟨(R u79 Z659 79),(R (R Z5305 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1517,Z6889,Z1517,Z1517⟩,(R u49 Z2914 49),Z3861⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5657,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z7107 u94 94),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u63 Z3127 63),(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5062 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1264,(R Z6170 u82 82),Z1264,Z1264⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7584 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3327⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5226 u20 20) u84 84) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1397,(R Z6713 u68 68),Z1397,Z1397⟩,(R u113 Z2739 113),Z3619⟩,⟨⟨Z706,Z5335,Z706,Z706⟩,⟨(R Z1628 u24 24),Z6917,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u42 Z2975 42),(R (R (R Z4219 u20 20) u84 84) u102 102)⟩,⟨⟨Z969,Z5741,Z969,Z969⟩,⟨(R u44 (R u42 Z2152 42) 44),Z7151,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,Z3198,(R (R (R Z4931 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z261,Z5104,Z261,Z261⟩,⟨Z1294,(R Z6250 u94 94),Z1294,Z1294⟩,⟨(R u49 Z2509 49),(R (R Z7701 u94 94) u99 99),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3418⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5249 u20 20) u84 84) u102 102),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z6747 u68 68),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,Z2794,Z3688⟩,⟨⟨(R u79 Z744 79),Z5420,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z6981,Z1871,Z1871⟩,(R Z3016 u106 106),(R Z4750 u76 76)⟩,⟨⟨Z1072,Z5869,Z1072,Z1072⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z7215 u82 82),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,(R Z3228 u94 94),(R Z4951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5004 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),Z6032,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2349 42),(R (R Z7287 u82 82) u116 116),(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z340 79),(R Z5163 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1330,(R Z6571 u99 99),Z1330,Z1330⟩,⟨(R u113 Z2572 113),(R Z7812 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3517⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5283 u20 20) u84 84) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1504,(R (R Z6833 u68 68) u94 94),Z1504,Z1504⟩,Z2855,Z3810⟩,⟨⟨(R u15 Z767 15),(R Z5551 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2006 104),(R (R Z7050 u82 82) u116 116),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u44 Z3091 44),Z4815⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5045 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z6136 u99 99),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u42 Z2365 42),(R Z7440 u94 94),(R u42 Z2365 42),(R u42 Z2365 42)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5205 u20 20) u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1375,(R Z6664 u116 116),Z1375,Z1375⟩,(R (R Z2670 u20 20) u36 36),Z3578⟩,⟨⟨Z679,(R (R Z5309 u20 20) u84 84),Z679,Z679⟩,⟨Z1525,(R Z6898 u116 116),Z1525,Z1525⟩,(R u49 Z2932 49),Z3874⟩,⟨⟨(R Z887 u20 20),(R Z5678 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2130 u97 97) u106 106),Z7116,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R u127 Z3152 127),(R Z4917 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5068 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1273,(R (R Z6199 u82 82) u99 99),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7627 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3353⟩,⟨⟨Z459,(R (R Z5231 u20 20) u84 84),Z459,Z459⟩,⟨Z1404,(R (R Z6720 u68 68) u94 94),Z1404,Z1404⟩,Z2753,Z3645⟩,⟨⟨Z715,Z5352,Z715,Z715⟩,⟨(R u88 Z1649 88),Z6930,(R u88 Z1649 88),(R u88 Z1649 88)⟩,Z2987,(R (R Z4250 u20 20) u84 84)⟩,⟨⟨Z1045,Z5750,Z1045,Z1045⟩,⟨(R u44 Z2198 44),(R Z7167 u116 116),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3202,(R (R (R Z4935 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z270,Z5111,Z270,Z270⟩,⟨Z1298,Z6290,Z1298,Z1298⟩,⟨(R u113 Z2525 113),(R Z7711 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3456⟩,⟨⟨(R u15 Z518 15),(R (R Z5254 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R (R Z6762 u68 68) u82 82),Z1452,Z1452⟩,(R Z2803 u102 102),Z3735⟩,⟨⟨(R u79 Z748 79),Z5515,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,(R Z7003 u99 99),Z1896,Z1896⟩,(R u127 Z3045 127),(R (R Z4768 u20 20) u84 84)⟩,⟨⟨Z1081,(R (R Z5963 u68 68) u82 82),Z1081,Z1081⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z7226 u82 82),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,(R u63 Z3237 63),(R Z4971 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5009 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1161 88),Z6080,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2353 42),(R (R Z7291 u82 82) u116 116),(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z346 79),Z5179,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z6591 u99 99) u116 116),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2596 49),(R Z7840 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3524⟩,⟨⟨(R u15 Z634 15),(R (R Z5290 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,(R (R Z6838 u68 68) u94 94),Z1508,Z1508⟩,(R (R Z2884 u24 24) u40 40),Z3826⟩,⟨⟨(R u79 Z788 79),Z5563,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z7070,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R Z3119 u116 116),Z4857⟩⟩,⟨⟨⟨Z146,(R Z5053 u76 76),Z146,Z146⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6148,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2377,(R Z7465 u116 116),Z2377,Z2377⟩,(R u127 Z3300 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5214 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R Z6691 u116 116),Z1382,Z1382⟩,(R u49 Z2706 49),Z3595⟩,⟨⟨Z691,Z5313,Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6902 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2947 113),Z3880⟩,⟨⟨(R Z940 u20 20),Z5695,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2135 u97 97),(R Z7126 u94 94),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3163 127),(R (R (R Z4921 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5072 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1285,(R Z6219 u82 82),Z1285,Z1285⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7639 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3375⟩,⟨⟨(R u42 Z472 42),(R (R Z5235 u20 20) u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1413,(R Z6729 u68 68),Z1413,Z1413⟩,Z2768,Z3663⟩,⟨⟨(R Z721 u94 94),Z5371,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6944,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3002,(R Z4733 u76 76)⟩,⟨⟨Z1052,(R Z5805 u102 102),Z1052,Z1052⟩,⟨(R Z2238 u108 108),Z7172,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3211,(R Z4939 u76 76)⟩⟩,⟨⟨⟨Z281,Z5127,Z281,Z281⟩,⟨Z1302,Z6444,Z1302,Z1302⟩,⟨(R u113 Z2530 113),(R Z7728 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3464⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5259 u20 20) u84 84) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R Z6791 u68 68),Z1471,Z1471⟩,(R u63 Z2808 63),Z3759⟩,⟨⟨(R u79 Z752 79),(R Z5523 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7024 u116 116),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u127 Z3056 127),(R (R Z4773 u20 20) u84 84)⟩,⟨⟨Z1085,(R (R Z5995 u68 68) u99 99),Z1085,Z1085⟩,⟨Z2319,(R (R (R Z7239 u82 82) u94 94) u99 99),Z2319,Z2319⟩,(R u127 Z3248 127),(R Z4976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4989 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1096,(R Z6015 u68 68),Z1096,Z1096⟩,⟨Z2341,(R (R Z7246 u82 82) u94 94),Z2341,Z2341⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z296 u102 102),Z5137,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1307,Z6490,Z1307,Z1307⟩,⟨Z2541,(R Z7770 u99 99),Z2541,Z2541⟩,Z3491⟩,⟨⟨Z573,(R (R Z5266 u20 20) u84 84),Z573,Z573⟩,⟨(R Z1494 u94 94),(R Z6823 u68 68),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u127 Z2834 127),Z3765⟩,⟨⟨(R u15 Z760 15),Z5534,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1934,Z7036,Z1934,Z1934⟩,Z3068,(R (R Z4782 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5027 u76 76) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1210 88),(R Z6103 u82 82),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2358,(R Z7352 u94 94),Z2358,Z2358⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5192,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1351,Z6608,Z1351,Z1351⟩,(R u49 Z2609 49),Z3543⟩,⟨⟨(R u79 Z656 79),(R (R Z5302 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1514,(R (R Z6882 u68 68) u116 116),Z1514,Z1514⟩,(R u104 Z2899 104),Z3832⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5605,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z7096 u94 94),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3124,(R Z4907 u76 76)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z5059 u20 20) u84 84),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1259,Z6163,Z1259,Z1259⟩,⟨(R (R Z2396 u102 102) u106 106),Z7488,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3320⟩,⟨⟨(R u65 Z440 65),(R (R Z5222 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z6708 u116 116),Z1393,Z1393⟩,(R u113 Z2732 113),Z3616⟩,⟨⟨Z697,(R Z5331 u102 102),Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6914 u82 82) u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2958 113),(R (R Z4211 u20 20) u84 84)⟩,⟨⟨(R Z965 u84 84),(R Z5724 u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2146 42),(R Z7143 u99 99),(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3177,(R (R (R Z4926 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z249,Z5087,Z249,Z249⟩,⟨Z1290,Z6234,Z1290,Z1290⟩,⟨(R u104 Z2495 104),Z7674,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3397⟩,⟨⟨Z502,(R (R Z5245 u20 20) u84 84),Z502,Z502⟩,⟨Z1433,(R Z6744 u68 68),Z1433,Z1433⟩,Z2778,Z3680⟩,⟨⟨(R u15 Z741 15),Z5406,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),Z6978,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3013,(R Z4745 u76 76)⟩,⟨⟨Z1064,Z5857,Z1064,Z1064⟩,⟨(R u44 Z2248 44),(R Z7198 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R Z3225 u94 94),(R Z4948 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4999 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z6024 u68 68),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2345,(R (R Z7269 u82 82) u116 116),Z2345,Z2345⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z308 15),Z5146,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1317,(R (R Z6523 u94 94) u116 116),Z1317,Z1317⟩,⟨(R u49 Z2546 49),(R (R Z7791 u99 99) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R u44 Z581 44),(R (R (R Z5280 u20 20) u84 84) u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1501,(R Z6828 u68 68),Z1501,Z1501⟩,(R u127 Z2849 127),Z3793⟩,⟨⟨(R u15 Z764 15),Z5539,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,(R (R Z7044 u82 82) u99 99),Z1977,Z1977⟩,(R u44 Z3085 44),Z4788⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5035 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1217 88),Z6112,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2362,(R Z7392 u116 116),Z2362,Z2362⟩,(R u127 Z3293 127)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R Z5199 u20 20) u84 84) u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1369,Z6628,Z1369,Z1369⟩,(R (R Z2645 u99 99) u116 116),Z3570⟩,⟨⟨(R u79 Z660 79),(R (R Z5306 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1518,(R Z6890 u94 94),Z1518,Z1518⟩,(R u49 Z2920 49),Z3866⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5659,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2084 42),(R Z7109 u99 99),(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u63 Z3128 63),(R (R Z4912 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z5064 u20 20) u84 84) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1265,(R Z6171 u82 82),Z1265,Z1265⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z7585 u94 94) u116 116),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3328⟩,⟨⟨(R u65 Z449 65),(R (R Z5227 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1398,(R (R Z6714 u68 68) u82 82),Z1398,Z1398⟩,(R u113 Z2743 113),Z3620⟩,⟨⟨Z708,Z5339,Z708,Z708⟩,⟨Z1629,(R Z6921 u94 94),Z1629,Z1629⟩,(R u42 Z2977 42),(R (R Z4237 u20 20) u84 84)⟩,⟨⟨Z1023,Z5745,Z1023,Z1023⟩,⟨(R u42 Z2155 42),Z7159,(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3199,(R (R (R Z4932 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z262,(R Z5106 u102 102),Z262,Z262⟩,⟨Z1295,Z6270,Z1295,Z1295⟩,⟨(R u49 Z2514 49),(R (R (R Z7702 u94 94) u99 99) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3451⟩,⟨⟨(R Z510 u106 106),(R (R Z5250 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z6749 u68 68) u82 82),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2797,Z3697⟩,⟨⟨(R u79 Z745 79),Z5427,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1873,(R (R Z6989 u94 94) u116 116),Z1873,Z1873⟩,(R Z3017 u106 106),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z1074,Z5872,Z1074,Z1074⟩,⟨(R u44 (R u42 Z2255 42) 44),(R (R Z7216 u82 82) u94 94),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,(R Z3229 u94 94),(R Z4966 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5006 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1156 88),Z6038,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2350,(R Z7288 u82 82),Z2350,Z2350⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z341 79),(R Z5164 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z6579 u99 99),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z7816 u116 116),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3519⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5284 u20 20) u84 84) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1505,(R (R Z6835 u68 68) u94 94),Z1505,Z1505⟩,Z2859,Z3813⟩,⟨⟨(R u15 Z768 15),(R Z5553 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2007 104),(R Z7051 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3101,Z4820⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5046 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),Z6139,(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u42 Z2366 42),(R (R Z7441 u94 94) u116 116),(R u42 Z2366 42),(R u42 Z2366 42)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5206 u20 20) u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1376,Z6667,Z1376,Z1376⟩,(R (R Z2671 u20 20) u36 36),Z3581⟩,⟨⟨Z688,(R (R Z5310 u20 20) u84 84),Z688,Z688⟩,⟨Z1526,Z6899,Z1526,Z1526⟩,(R u113 Z2940 113),Z3875⟩,⟨⟨(R Z888 u20 20),(R Z5679 u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z2131 u97 97) u106 106),Z7117,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R u127 Z3153 127),(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5069 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1280,(R Z6203 u82 82),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7628,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3357⟩,⟨⟨(R u42 Z463 42),(R (R Z5232 u20 20) u84 84),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1406,(R Z6725 u68 68),Z1406,Z1406⟩,Z2755,Z3649⟩,⟨⟨(R Z718 u94 94),Z5367,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u88 Z1650 88),(R Z6935 u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2992,(R Z4385 u102 102)⟩,⟨⟨Z1046,Z5752,Z1046,Z1046⟩,⟨Z2231,Z7169,Z2231,Z2231⟩,Z3203,(R (R (R Z4936 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z272,Z5112,Z272,Z272⟩,⟨Z1299,(R Z6339 u116 116),Z1299,Z1299⟩,⟨(R u113 Z2526 113),(R (R Z7720 u94 94) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3458⟩,⟨⟨(R u15 Z531 15),(R (R Z5255 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1455,(R (R Z6768 u68 68) u94 94),Z1455,Z1455⟩,(R Z2804 u102 102),Z3739⟩,⟨⟨(R u79 Z749 79),Z5519,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,(R (R Z7006 u99 99) u116 116),Z1897,Z1897⟩,(R u127 Z3049 127),(R (R Z4770 u20 20) u84 84)⟩,⟨⟨Z1082,(R (R Z5964 u68 68) u82 82),Z1082,Z1082⟩,⟨Z2295,(R (R Z7227 u82 82) u94 94),Z2295,Z2295⟩,(R u63 Z3238 63),(R Z4973 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5010 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1162 88),Z6088,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u42 Z2354 42),(R Z7292 u82 82),(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u63 Z3267 63)⟩,⟨⟨Z349,Z5180,Z349,Z349⟩,⟨Z1341,(R Z6595 u99 99),Z1341,Z1341⟩,⟨(R u49 Z2597 49),(R Z7841 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3525⟩,⟨⟨(R u79 Z645 79),(R (R Z5291 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R (R Z6860 u68 68) u116 116),Z1510,Z1510⟩,(R (R Z2885 u24 24) u40 40),Z3827⟩,⟨⟨(R u79 Z792 79),Z5565,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z7071 u94 94),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,(R Z3120 u108 108),(R Z4874 u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5054 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z6155,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2378,(R Z7483 u116 116),Z2378,Z2378⟩,Z3316⟩,⟨⟨(R u1 Z415 1),(R (R Z5218 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1387,Z6700,Z1387,Z1387⟩,(R u49 Z2707 49),Z3602⟩,⟨⟨Z693,Z5316,Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6905 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2952 113),Z3881⟩,⟨⟨(R Z941 u20 20),Z5704,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z7127 u94 94),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,(R u127 Z3164 127),(R (R (R Z4922 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5074,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1286,(R (R Z6223 u82 82) u116 116),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7640 u94 94) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3378⟩,⟨⟨(R u42 Z475 42),(R (R Z5236 u20 20) u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R Z1418 u20 20),(R (R Z6731 u68 68) u82 82),(R Z1418 u20 20),(R Z1418 u20 20)⟩,Z2769,Z3665⟩,⟨⟨(R Z722 u94 94),Z5372,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6945,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3004,(R (R (R Z4734 u20 20) u76 76) u84 84)⟩,⟨⟨Z1053,(R Z5810 u102 102),Z1053,Z1053⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z7177 u82 82) u94 94),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3214,(R Z4941 u76 76)⟩⟩,⟨⟨⟨Z285,(R Z5129 u102 102),Z285,Z285⟩,⟨Z1303,(R Z6450 u94 94),Z1303,Z1303⟩,⟨(R u113 Z2531 113),(R Z7729 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩,⟨⟨(R u79 Z556 79),(R (R Z5260 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R (R Z6807 u68 68) u94 94),Z1490,Z1490⟩,(R u63 Z2811 63),Z3761⟩,⟨⟨(R u79 Z753 79),Z5526,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7031 u116 116),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u127 Z3057 127),(R (R (R Z4775 u20 20) u84 84) u102 102)⟩,⟨⟨Z1086,(R (R Z5996 u68 68) u99 99),Z1086,Z1086⟩,⟨Z2326,(R (R Z7240 u82 82) u94 94),Z2326,Z2326⟩,(R u127 Z3249 127),(R Z4977 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4991 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1105 88),(R Z6016 u68 68),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2342,(R (R Z7247 u82 82) u94 94),Z2342,Z2342⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z297 u102 102),(R Z5139 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1308,(R (R Z6499 u94 94) u99 99),Z1308,Z1308⟩,⟨(R u49 Z2542 49),(R (R Z7773 u99 99) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3493⟩,⟨⟨Z576,(R (R Z5267 u20 20) u84 84),Z576,Z576⟩,⟨(R Z1495 u94 94),(R Z6825 u68 68),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u127 Z2837 127),Z3767⟩,⟨⟨(R u15 Z761 15),Z5536,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1944,(R Z7040 u82 82),Z1944,Z1944⟩,Z3071,(R (R Z4783 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5028 u76 76) u102 102),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u88 Z1211 88),(R Z6104 u82 82),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u42 Z2359 42),(R Z7368 u99 99),(R u42 Z2359 42),(R u42 Z2359 42)⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5194 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1356,(R Z6618 u116 116),Z1356,Z1356⟩,(R u49 Z2610 49),Z3553⟩,⟨⟨(R u79 Z657 79),(R (R Z5303 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1515,(R Z6884 u82 82),Z1515,Z1515⟩,(R u88 Z2900 88),Z3847⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5606,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z7104 u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u63 Z3125 63),(R Z4908 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z5060 u20 20) u84 84),Z194,Z194⟩,⟨Z1260,Z6164,Z1260,Z1260⟩,⟨(R Z2397 u106 106),(R Z7567 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3325⟩,⟨⟨(R u65 Z441 65),(R (R Z5223 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z6711,Z1394,Z1394⟩,(R u113 Z2733 113),Z3617⟩,⟨⟨Z702,Z5332,Z702,Z702⟩,⟨Z1606,(R Z6915 u82 82),Z1606,Z1606⟩,Z2965,(R (R (R Z4217 u20 20) u84 84) u102 102)⟩,⟨⟨(R Z966 u84 84),Z5730,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z7144 u99 99),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,Z3194,(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102)⟩⟩,⟨⟨⟨Z251,Z5102,Z251,Z251⟩,⟨Z1292,Z6242,Z1292,Z1292⟩,⟨Z2496,(R Z7682 u116 116),Z2496,Z2496⟩,Z3399⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5246 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z6745 u68 68) u116 116),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,Z2783,Z3682⟩,⟨⟨(R u79 Z742 79),Z5413,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),(R Z6979 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z3014 u106 106),(R Z4747 u76 76)⟩,⟨⟨Z1070,Z5858,Z1070,Z1070⟩,⟨(R u44 Z2249 44),(R Z7200 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R Z3226 u94 94),(R Z4949 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5001 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z6027 u68 68),Z1129,Z1129⟩,⟨Z2347,(R Z7281 u82 82),Z2347,Z2347⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z309 15),Z5147,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1318,(R Z6528 u94 94),Z1318,Z1318⟩,⟨(R u49 Z2548 49),(R (R Z7795 u99 99) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3505⟩,⟨⟨(R u44 Z585 44),(R (R (R Z5281 u20 20) u84 84) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1502,(R (R (R Z6830 u68 68) u94 94) u99 99),Z1502,Z1502⟩,(R u127 Z2850 127),Z3794⟩,⟨⟨(R u15 Z765 15),Z5540,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2001 u40 40),(R Z7045 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3086,Z4797⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5043 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1222 88),Z6120,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2363,(R Z7395 u116 116),Z2363,Z2363⟩,(R u127 Z3294 127)⟩,⟨⟨(R u88 Z393 88),(R (R Z5202 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1370,Z6660,Z1370,Z1370⟩,(R Z2668 u36 36),Z3572⟩,⟨⟨Z669,(R (R Z5307 u20 20) u84 84),Z669,Z669⟩,⟨Z1519,(R Z6892 u99 99),Z1519,Z1519⟩,(R u49 Z2921 49),Z3868⟩,⟨⟨(R Z885 u20 20),Z5661,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2109,Z7114,Z2109,Z2109⟩,(R u63 Z3140 63),(R Z4913 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5065 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1267,(R Z6187 u82 82),Z1267,Z1267⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7587 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3351⟩,⟨⟨(R u65 Z450 65),(R (R Z5229 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1400,(R Z6716 u68 68),Z1400,Z1400⟩,(R u113 Z2744 113),Z3642⟩,⟨⟨Z710,Z5341,Z710,Z710⟩,⟨(R Z1630 u24 24),Z6926,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u42 Z2981 42),(R (R Z4239 u20 20) u84 84)⟩,⟨⟨Z1025,Z5748,Z1025,Z1025⟩,⟨Z2189,(R Z7160 u116 116),Z2189,Z2189⟩,Z3200,(R (R (R Z4933 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z263,Z5107,Z263,Z263⟩,⟨Z1296,Z6286,Z1296,Z1296⟩,⟨(R u49 Z2515 49),(R (R Z7703 u94 94) u99 99),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3452⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5252 u20 20) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z6752 u68 68) u82 82),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R Z2800 u102 102),Z3727⟩,⟨⟨(R u79 Z746 79),Z5486,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1893,(R Z6990 u94 94),Z1893,Z1893⟩,(R u63 Z3030 63),Z4754⟩,⟨⟨Z1075,(R Z5955 u68 68),Z1075,Z1075⟩,⟨(R u44 (R u42 Z2258 42) 44),(R Z7223 u82 82),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,(R u63 Z3232 63),(R Z4968 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5007 u76 76),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u88 Z1158 88),(R Z6067 u99 99),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2351,(R Z7289 u82 82),Z2351,Z2351⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z343 79),Z5170,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z6580 u99 99),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z7837 u116 116),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3521⟩,⟨⟨(R u15 Z622 15),(R (R Z5288 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,(R (R (R Z6836 u68 68) u94 94) u116 116),Z1506,Z1506⟩,(R (R Z2882 u24 24) u40 40),Z3816⟩,⟨⟨(R u79 Z786 79),(R Z5555 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2029 u99 99),(R Z7052 u82 82),(R Z2029 u99 99),(R Z2029 u99 99)⟩,Z3110,Z4822⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5051 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z6140,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u42 Z2367 42),(R Z7442 u94 94),(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u127 Z3298 127)⟩,⟨⟨Z406,(R (R Z5207 u20 20) u84 84),Z406,Z406⟩,⟨Z1377,Z6668,Z1377,Z1377⟩,(R (R Z2672 u20 20) u36 36),Z3589⟩,⟨⟨Z689,(R (R Z5311 u20 20) u84 84),Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6900,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2943 113),Z3878⟩,⟨⟨Z889,Z5685,Z889,Z889⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z7119 u94 94) u99 99),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u127 Z3154 127),(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5070 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1282,(R Z6211 u82 82),Z1282,Z1282⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7629,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3359⟩,⟨⟨(R u42 Z466 42),(R (R Z5233 u20 20) u84 84),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1407,(R Z6727 u68 68),Z1407,Z1407⟩,Z2764,Z3651⟩,⟨⟨Z719,Z5368,Z719,Z719⟩,⟨(R Z1655 u94 94),(R Z6937 u99 99),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2995,(R Z4387 u102 102)⟩,⟨⟨Z1048,(R Z5802 u102 102),Z1048,Z1048⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7170 u116 116),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3208,(R Z4937 u76 76)⟩⟩,⟨⟨⟨Z275,Z5114,Z275,Z275⟩,⟨Z1300,Z6344,Z1300,Z1300⟩,⟨(R u113 Z2527 113),(R Z7722 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3460⟩,⟨⟨(R u79 Z550 79),(R (R Z5256 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1456,(R Z6781 u68 68),Z1456,Z1456⟩,(R Z2805 u102 102),Z3756⟩,⟨⟨(R u79 Z750 79),Z5520,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,(R Z7007 u99 99),Z1911,Z1911⟩,(R u127 Z3050 127),(R (R Z4771 u20 20) u84 84)⟩,⟨⟨Z1083,(R Z5966 u68 68),Z1083,Z1083⟩,⟨Z2316,(R Z7236 u82 82),Z2316,Z2316⟩,(R u63 Z3241 63),(R Z4974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5011 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R Z6089 u116 116),Z1167,Z1167⟩,⟨(R u42 Z2355 42),(R Z7321 u94 94),(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u63 Z3268 63)⟩,⟨⟨Z353,Z5186,Z353,Z353⟩,⟨Z1343,(R Z6596 u99 99),Z1343,Z1343⟩,⟨(R u49 Z2598 49),(R Z7849 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩,⟨⟨(R u79 Z646 79),(R (R Z5299 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1511,(R Z6872 u68 68),Z1511,Z1511⟩,(R u104 Z2888 104),Z3829⟩,⟨⟨(R u79 Z794 79),Z5581,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2064 104),(R Z7079 u116 116),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R (R Z3121 u108 108) u116 116),Z4892⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5055 u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1235,Z6156,Z1235,Z1235⟩,⟨Z2384,Z7484,Z2384,Z2384⟩,Z3317⟩,⟨⟨(R u1 Z426 1),(R (R Z5219 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R Z6703 u116 116),Z1389,Z1389⟩,(R u49 Z2719 49),Z3613⟩,⟨⟨Z694,Z5327,Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6906 u82 82) u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2953 113),Z3885⟩,⟨⟨Z960,Z5705,Z960,Z960⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z7137 u99 99),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,(R u127 Z3165 127),(R (R (R Z4923 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5076,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R Z6227 u82 82),Z1287,Z1287⟩,⟨Z2454,(R Z7641 u94 94),Z2454,Z2454⟩,Z3392⟩,⟨⟨(R u42 Z478 42),(R (R (R Z5238 u20 20) u84 84) u102 102),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1421,(R Z6736 u68 68),Z1421,Z1421⟩,Z2773,Z3668⟩,⟨⟨(R Z723 u94 94),(R Z5386 u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R Z6968 u116 116),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106)⟩,Z3006,(R Z4735 u76 76)⟩,⟨⟨Z1057,(R Z5813 u102 102),Z1057,Z1057⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z7186 u82 82),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,Z3215,(R (R Z4943 u76 76) u102 102)⟩⟩,⟨⟨⟨Z287,Z5132,Z287,Z287⟩,⟨Z1304,(R Z6451 u94 94),Z1304,Z1304⟩,⟨(R u113 Z2534 113),(R (R Z7730 u94 94) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩,⟨⟨(R u79 Z557 79),(R (R Z5263 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R (R Z6818 u68 68) u94 94),Z1491,Z1491⟩,(R u63 Z2814 63),Z3762⟩,⟨⟨(R u79 Z754 79),Z5528,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7032,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u127 Z3061 127),(R (R Z4779 u20 20) u84 84)⟩,⟨⟨Z1093,(R Z5999 u68 68),Z1093,Z1093⟩,⟨Z2327,(R (R Z7242 u82 82) u94 94),Z2327,Z2327⟩,(R u127 Z3250 127),(R Z4978 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19583 ok19583)
