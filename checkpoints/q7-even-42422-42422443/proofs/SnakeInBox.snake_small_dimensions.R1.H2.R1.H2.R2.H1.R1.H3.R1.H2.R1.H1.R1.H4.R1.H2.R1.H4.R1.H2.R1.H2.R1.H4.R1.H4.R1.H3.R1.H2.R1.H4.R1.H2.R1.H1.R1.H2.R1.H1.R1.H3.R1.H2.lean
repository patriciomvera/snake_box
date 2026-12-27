import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s34458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 747678907909849108) (lf 57349)) (node (lf 10537312397) (lf 1117015863829921888) (lf 10537312397) (lf 10537312397)) (node (lf 680003) (lf 1080983764853276716) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 1004411580500721714) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9740061028098481635332) (lf 3506545) (lf 7748461263454904713252) (lf 9740061028098481635332)) (node (lf 1368103) (lf 927825091356852248) (lf 1368103) (lf 1368103)) (node (lf 1974417) (lf 1008926169741606976) (lf 1974417) (lf 1974417)) (node (lf 8121147447) (lf 1062972121162809418) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956877) (lf 1080971123154092056) (lf 1062942977796112426) (lf 9731956877)) (node (lf 16107552912) (lf 810733698323644444) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956933029609626) (lf 909801897895477256) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 747672310840082440) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 107214463828020) (lf 1044936276405190712) (lf 14429642887)) (node (lf 35737953558581) (lf 1116991671687872552) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852597349) (lf 105013293514772) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 747674509863337996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3457359) (lf 828743701202665492) (lf 1335431)) (node (lf 1269911) (lf 702640711002193936) (lf 1269911) (lf 1269911)) (node (lf 1630345) (lf 6863008549512073887796) (lf 1630345) (lf 1630345)) (node (lf 110620845065368920025317422) (lf 1004418177973239864) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11476770955) (lf 3391869) (lf 8707755005684329529380) (lf 11476770955)) (node (lf 31338833174537) (lf 1116976278525018136) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832787605) (lf 9298167932724164952142) (lf 14832787605) (lf 14832787605)) (node (lf 66528306077753) (lf 129749620613208) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82814444134824463330082835) (lf 1008913529384468508) (lf 8560118010396182773810) (lf 82814444134824463330082835)) (node (lf 8929061901273753084066) (lf 963856087935975452) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16980353243) (lf 1004384090159480844) (lf 16980353243) (lf 16980353243)) (node (lf 2023615) (lf 828737104132898824) (lf 2023615) (lf 2023615))) (node (node (lf 84122774184073) (lf 1008913531129298998) (lf 1044956066809086020) (lf 84122774184073)) (node (lf 35737953443865) (lf 963883575726948392) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047274535) (lf 1004413778584485924) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 801717707270930444) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3342681) (lf 1044916485195890708) (lf 4630683653)) (node (lf 6509830169) (lf 8264952072126085890064) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 8043744285419708792884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 6376063044) (lf 16175194345) (lf 16175194345))) (node (node (lf 86321394720901) (lf 783715955024183312) (lf 7305676356389798494246) (lf 86321394720901)) (node (lf 90068884532267569981440010) (lf 8264961083723387158552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804116066455) (lf 9298240000213807661152) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 129757338304620) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182836931263069331474) (lf 138549404860456) (lf 8707809056576439468082) (lf 10182836931263069331474)) (node (lf 11363716797751741530132) (lf 1116978477548437532) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1827023) (lf 990868890211549196) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 990866692597579784) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959660571) (lf 123158389325888) (lf 8707854105766852788298) (lf 3959660571)) (node (lf 12550824107) (lf 1135039055815114792) (lf 12550824107) (lf 12550824107)) (node (lf 13282160193960349040680) (lf 105014501081126) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326251) (lf 1062926485121695756) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 765702102512386084) (lf 9597689991)) (node (lf 1368227) (lf 9150666003643397701648) (lf 1368227) (lf 1368227)) (node (lf 12322848423038629232654) (lf 9150566945342316298294) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880275) (lf 108858027212870) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 878287699444989976) (lf 1062940778772856870) (lf 13892722831)) (node (lf 1351139264859242508) (lf 8043744270026546003992) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 67626072694859) (lf 1004392885984198664) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 666607517547266056) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312389) (lf 819750800632234030) (lf 7453376419664914595896) (lf 10537312389)) (node (lf 93696104730988573316399126) (lf 100059182366760) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1925349) (lf 1004403881905946644) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 6789140486433576091660) (lf 3178761) (lf 3178761))) (node (node (lf 51129237020685) (lf 981902379597906006) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 1008908577555300396) (lf 1564735) (lf 1564735)) (node (lf 16040960235) (lf 93464864260138) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 1062926485121859596) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 90119) (lf 3227975) (lf 6789167512429386874900) (lf 90119)) (node (lf 8117288054694580748428) (lf 1135043458626453624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221259480481796) (lf 1135030259721961516) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091627) (lf 1004423675128807474) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268778629) (lf 3277173) (lf 8707691955289546227748) (lf 10268778629)) (node (lf 88859811084653856798556166) (lf 1116976278524985368) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63228026216531) (lf 1080987063388209216) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 115455096979538) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 89620666974236) (lf 1044928579018358826) (lf 9731940489)) (node (lf 1466419) (lf 963856087935942684) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 1004418174752014344) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 765686708007419912) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13745439023113) (lf 963877534721294388) (lf 1062958370958917700) (lf 13745439023113)) (node (lf 35737953558569) (lf 1080963973643681832) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693637) (lf 860280998322323492) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 765688907030675468) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3195219) (lf 828743703081713684) (lf 1597579)) (node (lf 1237135) (lf 79169132494864) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 9150404814656219037748) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 1044940129259290680) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 3539325) (lf 909817292467552292) (lf 11476885643)) (node (lf 57728185999397) (lf 8264925054926368129048) (lf 57728185999397) (lf 57728185999397)) (node (lf 14765670548) (lf 8855446079352376918102) (lf 14765670548) (lf 14765670548)) (node (lf 113643749955258445950943288) (lf 1044957723861254236) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 909824986230325298) (lf 14161191059)) (node (lf 1482805) (lf 1116978477548273692) (lf 1482805) (lf 1482805)) (node (lf 15101304989) (lf 1004396184787566604) (lf 15101304989) (lf 15101304989)) (node (lf 2105473) (lf 828737106011947016) (lf 2105473) (lf 2105473))) (node (node (lf 101715631349909) (lf 107214866481210) (lf 129750157590596) (lf 101715631349909)) (node (lf 101717107974297) (lf 1008923970718318632) (lf 101717107974297) (lf 101717107974297)) (node (lf 16040927463) (lf 1044940127917113380) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 7748461250260765179916) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 6789149506826970382372) (lf 11074084997)) (node (lf 10805813401) (lf 963849490866372624) (lf 10805813401) (lf 10805813401)) (node (lf 7315628107) (lf 9298122882434240004148) (lf 7315628107) (lf 7315628107)) (node (lf 17248952557) (lf 127556167467076) (lf 17248952557) (lf 17248952557))) (node (node (lf 85771571798154) (lf 89619861864464) (lf 801731997700866086) (lf 85771571798154)) (node (lf 837765199679471754) (lf 8264979098121896673304) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1108007568553853078) (lf 122606552866852) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 6272523563778688778248) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321931657363) (lf 113260637044780) (lf 990889782341763122) (lf 86321931657363)) (node (lf 12148170917) (lf 8265105201110486532124) (lf 12148170917) (lf 12148170917)) (node (lf 106390194929471084095537184) (lf 1044957718492545036) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952545) (lf 6051198665889813790732) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361555) (lf 136352529055808) (lf 1062970465587003480) (lf 10537361555)) (node (lf 16845856939) (lf 98960341893164) (lf 16845856939) (lf 16845856939)) (node (lf 136905372803301) (lf 1004413778718703654) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522861) (lf 8707754992490189996044) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 765702104391434276) (lf 11208351879)) (node (lf 29140078370853) (lf 702645109048705048) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040714443) (lf 1080966172667019322) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 1062972120894373958) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 878297595049787416) (lf 91267250454566) (lf 13892706439)) (node (lf 61026049777679) (lf 9298122867041077215256) (lf 61026049777679) (lf 61026049777679)) (node (lf 104576584825608357357895706) (lf 1004396184519131144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227553884) (lf 6272631650169745866760) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1237015) (lf 107214061174830) (lf 909828285704781880) (lf 1237015)) (node (lf 101717107859607) (lf 119852807585832) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925351) (lf 1004411578487455764) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 7748371178268217606156) (lf 3326217) (lf 3326217))) (node (node (lf 10478164980977407000588) (lf 1117010363385823267) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516143) (lf 131948912050220) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 1004418177033715754) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 1044912087149379596) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 801722102096216084) (lf 77978150488493595035746308)) (node (lf 221199) (lf 6641512492847125954576) (lf 221199) (lf 221199)) (node (lf 12027664488512300269574) (lf 6715425586424339398702) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131957302051044) (lf 1062972119552196658) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1812045835) (lf 3408249) (lf 945846087204765732) (lf 1812045835)) (node (lf 819750800901554310) (lf 819738698689380376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12470512451469747699730) (lf 1135039055815114816) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781975) (lf 1044957723190165586) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187977) (lf 783715955829489692) (lf 8707908131370195288106) (lf 1187977)) (node (lf 92487031319405306755432466) (lf 1116978477548240924) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718605853) (lf 1004423672310235144) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 8560054936911655288840) (lf 2105567) (lf 2105567))) (node (node (lf 48929945329673) (lf 1008913530995081268) (lf 990902974870536260) (lf 48929945329673)) (node (lf 66524279136297) (lf 1080966172666970152) (lf 66524279136297) (lf 66524279136297)) (node (lf 6778560549) (lf 860288694903832612) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 8117333081340843999244) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3342675) (lf 81371645640724) (lf 872488965)) (node (lf 1826959) (lf 1116971880478474256) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 963869282075672628) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 122607895478328) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3473791) (lf 90167738826788) (lf 1155085)) (node (lf 10920940896786378424328) (lf 7600869289869380583448) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48934106587159) (lf 9298239994716249522262) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956185273) (lf 122610311397468) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 98960543219752) (lf 1044932977064706098) (lf 14161240211)) (node (lf 29140480991253) (lf 8264952078723155656732) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 122604942295052) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 1062924286098440200) (lf 8658067521) (lf 8658067521))) (node (node (lf 720660063086346376) (lf 1116999922454822970) (lf 8707908146763358076998) (lf 720660063086346376)) (node (lf 101717040857240) (lf 1008926169741606952) (lf 101717040857240) (lf 101717040857240)) (node (lf 16040911047) (lf 105014367256612) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 8707691942095406694412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 738671712145571973) (lf 3375457) (lf 8560036937906308562980) (lf 738671712145571973)) (node (lf 15100813465) (lf 8265069165716397735952) (lf 15100813465) (lf 15100813465)) (node (lf 6241689613) (lf 9150593965840568942644) (lf 6241689613) (lf 6241689613)) (node (lf 2105585) (lf 129757338239044) (lf 2105585) (lf 2105585))) (node (node (lf 3154255887) (lf 963877532305375248) (lf 801732000922091558) (lf 3154255887)) (node (lf 8633913991695749628042) (lf 1008889885857677336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882073) (lf 14965997631) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315739) (lf 7453115184498247565320) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312403) (lf 123156241842220) (lf 891813885987291192) (lf 10537312403)) (node (lf 12416622741) (lf 8855446047466539712540) (lf 12416622741) (lf 12416622741)) (node (lf 1153045214564941984) (lf 76973599350796) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 666609715228344332) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 981897979403911246) (lf 1062977063193772136) (lf 12550627475)) (node (lf 16980074677) (lf 1080962874132037676) (lf 16980074677) (lf 16980074677)) (node (lf 1117024664621465828) (lf 1004423674323501094) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309875) (lf 8117477196528920117260) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 7748434241857140441124) (lf 13356032135)) (node (lf 88255274378863047984037892) (lf 8855139800492854706200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1843407) (lf 963883575726948416) (lf 1843407) (lf 1843407)) (node (lf 68727597867061) (lf 1004418179181199434) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 89620398735384) (lf 801734196724121642) (lf 9346855575561)) (node (lf 11745452175) (lf 8855446045267516456984) (lf 11745452175) (lf 11745452175)) (node (lf 138003542139083) (lf 828737104602660872) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599021) (lf 7453223270889304653832) (lf 16980599021) (lf 16980599021))) (node (node (lf 5838921751) (lf 981880387217866798) (lf 8707809059874974351416) (lf 5838921751)) (node (lf 135801968418983) (lf 138546786959400) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 1004418175557320724) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 8707601870102859120652) (lf 3326221) (lf 3326221))) (node (node (lf 10537361549) (lf 1008926176385433690) (lf 10537361549) (lf 10537361549)) (node (lf 1441187619047669792) (lf 1008919572671741996) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15772246187) (lf 105014769909802) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 6789140490831622602772) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 8707664924895688933396) (lf 1335429)) (node (lf 1319063) (lf 8855121781696298680336) (lf 1319063) (lf 1319063)) (node (lf 15503843527) (lf 9298086850338686091310) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 122607492825138) (lf 1957999) (lf 1957999))) (node (node (lf 2885902347) (lf 3539321) (lf 1062939679261229092) (lf 2885902347)) (node (lf 8486322024707295297670) (lf 963853888912719896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134419) (lf 8265123242996786741326) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 122610311200856) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 107212853215260) (lf 7305739413381651562546) (lf 5570207763)) (node (lf 102816485367955) (lf 819740897712635932) (lf 102816485367955) (lf 102816485367955)) (node (lf 8389369885) (lf 1062924286098661384) (lf 8389369885) (lf 8389369885)) (node (lf 2056415) (lf 801715506368626696) (lf 2056415) (lf 2056415))) (node (node (lf 48932092846089) (lf 107214598045750) (lf 1062964968028782660) (lf 48932092846089)) (node (lf 66524816023605) (lf 123151745286184) (lf 66524816023605) (lf 66524816023605)) (node (lf 129757943210148) (lf 122606552907812) (lf 129757943210148) (lf 129757943210148)) (node (lf 3473695) (lf 801717704049704972) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 1062930883168370708) (lf 1409392645)) (node (lf 4362346525) (lf 1008885487811002384) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 1116991671687970868) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657386792662171752) (lf 111057050353732) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3020038157) (lf 734172510832263184) (lf 1044925281288912932) (lf 3020038157)) (node (lf 58827831877675) (lf 8855247886883911794712) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511432038939215052822) (lf 9298167939321234718810) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905708339384) (lf 127556167565416) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 15944596496403) (lf 123156241842216) (lf 891810590539431986) (lf 15944596496403)) (node (lf 64325255864357) (lf 927827290380304412) (lf 64325255864357) (lf 64325255864357)) (node (lf 778319) (lf 945832893937762316) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 909801899304763400) (lf 8657969249) (lf 8657969249))) (node (node (lf 828750302635262088) (lf 119857706909760) (lf 990902974870650954) (lf 828750302635262088)) (node (lf 136351858458776) (lf 1080987063388209192) (lf 136351858458776) (lf 136351858458776)) (node (lf 15503777959) (lf 860285396503117862) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 945832893065232396) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 6789167521225479897124) (lf 2617319431)) (node (lf 319523) (lf 8265123208911926280208) (lf 319523) (lf 319523)) (node (lf 1495254456089526284) (lf 1008906378532094006) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7986896947) (lf 909835989198389318) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 1008913528579162128) (lf 8707691956389057855526) (lf 5301985295)) (node (lf 59926403915789) (lf 7896134288639582126104) (lf 59926403915789) (lf 59926403915789)) (node (lf 1549304248486510616) (lf 1004379691844468744) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846119099) (lf 8707493781512778776584) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537345173) (lf 138549404860460) (lf 990893079265837112) (lf 10537345173)) (node (lf 1499191) (lf 9298239962830412316700) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 1004393986301149204) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 666609718449569804) (lf 3293443) (lf 3293443))) (node (node (lf 14698373275) (lf 1080977173353726030) (lf 14698373275) (lf 14698373275)) (node (lf 16912957620) (lf 963870381587218476) (lf 16912957620) (lf 16912957620)) (node (lf 7315742763) (lf 105014501474342) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 8707809035685718540300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541666164741) (lf 3375473) (lf 801730901410463780) (lf 22541666164741)) (node (lf 125356406513826) (lf 783709901133512728) (lf 125356406513826) (lf 125356406513826)) (node (lf 15101190289) (lf 1008923970718318656) (lf 15101190289) (lf 15101190289)) (node (lf 13724936101522781798452) (lf 1004423676739420234) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1224988445433233416) (lf 963877532842246168) (lf 828755795830571050) (lf 1224988445433233416)) (node (lf 8781505959233624260750) (lf 9298239960631389061144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407790235) (lf 122604673859592) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050845) (lf 738665113464373256) (lf 17249050845) (lf 17249050845))) (node (node (lf 14429659287) (lf 1116988376039227438) (lf 101162855104568) (lf 14429659287)) (node (lf 9076653869361651925142) (lf 98960341893160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990819) (lf 1044916484390510612) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 6789149493632830849036) (lf 3522833) (lf 3522833))) (node (node (lf 10805813397) (lf 1135026965952036954) (lf 10805813397) (lf 10805813397)) (node (lf 1597507) (lf 1080981565829988396) (lf 1597507) (lf 1597507)) (node (lf 7584194667) (lf 105015306387506) (lf 7584194667) (lf 7584194667)) (node (lf 3547567) (lf 8707601874500905631764) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 8707610881700160389140) (lf 155653)) (node (lf 121506572181645) (lf 1117015865977405536) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 1117012562409111596) (lf 1630403) (lf 1630403)) (node (lf 7584194605) (lf 1004413779524010034) (lf 7584194605) (lf 7584194605))) (node (node (lf 84122371432583) (lf 3539313) (lf 828752497295687716) (lf 84122371432583)) (node (lf 30239724216359) (lf 963853888912687128) (lf 30239724216359) (lf 30239724216359)) (node (lf 16175079569) (lf 1080983764853276736) (lf 16175079569) (lf 16175079569)) (node (lf 7986667575) (lf 111063493148746) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187983) (lf 1116982327987077144) (lf 93466273546282) (lf 1187983)) (node (lf 16107552912) (lf 819740897712603164) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956382669815962) (lf 1004413776705437704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 8560036922513145774088) (lf 1007727) (lf 1007727))) (node (node (lf 14429905047) (lf 927848737702264884) (lf 1062950674914705464) (lf 14429905047)) (node (lf 31339772813353) (lf 1135006070465789992) (lf 31339772813353) (lf 31339772813353)) (node (lf 7047258181) (lf 122605479559188) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 8560036924712169029644) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3490127) (lf 8117396136133673811988) (lf 1597575)) (node (lf 1269903) (lf 9150287701274697891856) (lf 1269903) (lf 1269903)) (node (lf 15637995657) (lf 819754092523339828) (lf 15637995657) (lf 15637995657)) (node (lf 16175194347) (lf 105015709204536) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 3416479) (lf 8117477209723059650596) (lf 13624254603)) (node (lf 57728185999399) (lf 1134990677302935576) (lf 57728185999399) (lf 57728185999399)) (node (lf 1802450) (lf 8265123247394833252438) (lf 1802450) (lf 1802450)) (node (lf 66528305946681) (lf 129757338239064) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10134659219) (lf 1080953531236483100) (lf 8707691962986127622194) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 981870486713892892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832853149) (lf 1004392886252634124) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 8117396129536604045320) (lf 1958111) (lf 1958111))) (node (node (lf 101715094462613) (lf 1080971125167358006) (lf 1062970465587003460) (lf 101715094462613)) (node (lf 66524816023593) (lf 1008919572671741992) (lf 66524816023593) (lf 66524816023593)) (node (lf 7449927751) (lf 1004418176631062564) (lf 7449927751) (lf 7449927751)) (node (lf 3227941) (lf 828739301813977100) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 1062930883705405460) (lf 4630814725)) (node (lf 4362346513) (lf 9150395787665754980368) (lf 4362346513) (lf 4362346513)) (node (lf 6241738821) (lf 8265105214304626065460) (lf 6241738821) (lf 6241738821)) (node (lf 1974511) (lf 14965997636) (lf 1974511) (lf 1974511))) (node (node (lf 702640716170477700) (lf 878297594512916496) (lf 765703202024013862) (lf 702640716170477700)) (node (lf 102816082649227) (lf 9150404799263056248856) (lf 102816082649227) (lf 102816082649227)) (node (lf 1108007568553951430) (lf 9298276029010826690656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 5460866824533992112136) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836929063844724740) (lf 107214061027372) (lf 945853786067976242) (lf 10182836929063844724740)) (node (lf 12416622771) (lf 1134992876326354972) (lf 12416622771) (lf 12416622771)) (node (lf 1843297) (lf 1004423672578670604) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 8707908112678497615880) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107144219) (lf 131952334995520) (lf 8707908148962381332554) (lf 6107144219)) (node (lf 12550824091) (lf 1135043453861691432) (lf 12550824091) (lf 12550824091)) (node (lf 13282196222757368004648) (lf 91265841004582) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391789) (lf 76973599129612) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 8117333094534983532580) (lf 10134560903)) (node (lf 1400995) (lf 702645107438092312) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339945998) (lf 8855446061760190873654) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 122608834773062) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 89620398571544) (lf 8707773021182350671910) (lf 11745222795)) (node (lf 1433647) (lf 8265105198911463276568) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961290) (lf 860278797419986952) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419804) (lf 8707529810309797806088) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12147990677) (lf 878301994572759086) (lf 891813887195267128) (lf 12147990677)) (node (lf 101717107957927) (lf 4295327784) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 81370236354580) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 738667309266403340) (lf 3211529) (lf 3211529))) (node (node (lf 10477894764999764770828) (lf 1008923975214694486) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 532543) (lf 113254932676652) (lf 532543) (lf 532543)) (node (lf 16846266603) (lf 122606955561002) (lf 16846266603) (lf 16846266603)) (node (lf 3440955) (lf 8560280119092047478796) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 765693306419363860) (lf 155655)) (node (lf 270363) (lf 5756068777307456864272) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 1117024657037197356) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 1044940128856637490) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268844169) (lf 3309941) (lf 828752499174735908) (lf 10268844169)) (node (lf 88859811120682653817520134) (lf 1134990677302902808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033618214931) (lf 1117015860944044096) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130743) (lf 122609640079442) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 85764860043292) (lf 1062942977796276266) (lf 10805715085)) (node (lf 32439284441139) (lf 981870486713860124) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555816989) (lf 74773166751752) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 7453250292487068925960) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346069) (lf 981891933230809140) (lf 108859436351556) (lf 48929945346069)) (node (lf 35737953558553) (lf 1116992771199516712) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693605) (lf 1004396186398179364) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 7305676342096147333132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3227987) (lf 909808493555908628) (lf 1597587)) (node (lf 1564823) (lf 963849490866176016) (lf 1564823) (lf 1564823)) (node (lf 6107553867) (lf 837768491032854580) (lf 6107553867) (lf 6107553867)) (node (lf 16040943791) (lf 1062950674377465912) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3359103) (lf 8707809048879858073636) (lf 13624369291)) (node (lf 57727112224777) (lf 9150368770466037219352) (lf 57727112224777) (lf 57727112224777)) (node (lf 1802388) (lf 9150593984532266614870) (lf 1802388) (lf 1802388)) (node (lf 113643749955258445950812216) (lf 1062970465587028060) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013723795) (lf 10939105320) (lf 945853783786160178) (lf 12013723795)) (node (lf 31339638579237) (lf 1134992876326191132) (lf 31339638579237) (lf 31339638579237)) (node (lf 139103322218653) (lf 1004400582834143244) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 909801896486141960) (lf 8658067577) (lf 8658067577))) (node (node (lf 101715094446217) (lf 963877535123947578) (lf 8707773038774536716358) (lf 101715094446217)) (node (lf 136901614297269) (lf 1080981565829988392) (lf 136901614297269) (lf 136901614297269)) (node (lf 16577798375) (lf 1044957720103157796) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 828739303156154380) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 747687702660694052) (lf 10000375941)) (node (lf 10805813393) (lf 1008885487811166224) (lf 10805813393) (lf 10805813393)) (node (lf 6241738765) (lf 8265123228703135580212) (lf 6241738765) (lf 6241738765)) (node (lf 1974509) (lf 127550328922180) (lf 1974509) (lf 1974509))) (node (node (lf 85771370446980) (lf 107212047908880) (lf 7748434242956652068902) (lf 85771370446980)) (node (lf 1053944579064422562) (lf 927825091357048856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076798001593970114710) (lf 122606687084582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 6567671468958578475016) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516071190675) (lf 113262784528428) (lf 8707908135768241799218) (lf 99516071190675)) (node (lf 12148170901) (lf 9298122869240100470812) (lf 12148170901) (lf 12148170901)) (node (lf 12987084341976450695200) (lf 1062926485121916940) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1157563659344281824) (lf 6124985642184786214924) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10537361547) (lf 138549404860480) (lf 1062977062656868440) (lf 10537361547)) (node (lf 16845856923) (lf 927840484519739436) (lf 16845856923) (lf 16845856923)) (node (lf 16175145189) (lf 1004418176765280294) (lf 16175145189) (lf 16175145189)) (node (lf 3359023) (lf 891789699818504204) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 6789203550022498926628) (lf 13355835527)) (node (lf 55528357437477) (lf 7895909108658213191704) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893197967) (lf 1116994970222854202) (lf 13893197967) (lf 13893197967)) (node (lf 1126035163082014898) (lf 108864469893190) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 13892968591) (lf 810737553325326360) (lf 8707908129171172032550) (lf 13892968591)) (node (lf 11142328850567594852366) (lf 8265123213309972791320) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510733439179) (lf 860285394489851912) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020088513050675347548) (lf 6567779555349635563528) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3691192343) (lf 927848737299611694) (lf 8117477220718175928376) (lf 3691192343)) (node (lf 135802102669479) (lf 123151745122344) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990887) (lf 909808494965243924) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 738667310608580620) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875768844) (lf 1117010366271782998) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564859) (lf 136347495432236) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 122606955724842) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 1062926485658894348) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 801722103438393364) (lf 1106053)) (node (lf 188431) (lf 684626312492679184) (lf 188431) (lf 188431)) (node (lf 12027736546106338197510) (lf 9150395804158429397038) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554573168874) (lf 97864320016434) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 2885787659) (lf 3424633) (lf 90165859614756) (lf 2885787659)) (node (lf 1035927981531652258) (lf 837753097467297816) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12470512453668770955282) (lf 1135043453861691456) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781943) (lf 1062964968028889170) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319057) (lf 878300893853155356) (lf 1044928579823796266) (lf 1319057)) (node (lf 102816619602099) (lf 1134992876326158364) (lf 102816619602099) (lf 102816619602099)) (node (lf 8389402717) (lf 1044909887320743944) (lf 8389402717) (lf 8389402717)) (node (lf 2105535) (lf 8707628889501600137224) (lf 2105535) (lf 2105535))) (node (node (lf 48932092846101) (lf 1116991674574110772) (lf 1044946171204288580) (lf 48932092846101)) (node (lf 66524279136281) (lf 113254932676648) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906709733) (lf 1004403882979688484) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 8560054939110678544396) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 891794097865015316) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 1134986279256391696) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 981883680853590068) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 108864469516356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946263563) (lf 3506559) (lf 8707854084876131860516) (lf 1946263563)) (node (lf 1400875) (lf 7896017195049270280216) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 9298276023513268551766) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754200477928) (lf 1062977068226936936) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14161436819) (lf 10939269160) (lf 1062947375842623538) (lf 14161436819)) (node (lf 64324987412517) (lf 9150395794262824747036) (lf 64324987412517) (lf 64324987412517)) (node (lf 794719) (lf 891789698409218060) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 8707754990291166740488) (lf 8658034801) (lf 8658034801))) (node (node (lf 828750302635278484) (lf 113260637044800) (lf 1062958371496099910) (lf 828750302635278484)) (node (lf 136351858475188) (lf 1080983764853276712) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040911015) (lf 122606553301028) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 828739305035202572) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3408225) (lf 8707610890496253411364) (lf 1105927)) (node (lf 15100813457) (lf 8043744265628499492880) (lf 15100813457) (lf 15100813457)) (node (lf 7315431437) (lf 9298167918430513791028) (lf 7315431437) (lf 7315431437)) (node (lf 1990771) (lf 12818743364) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 981874338628845584) (lf 828753595465138214) (lf 5301739535)) (node (lf 24741897609229) (lf 1080947480969347096) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769369) (lf 127558314950719) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315707) (lf 630578720528236552) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147925139) (lf 123158389325868) (lf 909828284765208632) (lf 12147925139)) (node (lf 101716973625493) (lf 9150593952646429409308) (lf 101716973625493) (lf 101716973625493)) (node (lf 843877) (lf 122604942688268) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 7453151215494289850380) (lf 3219847) (lf 3219847))) (node (node (lf 14698111123) (lf 1008919577168183374) (lf 14698111123) (lf 14698111123)) (node (lf 16980074653) (lf 1116991671687872556) (lf 16980074653) (lf 16980074653)) (node (lf 1925227) (lf 1044940128051331110) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 8560199054298754662412) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 801730899531415588) (lf 7305658333200028598407)) (node (lf 88255274414891845003001860) (lf 9150287705672744402968) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1974479) (lf 1008919572671742016) (lf 1974479) (lf 1974479)) (node (lf 13724936103172250681444) (lf 111057050468426) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 18143082815497) (lf 107212584779800) (lf 7748434245155675324458) (lf 18143082815497)) (node (lf 16040452267) (lf 9150593950447406153752) (lf 16040452267) (lf 16040452267)) (node (lf 121510733373595) (lf 1004403881100640264) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599005) (lf 738665111585325064) (lf 16980599005) (lf 16980599005))) (node (node (lf 10268893331) (lf 981891932828155950) (lf 990893079266000952) (lf 10268893331)) (node (lf 135801968320663) (lf 1008901980485435432) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925315) (lf 81370236518420) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 738667312487628812) (lf 3375377) (lf 3375377))) (node (node (lf 121506572230797) (lf 1080983768276009050) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441222253865320504) (lf 1080977167783411756) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 9224444023324234301610) (lf 122606955954218) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473729) (lf 738671707312914452) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 801722105317441556) (lf 1597573)) (node (lf 1319055) (lf 9150269686876188377104) (lf 1319055) (lf 1319055)) (node (lf 15503909063) (lf 8265105211006091182126) (lf 15503909063) (lf 15503909063)) (node (lf 7584211023) (lf 122607895085112) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3187075) (lf 90167738662948) (lf 5033517067)) (node (lf 31338833174565) (lf 981868287690637336) (lf 31338833174565) (lf 31338833174565)) (node (lf 16309248211) (lf 9298140911126400680014) (lf 16309248211) (lf 16309248211)) (node (lf 66528440295481) (lf 127556167467096) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570224147) (lf 927848736091652124) (lf 7453313365971596410930) (lf 5570224147)) (node (lf 102816619585683) (lf 837755296490553372) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101305051) (lf 1062972116733624328) (lf 15101305051) (lf 15101305051)) (node (lf 2056383) (lf 8707664918298619166728) (lf 2056383) (lf 2056383))) (node (node (lf 84626873552489231146975240) (lf 963877534855512118) (lf 115456506216516) (lf 84626873552489231146975240)) (node (lf 31339638497305) (lf 131948912050216) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892455) (lf 891817740586237988) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 7305712370893166362636) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3211609) (lf 81371645804564) (lf 2483134469)) (node (lf 6509830173) (lf 1080943082922672144) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 1135006070465888308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723052) (lf 122609103093828) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3020136461) (lf 878287698908119056) (lf 1062939679798427684) (lf 3020136461)) (node (lf 90067113590792198824411146) (lf 9150395792063801491480) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 135804116164807) (lf 9150666044325327929434) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315186360) (lf 127558315049064) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 29139004465171) (lf 131952334995496) (lf 7748542335944778924082) (lf 29139004465171)) (node (lf 64325255864341) (lf 963856087936139292) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843423) (lf 1004418175020449804) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 1044909887320686600) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 119859854393408) (lf 1044946171204403274) (lf 1269787)) (node (lf 1531963) (lf 1117015860944044072) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 1004400584578973734) (lf 1908841) (lf 1908841)) (node (lf 3195179) (lf 76971720081420) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 765702101170208804) (lf 4764803079)) (node (lf 352291) (lf 8855446040869469945872) (lf 352291) (lf 352291)) (node (lf 1495254456089477132) (lf 1080963973643763766) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 8255332435) (lf 909835982755938374) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 909818389160558630) (lf 9731956875)) (node (lf 1351104630041640972) (lf 8043708241229526974488) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1549304248956297240) (lf 666607518017028104) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2072701) (lf 6051198663690790535176) (lf 2072701) (lf 2072701))) (node (node (lf 99516071190661) (lf 138551552344108) (lf 1044936275599589432) (lf 99516071190661)) (node (lf 31339772796967) (lf 9298275991627431346204) (lf 31339772796967) (lf 31339772796967)) (node (lf 942187) (lf 1004396185324437524) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 6125057699778824273932) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 1117005970372755534) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138550948823196) (lf 1008906378532012076) (lf 138550948823196) (lf 138550948823196)) (node (lf 7449960491) (lf 122606687518758) (lf 7449960491) (lf 7449960491)) (node (lf 3473719) (lf 945832895347048460) (lf 3473719) (lf 3473719)))) (node (node (node (lf 22541666230281) (lf 3408241) (lf 828752495953510436) (lf 22541666230281)) (node (lf 125355399856260) (lf 810731499300388888) (lf 125355399856260) (lf 125355399856260)) (node (lf 16174932113) (lf 1080981565829988416) (lf 16174932113) (lf 16174932113)) (node (lf 13724936103172250566708) (lf 1044946171204460618) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1224996691971784716) (lf 981891931351760920) (lf 8560118005998136262698) (lf 1224996691971784716)) (node (lf 16174669969) (lf 9298275989428408090648) (lf 16174669969) (lf 16174669969)) (node (lf 9224371956933029675210) (lf 891817738707189768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980484317) (lf 6272640657369000624136) (lf 16980484317) (lf 16980484317))) (node (node (lf 12282159251) (lf 1116999921649516590) (lf 8560280143281303289912) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 963869282075574312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 1044957719029415956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424531) (lf 747674508521160716) (lf 3424531) (lf 3424531))) (node (node (lf 10805813389) (lf 1080987066810892384) (lf 10805813389) (lf 10805813389)) (node (lf 565315) (lf 1117010363385823276) (lf 565315) (lf 565315)) (node (lf 8389501035) (lf 97862910771250) (lf 8389501035) (lf 8389501035)) (node (lf 3178821) (lf 738671710534139924) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 747678909788897300) (lf 286725)) (node (lf 14832345237) (lf 1117024662070427760) (lf 14832345237) (lf 14832345237)) (node (lf 1663171) (lf 1080987063388209196) (lf 1663171) (lf 1663171)) (node (lf 8389500973) (lf 1004418177570586674) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731907719) (lf 3178869) (lf 8117396144929766834212) (lf 9731907719)) (node (lf 56628540153895) (lf 1008889885857480728) (lf 56628540153895) (lf 56628540153895)) (node (lf 131956429406352) (lf 1117012562409111616) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130803) (lf 111058459811914) (lf 16712130803) (lf 16712130803))) (node (node (lf 88520417976457) (lf 1116999920173121560) (lf 8707755008982864412714) (lf 88520417976457)) (node (lf 16107552912) (lf 85766202261532) (lf 16107552912) (lf 16107552912)) (node (lf 1810525) (lf 945860934235734024) (lf 1810525) (lf 1810525)) (node (lf 1007679) (lf 8707610875103090622472) (lf 1007679) (lf 1007679))) (node (node (lf 7896026202252887867526) (lf 963869287243235380) (lf 909835981346619460) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 100059853537320) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258149) (lf 860278799299035172) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 8707610877302113878028) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3539279) (lf 8560117993903508357140) (lf 1204363)) (node (lf 1564827) (lf 79167790317584) (lf 1564827) (lf 1564827)) (node (lf 1908873) (lf 7896026217641687826484) (lf 1908873) (lf 1908873)) (node (lf 16175194343) (lf 122607895248952) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3473789) (lf 8560199067492894195748) (lf 11476787339)) (node (lf 57727112241161) (lf 783709902341521432) (lf 57727112241161) (lf 57727112241161)) (node (lf 14765670548) (lf 8855419057754612645974) (lf 14765670548) (lf 14765670548)) (node (lf 70926621024345) (lf 12818743384) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10403094675) (lf 1080971123422527516) (lf 828760195756130354) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 1008892084880769052) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 139103053766813) (lf 860278797688422412) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 8560117987306438590472) (lf 1958079) (lf 1958079))) (node (node (lf 101715094462601) (lf 1116999922186387510) (lf 1062977062656868420) (lf 101715094462601)) (node (lf 66524816023577) (lf 1117005965339246632) (lf 66524816023577) (lf 66524816023577)) (node (lf 7986798663) (lf 122606553071652) (lf 7986798663) (lf 7986798663)) (node (lf 3260709) (lf 7305739392490930634764) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 6272640672762163413028) (lf 9463472261)) (node (lf 6509830161) (lf 819734301314039824) (lf 6509830161) (lf 6509830161)) (node (lf 7315480645) (lf 8855401024664405458996) (lf 7315480645) (lf 7315480645)) (node (lf 16175177961) (lf 120952655151172) (lf 16175177961) (lf 16175177961))) (node (node (lf 702640716170477700) (lf 878300893047848976) (lf 8560054953404329705510) (lf 702640716170477700)) (node (lf 129205167055019) (lf 9297978751853001097240) (lf 129205167055019) (lf 129205167055019)) (node (lf 999917328870719638) (lf 9298276037806919712880) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 6051162634893771505672) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836931262867980292) (lf 10939269164) (lf 1062947375842787378) (lf 10182836931262867980292)) (node (lf 101716973740197) (lf 8265069172313467502620) (lf 101716973740197) (lf 101716973740197)) (node (lf 12987084341976450695256) (lf 1044940126306500620) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249018097) (lf 1044909888126124040) (lf 17249018097) (lf 17249018097))) (node (node (lf 3959644179) (lf 131954482479168) (lf 1062960570519355466) (lf 3959644179)) (node (lf 16845856947) (lf 1008901980485435436) (lf 16845856947) (lf 16845856947)) (node (lf 136905372803303) (lf 122606687125542) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457325) (lf 7453376395475658784780) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 8560054952304818077732) (lf 11208302727)) (node (lf 1466531) (lf 702645107706527768) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339913230) (lf 9150593966940080570422) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 1062958376529264710) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 107212584615960) (lf 1044926379995103270) (lf 13892706443)) (node (lf 25841409253391) (lf 8855401009271242670104) (lf 25841409253391) (lf 25841409253391)) (node (lf 104575551798932480008470554) (lf 1004393985495842824) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020102025499227619436) (lf 666607519426314248) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12147925125) (lf 837765199141748782) (lf 8707755016679445807160) (lf 12147925125)) (node (lf 101717107957911) (lf 113254932512808) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876163) (lf 122605479165972) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 7305649320498383061004) (lf 3227913) (lf 3227913))) (node (node (lf 10478164982626875818004) (lf 1008923977362178134) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516155) (lf 117653516058668) (lf 516155) (lf 516155)) (node (lf 15906726091) (lf 891817740988891178) (lf 15906726091) (lf 15906726091)) (node (lf 3473723) (lf 8707854071681992327180) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 8707628896098669903892) (lf 155659)) (node (lf 270351) (lf 684626310882066448) (lf 270351) (lf 270351)) (node (lf 56630687948871) (lf 1135039055815114796) (lf 56630687948871) (lf 56630687948871)) (node (lf 1135039063399416036) (lf 1044957721042681906) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 684626317392527492) (lf 3342709) (lf 891802890871013412) (lf 684626317392527492)) (node (lf 100617059360903) (lf 783709901133545496) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668972421186) (lf 1135030259721961536) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880279) (lf 1004423677276291154) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805715085) (lf 89620667007004) (lf 8707854088174666743850) (lf 10805715085)) (node (lf 30240126951443) (lf 1008892084880736284) (lf 30240126951443) (lf 30240126951443)) (node (lf 8389369947) (lf 122604674023432) (lf 8389369947) (lf 8389369947)) (node (lf 2105591) (lf 765686709349597192) (lf 2105591) (lf 2105591))) (node (node (lf 48929945346057) (lf 1008905283517022260) (lf 945866977925742660) (lf 48929945346057)) (node (lf 66524816023607) (lf 1135007169977434152) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564549) (lf 860285396368900132) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 7453250294686092181516) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 81369766592532) (lf 7158066364012550996100)) (node (lf 1826967) (lf 1008885487810969616) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 9150422829054728552500) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 1062972119954849848) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3383707) (lf 1044925280483475492) (lf 13624500363)) (node (lf 57728185999369) (lf 6715425574329711493144) (lf 57728185999369) (lf 57728185999369)) (node (lf 1761367) (lf 9298167937122211463254) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 1062972122370768988) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161207443) (lf 4496654376) (lf 97862441009202) (lf 14161207443)) (node (lf 31339638579221) (lf 810733699129049116) (lf 31339638579221) (lf 31339638579221)) (node (lf 16980353181) (lf 1004403881369075724) (lf 16980353181) (lf 16980353181)) (node (lf 8658067569) (lf 74772696825864) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715631349897) (lf 1008913531397734458) (lf 909835984165224518) (lf 101715631349897)) (node (lf 136901614297241) (lf 1117010363385823272) (lf 136901614297241) (lf 136901614297241)) (node (lf 15638257863) (lf 1062954526426628132) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 8117396131735627300876) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 7453232293481722200100) (lf 11074117765)) (node (lf 15100813469) (lf 1116971880478670864) (lf 15100813469) (lf 15100813469)) (node (lf 7315480589) (lf 9150566944242804670516) (lf 7315480589) (lf 7315480589)) (node (lf 17248952553) (lf 127558314950724) (lf 17248952553) (lf 17248952553))) (node (node (lf 85771571798148) (lf 927831143100301328) (lf 801731999043043366) (lf 85771571798148)) (node (lf 1053937981793255562) (lf 963853888912883736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526963769431) (lf 122607492390962) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599003) (lf 6789032397843495747592) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876947) (lf 117658683621420) (lf 1044932977870307378) (lf 10268876947)) (node (lf 99517816152213) (lf 8265123215508996046876) (lf 99517816152213) (lf 99517816152213)) (node (lf 12987084341976450662432) (lf 1062972117002059788) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3162371) (lf 6272559594774731063308) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 138551552344128) (lf 129750157590616) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 963869282075574316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16712016101) (lf 122606687289382) (lf 16712016101) (lf 16712016101)) (node (lf 3506479) (lf 7748542315054057996300) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3260777) (lf 801730898189238308) (lf 11208417415)) (node (lf 29139809902597) (lf 8043483061248158040088) (lf 29139809902597) (lf 29139809902597)) (node (lf 16040714439) (lf 8855419042361449857082) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867123) (lf 122608835002438) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7600842263877932630150) (lf 810731500307120152) (lf 1062940779310055462) (lf 7600842263877932630150)) (node (lf 11142328850567594819598) (lf 9150566928849641881624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003542139091) (lf 1004400582565707784) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025498824900700) (lf 6789140484234552836104) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5838675991) (lf 963865988708352046) (lf 8560199078488010473528) (lf 5838675991)) (node (lf 135802102669463) (lf 131948911886376) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892547) (lf 1004413777510744084) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 8117306059743079727116) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 1117010368419266646) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 138546787123244) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 1004423674591936554) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 6125057704176870785044) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 8117369114535909539860) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 7895891089861657165840) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 1008901980485582894) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 138554371817700) (lf 105015306780722) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5033271307) (lf 3449251) (lf 990882084149559332) (lf 5033271307)) (node (lf 1035923583015338118) (lf 83567179038744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 8265105228598277226574) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 1062972121699680338) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 878301993364799516) (lf 1062942978333311018) (lf 1204243)) (node (lf 100617462112403) (lf 783712100156801052) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510321693) (lf 1044957718224109576) (lf 6510321693) (lf 6510321693)) (node (lf 2056439) (lf 6789203534629336137736) (lf 2056439) (lf 2056439))) (node (node (lf 48930482233353) (lf 1116999922052169780) (lf 1062960569982206020) (lf 48930482233353)) (node (lf 35737953542185) (lf 117653516058664) (lf 35737953542185) (lf 35737953542185)) (node (lf 15638241445) (lf 105014366863396) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 765688910251900940) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 8707773011286746021908) (lf 2483101701)) (node (lf 2214830105) (lf 79169132527632) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 1008905279020466228) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 108858027065412) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740957921293) (lf 734170311808974864) (lf 990882085760368676) (lf 24740957921293)) (node (lf 32438747504683) (lf 8043591147639215128600) (lf 32438747504683) (lf 32438747504683)) (node (lf 47834326425623) (lf 8855446081551400173658) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315186360) (lf 1062977062656868447) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7748434236364146507923) (lf 13086752808) (lf 97864320057394) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 819740898383806492) (lf 64324987412501) (lf 64324987412501)) (node (lf 778331) (lf 1004411577950584844) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 8117477194329896861704) (lf 8658034785) (lf 8658034785))) (node (node (lf 828746454143238280) (lf 113262784528448) (lf 8707809069770579001418) (lf 828746454143238280)) (node (lf 1116994424628740248) (lf 1117012562409111592) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16577781959) (lf 860280998456541222) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 891789696731480076) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 747687705881919524) (lf 1006706695)) (node (lf 1008894837687255184) (lf 8265105194513416765456) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 7315628045) (lf 9150666023434607001652) (lf 7315628045) (lf 7315628045)) (node (lf 7852679251) (lf 7785406532) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723147) (lf 981891930814890000) (lf 828753596807315494) (lf 5301723147)) (node (lf 59926403964965) (lf 1116976278525181976) (lf 59926403964965) (lf 59926403964965)) (node (lf 1549304248956297302) (lf 12818743391) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846250203) (lf 8117197971152999383048) (lf 16846250203) (lf 16846250203))) (node (node (lf 86321931657349) (lf 131952334995500) (lf 945857082321043512) (lf 86321931657349)) (node (lf 12148056213) (lf 9298167905236374257692) (lf 12148056213) (lf 12148056213)) (node (lf 942181) (lf 1004392886789505044) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 666609716570521612) (lf 3260675) (lf 3260675))) (node (node (lf 12550627467) (lf 1008919579315667022) (lf 12550627467) (lf 12550627467)) (node (lf 16980025501) (lf 1135006070465789996) (lf 16980025501) (lf 16980025501)) (node (lf 7449976939) (lf 1062954526560845862) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 8707773006888699510796) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3211631) (lf 8560090981101837107236) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 9297861658262689251352) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695889) (lf 1117005965339246656) (lf 1695889) (lf 1695889)) (node (lf 13724936103172250681396) (lf 122609103208522) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10035172900632860393480) (lf 927848735823216664) (lf 801734199945347114) (lf 10035172900632860393480)) (node (lf 11745419407) (lf 9298167903037351002136) (lf 11745419407) (lf 11745419407)) (node (lf 138003407855819) (lf 105012487815176) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653533) (lf 8560027915313891016712) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10268893319) (lf 1008901984982138926) (lf 1044936275599753272) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 1116988373152940072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925283) (lf 122605479329812) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 6272640659568023879692) (lf 3457297) (lf 3457297))) (node (node (lf 14832345243) (lf 1080983770423492698) (lf 14832345243) (lf 14832345243)) (node (lf 11806492703664705568800) (lf 1117005965339246636) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941613) (lf 1004403883919212594) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 738671708655091732) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 828743699860488212) (lf 1138823)) (node (lf 1564833) (lf 702640709391581200) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 9150548926545760272430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 1004411580903374904) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3219847) (lf 7748524313849688014884) (lf 9597722763)) (node (lf 22542605918217) (lf 1008889885857513496) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 8855446074954330406990) (lf 14698569875) (lf 14698569875)) (node (lf 70926621122649) (lf 127550328922200) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5570256915) (lf 963877533110681628) (lf 7748461271151486107698) (lf 5570256915)) (node (lf 133603213631667) (lf 85766202294300) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103322218715) (lf 122604674252808) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 801715508247674888) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252200188107210772) (lf 981891933365026870) (lf 120952453791812) (lf 84628054252200188107210772)) (node (lf 66524279119913) (lf 136347495432232) (lf 66524279119913) (lf 66524279119913)) (node (lf 7449944167) (lf 1004411579561197604) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 7748434228663000907788) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 990873289667346452) (lf 4630618117)) (node (lf 2214797329) (lf 1116971880478507024) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 8265069185507607035956) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723048) (lf 115455096930372) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 80999653353768227677749252) (lf 89619861700624) (lf 6567806593440074252326) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 9297969744653746339864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118211661586583) (lf 9298239996915272777818) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200363192) (lf 129755190820972) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 29139004497941) (lf 136350381572136) (lf 8707773027779420438578) (lf 29139004497941)) (node (lf 64324987297813) (lf 1008892084880932892) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827035) (lf 76972190007308) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 1062924286098604040) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946378259) (lf 123151745286179) (lf 1062960569982320714) (lf 1946378259)) (node (lf 11585104751532957909018) (lf 1135030259721961512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66528037642281) (lf 860288695038050342) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244331) (lf 990868890010025996) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 7305676355290286866468) (lf 2617368583)) (node (lf 417827) (lf 9150593946049359642640) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 1116992771199598646) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 1004413780866187334) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956871) (lf 1116999919636250640) (lf 91265371242534) (lf 9731956871)) (node (lf 1351139264859291684) (lf 8265069170114444247064) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1794139) (lf 1004384089891045384) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 6567707497755597504520) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268876933) (lf 810743601377476654) (lf 1062950674377506872) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 95660598984744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106994141370981130044981282) (lf 1004400583371014164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 6272631652368769122316) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 1135020366734786638) (lf 1286173) (lf 1286173)) (node (lf 16912957596) (lf 1080963973643681836) (lf 16912957596) (lf 16912957596)) (node (lf 8255266859) (lf 860285396771553322) (lf 8255266859) (lf 8255266859)) (node (lf 3506487) (lf 990868890010189836) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 7305739405685070168100) (lf 9739988966106397196292)) (node (lf 1026919682161262724) (lf 819738698689347608) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1974497) (lf 1117010363385823296) (lf 1974497) (lf 1974497)) (node (lf 2023543) (lf 1044957722653294666) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784712) (lf 1008895936929988632) (lf 8707691958588081111082) (lf 1224996691971784712)) (node (lf 1425552) (lf 85764860084252) (lf 1425552) (lf 1425552)) (node (lf 8191345281055680184474) (lf 1004411577682149384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606910172) (lf 6789149491433807593480) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429642899) (lf 1135002774548742190) (lf 8707854095871248138296) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 1008905279020367912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 1062930883168428052) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 7305658327697637818380) (lf 3178773) (lf 3178773))) (node (node (lf 121506840682637) (lf 1080987068958376032) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 1135024762163740716) (lf 581699) (lf 581699)) (node (lf 7315742765) (lf 122607492431922) (lf 7315742765) (lf 7315742765)) (node (lf 3195205) (lf 6272640663966070390804) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 6567806583544469602324) (lf 548869)) (node (lf 14832345229) (lf 1135039058432458864) (lf 14832345229) (lf 14832345229)) (node (lf 1728707) (lf 1117015860944044076) (lf 1728707) (lf 1728707)) (node (lf 110016824881924623630630956) (lf 122607492595762) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10268778631) (lf 3195253) (lf 8560118002699601379364) (lf 10268778631)) (node (lf 88859811120685952419553314) (lf 1080947480969150488) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728595) (lf 1135026961187029056) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 122609103437898) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 1135014318682636312) (lf 8707773023381373927466) (lf 9731940489)) (node (lf 1966224) (lf 927827290380107804) (lf 1966224) (lf 1966224)) (node (lf 6510321755) (lf 945830694914506760) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 6789167505832317108232) (lf 974959) (lf 974959))) (node (node (lf 1253401) (lf 963869282075697204) (lf 945864778902454340) (lf 1253401)) (node (lf 66524279136309) (lf 1008906378532012072) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852630117) (lf 1004393987374891044) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 6789167508031340363788) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335435) (lf 3162451) (lf 8707691946493453205524) (lf 1335435)) (node (lf 1826971) (lf 819734300642836496) (lf 1826971) (lf 1826971)) (node (lf 15570878600) (lf 8264961099116549947444) (lf 15570878600) (lf 15570878600)) (node (lf 16175194319) (lf 1004423675531460664) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 3506557) (lf 8707773020082839044132) (lf 13624270987)) (node (lf 31338833158153) (lf 7895990173451506008088) (lf 31338833158153) (lf 31338833158153)) (node (lf 1720468) (lf 9150566962934502342742) (lf 1720468) (lf 1720468)) (node (lf 66527500640313) (lf 14966227032) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 1116999920441557020) (lf 891810587452407858) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 1080949679992438812) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980386013) (lf 1004393985764278284) (lf 16980386013) (lf 16980386013)) (node (lf 9445859000902036996286) (lf 8707691939896383438856) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88520954912905) (lf 1135014320695902262) (lf 127551134302276) (lf 88520954912905)) (node (lf 66524279021593) (lf 1135020364117164072) (lf 66524279021593) (lf 66524279021593)) (node (lf 6912794663) (lf 1004423674189283364) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 7453313345080875483148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 6567788577942053109796) (lf 10000343173)) (node (lf 6510092321) (lf 9150404794865009737744) (lf 6510092321) (lf 6510092321)) (node (lf 5033730061) (lf 9150548929844295155764) (lf 5033730061) (lf 5033730061)) (node (lf 16175177961) (lf 122610311200836) (lf 16175177961) (lf 16175177961))) (node (node (lf 79174300680324) (lf 878301992559493136) (lf 8707628905994274553894) (lf 79174300680324)) (node (lf 129204361715851) (lf 837753097870065688) (lf 129204361715851) (lf 129204361715851)) (node (lf 1108007568553951382) (lf 122604673818632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 6124949611188743929864) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182836931263069331460) (lf 13086752812) (lf 97864320221234) (lf 10182836931263069331460)) (node (lf 101716973740181) (lf 9150512887853136592924) (lf 101716973740181) (lf 101716973740181)) (node (lf 12986944728738600517664) (lf 1044912086343999500) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249018081) (lf 1062924286635638792) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107389979) (lf 136350381572160) (lf 1062964968565866578) (lf 6107389979)) (node (lf 12550758555) (lf 819754091852234796) (lf 12550758555) (lf 12550758555)) (node (lf 16712016103) (lf 1004411579695415334) (lf 16712016103) (lf 16712016103)) (node (lf 3506477) (lf 7748524300655548481548) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 8707628904894762926116) (lf 13355786375)) (node (lf 1351717) (lf 6641530511643681980440) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 1008908577555349562) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 1062958370959122502) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 783715955561054232) (lf 1062940778773020710) (lf 11745222791)) (node (lf 61026049810471) (lf 9150548914451132366872) (lf 61026049810471) (lf 61026049810471)) (node (lf 104576584825608357357961242) (lf 860280996443275272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619420) (lf 6125057697579801018376) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6641530511650192507012) (lf 95668450885678) (lf 7748542339243313807416) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 117653515894824) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876131) (lf 891794096455729172) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 7453223273088327909388) (lf 3293449) (lf 3293449))) (node (node (lf 10478164982626875817996) (lf 1080981571400237142) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 516151) (lf 123151745286188) (lf 516151) (lf 516151)) (node (lf 15906726059) (lf 1004411579963850794) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 8707908114877520871436) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 765693308298412052) (lf 286739)) (node (lf 221207) (lf 684626311150501904) (lf 221207) (lf 221207)) (node (lf 12027736550504854511682) (lf 1135043453861691436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1135039063399416036) (lf 1062954527366152242) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1138699) (lf 3252619) (lf 909817289648930852) (lf 1138699)) (node (lf 127005875364007) (lf 810731499300421656) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470404365078690807826) (lf 1117024657037197376) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880247) (lf 1044950569250971730) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187981) (lf 85766403620892) (lf 990885384295252010) (lf 1187981)) (node (lf 92487031301390908245950482) (lf 1080949679992406044) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241869853) (lf 990896930509520904) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 8117333079141820743688) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 1008905279020490804) (lf 111056580591684) (lf 31337759285257)) (node (lf 31339772715033) (lf 1008908577555300392) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852564517) (lf 1004400584444756004) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 765688908372852748) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3293523) (lf 1062930883168206868) (lf 1089541)) (node (lf 1564815) (lf 1080943082922639376) (lf 1564815) (lf 1564815)) (node (lf 50033081278475) (lf 927840484519837748) (lf 50033081278475) (lf 50033081278475)) (node (lf 8855513644349823500462) (lf 105015709433912) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 1062939679261392932) (lf 7453250302387237781643)) (node (lf 10920940896786378440740) (lf 810731500105793560) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48934106587207) (lf 9150666042126304673878) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456441) (lf 120954064461916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013756563) (lf 98966985670696) (lf 990889780730953778) (lf 12013756563)) (node (lf 64325255864371) (lf 7896017197248293535772) (lf 64325255864371) (lf 64325255864371)) (node (lf 1135030266232520860) (lf 76972189843468) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 1044909887320522760) (lf 8658067553) (lf 8658067553))) (node (node (lf 6789122479188201341064) (lf 1080966176089964602) (lf 990900777458040902) (lf 6789122479188201341064)) (node (lf 136901614280857) (lf 1135024762163740712) (lf 136901614280857) (lf 136901614280857)) (node (lf 15638257831) (lf 1062972118612672548) (lf 15638257831) (lf 15638257831)) (node (lf 3227943) (lf 8560117989505461846028) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 747687704002871332) (lf 11074183301)) (node (lf 10805780625) (lf 7896134284241535614992) (lf 10805780625) (lf 10805780625)) (node (lf 7315628101) (lf 8855446060660679245876) (lf 7315628101) (lf 7315628101)) (node (lf 1974505) (lf 129749620613188) (lf 1974505) (lf 1974505))) (node (node (lf 1171471) (lf 927848735286345744) (lf 8707664934791293583398) (lf 1171471)) (node (lf 1053944578863022218) (lf 981868287690801176) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53332287348761) (lf 122609103093823) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980598971) (lf 630578719186059272) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516339626131) (lf 119857706909740) (lf 1062947376379822130) (lf 99516339626131)) (node (lf 12416622757) (lf 9298140883638609985564) (lf 12416622757) (lf 12416622757)) (node (lf 15101304993) (lf 105012756643852) (lf 15101304993) (lf 15101304993)) (node (lf 3187075) (lf 6789068428839538032652) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 963883583041880142) (lf 8707908158857985982556) (lf 14698127515)) (node (lf 12550840477) (lf 1008905279020367916) (lf 12550840477) (lf 12550840477)) (node (lf 16712081641) (lf 990896932522786854) (lf 16712081641) (lf 16712081641)) (node (lf 3162419) (lf 909804096448970764) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 7305712384087305895972) (lf 13355901063)) (node (lf 88255274414894044227608610) (lf 8264843990133075312664) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8781650092016033906830) (lf 8855446063959214129210) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306159669) (lf 945866978798223434) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1187857) (lf 878301993096364056) (lf 6789203553321033809962) (lf 1187857)) (node (lf 11745452199) (lf 9298140881439586730008) (lf 11745452199) (lf 11745452199)) (node (lf 121510733439131) (lf 860288693024784392) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180253) (lf 738665110243147784) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3691175955) (lf 963877534318641198) (lf 8707773031077955321912) (lf 3691175955)) (node (lf 100617327796375) (lf 136347495268392) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 945837291984273428) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 8560027917512914272268) (lf 3293453) (lf 3293453))) (node (node (lf 10537361557) (lf 1135024766928781398) (lf 10537361557) (lf 10537361557)) (node (lf 1564847) (lf 981897974504865836) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 1062972119015325738) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 6272631656766815633428) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 8560090972305744085012) (lf 1204357)) (node (lf 1319067) (lf 8264825971336519286800) (lf 1319067) (lf 1319067)) (node (lf 14430101703) (lf 1116988373153087534) (lf 14430101703) (lf 14430101703)) (node (lf 138554573168868) (lf 97864320278578) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 2885804043) (lf 3506553) (lf 1044925280483311652) (lf 2885804043)) (node (lf 1035927981061849222) (lf 927825091356885016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16309215443) (lf 9150548944137946316878) (lf 16309215443) (lf 16309215443)) (node (lf 9150697582724241866934) (lf 122609640308818) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 89620667170844) (lf 828760192534904882) (lf 3422724115)) (node (lf 133602945179827) (lf 810733698323677212) (lf 133602945179827) (lf 133602945179827)) (node (lf 68725987057693) (lf 1062954524547579912) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 801715505026449416) (lf 2056431) (lf 2056431))) (node (node (lf 48932092911641) (lf 878304194132918326) (lf 111058459639876) (lf 48932092911641)) (node (lf 35737953542169) (lf 119852807749672) (lf 35737953542169) (lf 35737953542169)) (node (lf 15906676901) (lf 90166329376804) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 6789203536828359393292) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 909808496374530068) (lf 4630585349)) (node (lf 2214830097) (lf 963849490866208784) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 1080962874132135988) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323242088) (lf 122608834625604) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1946296333) (lf 878285499884830736) (lf 8707908128071660404772) (lf 1946296333)) (node (lf 58827026571307) (lf 8264952076524132401176) (lf 58827026571307) (lf 58827026571307)) (node (lf 103367511432038939215151126) (lf 9150593986731289870426) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200477880) (lf 1062977070374420584) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1220629) (lf 117660831105064) (lf 7453376416366379712562) (lf 1220629)) (node (lf 31339638464533) (lf 9150404801462079504412) (lf 31339638464533) (lf 31339638464533)) (node (lf 778327) (lf 1004413776973873164) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 8707773004689676255240) (lf 8658034753) (lf 8658034753))) (node (node (lf 828750302635278472) (lf 117660831105088) (lf 945866980207509578) (lf 828750302635278472)) (node (lf 136351858475160) (lf 1135026961187029032) (lf 136351858475160) (lf 136351858475160)) (node (lf 16577781927) (lf 1004396186532397094) (lf 16577781927) (lf 16577781927)) (node (lf 3457321) (lf 909804095509397516) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 6567806592340562624548) (lf 1543577607)) (node (lf 303139) (lf 9150548910053085855760) (lf 303139) (lf 303139)) (node (lf 1495254454881517580) (lf 9298276004821570879540) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 7852679219) (lf 14966227012) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723143) (lf 1008895936393117712) (lf 8560118003799113007142) (lf 5301723143)) (node (lf 59926403964941) (lf 1134990677303099416) (lf 59926403964941) (lf 59926403964941)) (node (lf 1549291054346977304) (lf 630578720997998600) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16846250171) (lf 8559919828922833928200) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516339658901) (lf 131954482479148) (lf 101160975892536) (lf 99516339658901)) (node (lf 828761849185206420) (lf 9150666010240467468316) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 876647) (lf 860278798225293332) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 8707529812508821061644) (lf 3285391) (lf 3285391))) (node (node (lf 14698111115) (lf 1080977171206242382) (lf 14698111115) (lf 14698111115)) (node (lf 12483723420) (lf 100059853537324) (lf 12483723420) (lf 12483723420)) (node (lf 7315742795) (lf 1062972118746890278) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 909804098328018956) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 8707664933691781955620) (lf 13745036271621)) (node (lf 98967120789636) (lf 83565836828696) (lf 98967120789636) (lf 98967120789636)) (node (lf 16175079631) (lf 1135020364117164096) (lf 16175079631) (lf 16175079631)) (node (lf 13724918087124272316468) (lf 990902975072010314) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10035172900632860393480) (lf 963859940656201752) (lf 828755794488393770) (lf 10035172900632860393480)) (node (lf 16040452263) (lf 9150666008041444212760) (lf 16040452263) (lf 16040452263)) (node (lf 120410684874907) (lf 74773166587912) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050861) (lf 8707601867903835865096) (lf 17249050861) (lf 17249050861))) (node (node (lf 12282175639) (lf 1008913530592428078) (lf 1062950674377670712) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 819754091852234792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990851) (lf 1004423673115541524) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 6567788564747913576460) (lf 3490065) (lf 3490065))) (node (node (lf 88521223348365) (lf 1117012567442522202) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441222253865320480) (lf 1008923970718318636) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 68727060930667) (lf 97861098790962) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 8560027921910960783380) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 7453313349478921994260) (lf 1204359)) (node (lf 1826977) (lf 702640709660016656) (lf 1826977) (lf 1826977)) (node (lf 1908935) (lf 9150593962542034059310) (lf 1908935) (lf 1908935)) (node (lf 7449731119) (lf 1004413779926663224) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3375485) (lf 891802892078989348) (lf 10403029131)) (node (lf 57727112241189) (lf 1080947480969183256) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206034056095482002) (lf 9150593980134220103758) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 127558314950744) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570453523) (lf 981891931620196380) (lf 828760193877082162) (lf 5570453523)) (node (lf 6863008549520194945170) (lf 927827290380140572) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709890977949) (lf 666609717040283660) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 828737102790721544) (lf 2023647) (lf 2023647))) (node (node (lf 84628054252200188107210760) (lf 1008906383028650038) (lf 129749620555844) (lf 84628054252200188107210760)) (node (lf 66524279119897) (lf 138546787123240) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047274567) (lf 909832139095752740) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 8707664920497642422284) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3293529) (lf 8707908119275567382548) (lf 2483200005)) (node (lf 4362346521) (lf 1134986279256424464) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173196812426) (lf 9150512901047276126260) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200706664) (lf 122609640030276) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 86321394720907) (lf 107212047745040) (lf 6789167522324991524902) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 819738699360550936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804116164759) (lf 9150666047623862812768) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 129750157590623) (lf 2056315) (lf 2056315))) (node (node (lf 10182728842672787832836) (lf 136347495456808) (lf 909824989048946738) (lf 10182728842672787832836)) (node (lf 11363446580124630417428) (lf 1080949679992602652) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1827031) (lf 122604942458892) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 74774576037896) (lf 17249050873) (lf 17249050873))) (node (node (lf 1946378251) (lf 123156241842240) (lf 8560280153176907939914) (lf 1946378251)) (node (lf 11585104751532957843482) (lf 1117024657037197352) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13282196226605860044900) (lf 1004403883113906214) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309867) (lf 1044912086343778316) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 7748398213060121411620) (lf 4765048839)) (node (lf 1351843) (lf 9298167898639304491024) (lf 1351843) (lf 1351843)) (node (lf 43435743043599) (lf 1135007169977516086) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 1004418178912763974) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 1134996725959720976) (lf 1044926379994939430) (lf 11745239183)) (node (lf 1351139264859291660) (lf 9150512885654113337368) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 51133398278219) (lf 860277697908342792) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558125) (lf 6789068426640514777096) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12147957909) (lf 878300895061114926) (lf 101162854940728) (lf 12147957909)) (node (lf 93696104730989123407757334) (lf 98959536521256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892581) (lf 828743701672427540) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 6567779557548658819084) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 1135020368882270286) (lf 18143888187405) (lf 18143888187405)) (node (lf 16912908444) (lf 1116992771199516716) (lf 16912908444) (lf 16912908444)) (node (lf 7181262891) (lf 1004403883382341674) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 1044912086343942156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 7453313358275015016484) (lf 9740061023700435124228)) (node (lf 1026919682161262724) (lf 83567179005976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1843345) (lf 1135024762163740736) (lf 1843345) (lf 1843345)) (node (lf 8121147479) (lf 1062960569982378058) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971768328) (lf 1008913529116033048) (lf 828755797709619242) (lf 1224996691971768328)) (node (lf 1966254) (lf 783712100156768284) (lf 1966254) (lf 1966254)) (node (lf 9224371956933029675162) (lf 909832137216704520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 747672309497905160) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 98966985769012) (lf 8707908139066776682552) (lf 12282159239)) (node (lf 1515577) (lf 1080962874132037672) (lf 1515577) (lf 1515577)) (node (lf 7315726437) (lf 1062972117538930708) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 7453232280287582666764) (lf 3195157) (lf 3195157))) (node (node (lf 14832378013) (lf 1117015860944044067) (lf 14832378013) (lf 14832378013)) (node (lf 614467) (lf 1008926169741606956) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 891817741525762098) (lf 8389533805) (lf 8389533805)) (node (lf 3260741) (lf 6789149498030877360148) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p34458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x474c2a5925d8fea216642d8858a4b31654927c04d04f549361f3838923a5492e1f382830c3a0bb4109835ea4871b1c0e383bca47f0fac36b92298c461c9a907c53b0a5215428f3c53d07d61b64393486b84fa013c25548058b8e1aca3d5c66902660c8a3b1c335022e05123adc58504e51d4e2d3805f08291d3e8ec861380fe053e3d0810d913a1d8a082c57d029e45d42ca908322ae095c021874f020a043413a4105829e45d42ca90830b2645dc8ab874f0c26114c7d585670aca15847118e2505aa48fc914924f21f2435416683c7053a0bc47908045020a4974083823323e602323a7c7a70eb620040a7917522ae0fec2ca90830086490a086c14f22ea455c2ca859322ee114c7d5908322f2159c2b2856306520cf41999021223e049c02582010646059c0bb924b005a0314041810d036d184e0a7917522ae1654841804304ae45e42c991770afa159c2b091d904e60b5491f924c829f15f42b3856322f2053c790920f100a45a41ff92692106095c155861321aa168402c915724de1d3c3d5828b06b21d4c1398329067a0ccc81091e7223d1d4e3d087530ec621ac92c526d821e031a914c5670ac20b5491f922921f1184e0a78f2124d2420c1558257241e45e42be85670ac6455c309926d04e60ca419e83332042447c093832506460f040c190f904e23eac025820102ce06dc12780cca4db053c7909157241e20148b483ff0afa49c2309c14f1e42455c2dd92690b32483c402916907fe15f42b2855f24da01c420e846d08e6184c938c7a70eb620042044613829e3c8493490830556095c90791790afa159c2b185611c4638941398329067a0ccc3099021223e1bc437b812706460dc4393526f8ff61022936c14f0b76109a92cc2590b420a9402c828900fe49642e0526b81de0c02934c14f1e42455c907880522d2165c22291768d7b1b3c39346b98d7a1c3435c5249840e032a907c03722ad201690785650ac220141fe916308ce10f2922c7410df9201640291568f0f20cc4568786900b483c0a78f2124861fec3a788050aca1584924843ca41f053c790857d01463eac018915707f610240a78f2101463eac01880ad21f249142be88010eb61e9c90791770b2e420c920c2ab23b1483e8ab80a324b5053e907917722ae053c9208fab08a245cc933c64b24c71bec30b5241802a028c0839169019a110c1039172a41f053c9259156829f45e4907814f2106498c9209156a49f159c2b082d5249d499612b803b05b209d2931c5670aca0cf41999021223e011c093802ca48349043d3875b1002053c841804307f6490a920c14f2106010c12b920f0afa09cc13a924121f20b4c7d59251808a49420a7c59722ee455c0a7925aa4c30444183414fa41e159c2b28049005a04240618277011a053c8f99255849206ca927c2cf21f1483e2b38013249e49548ab8041241e408292ad24f210600ec92a8faaa4bf030c0f681f7046549760318061002604141e38232a4a7114c8bb524fa49e455c92990830b2e45dc92a925b88a63eaa92cc2e324af03bc3188300a4ab018c03080131c46389492a410583f604140615255820e030c0fd81f10465494e03290d504b2018c030801f002645e42be85670ac6388c712829f04e60ca419e83332042447c19283c1078643e41198271034e07e40928faaa49b0ccc92690f8a49f019c8b1924f22ad494608380c6a49f1e9c3ad880107fa490e2be84088f73490c3dc524d859e0f0488f52418ace157c14f9240a4971114229916901463eaa924c45d08ce458c2cf805b08251d5e3ab88890cf1491e34a818306f1491616b82d322ee165c841524391361fea920d0d505de0a5291fc2d505b243e40508faa84e300f412d82d30b2209c291ec1a7034208ca91dc58f067a09d291cc6950306131a44bc7a50f0321dc3c0478b8f16216c44b52378d9a13fa91ac59504f148ce05080c2a45b101491652318b5e0da40368296a45f048c11981a302cd48b62f880ad08791ece1a79028800b001400187b2a4570284914c2ef059904960b380250246042c0614123824a048c119522789821a5a912c7cf11362212911c5c3243348643d552218a8218b4237521f90d2170a3d9c657061d1d7e3af87b2901b213c406521d8e9e201290dc8052433226c434481790fe205a90bc89b0f7148560bc8232905b1d5c4164007800e0004909c59f082548463a9886aa41f0d5413b48078ea6201a906c25f06a609da905c59504f51eb644e87aca413097c13b427b84be09ea8ffd1ff1ec5481e44d87aaa40b3d241a88f608f7b223c3de520384be09fa900c5a10b8547fe2ca8fbea3fb03fc8fdc8570eeb21fc3ba51f98496030410451f782fa060401646178c2e158430951f582fe05ec01651f382ea05cc01651f18d9a073c27f51ef80e20a5a8f6c7df115a227a8f5c3e307ed47a61a391e7824e0c8a1c3c38707320e041ca8b8a870f0e1c62e838317390e1e1c3839d170947968f291e7073e0e1c55f51e7a3ca31741c28ad4a3cb0e641c083971585478e8f19159088e45aa8f1c44b08a2454a8f0c1cb039e10fa8efd1df22de114c8a951df889a111c8ae51dd8b021a8433951db86c60ed28ecc25704e1475e8eb91d9006200d47a451d9a3ae3b6c01d8ec2a3af00cc01c803f1d8947568ea8fe108a247228eac453089e3f728e9c24707e9) (ReplayFast.packedGroup 6 0x208643f88208f8b21fc3e247b790fe1eda090c89502411f5644a87d4906b225441a487591462282422c8a31089205645188148fc3228c3f047d391461f4a3e1c8a30f85218645688608ebb22b43ae4843915a210a419c8ad1065206e456881a8fbf22b43ef47d7915a1f5a433c877111120f643b883c9023223c408476d911e1db2310c89d0c4120ee44e883a8f3b226c3ce474d91361d32413c89b104d1c26458870890cb22bc384486391661c22430c8ab0e11188643a86208abb218c2ae485f90c215723cec85f0ab91e6e433855c8f3321942ae42158f3608523cbc79904291dee3ce82148ebb1e5c10a41218ef60482008c75d00211d663ac80108eab1d5400847518ea200423a6c74d00210ef61f283bc877f0f941df44e78a6a139a25bc537096d12e629b84b888c314e423044658a721192249c4010925152629985488a8b14cc2a245478a66151a91bc53d246d4bb629d92eca5cf098497352bb8a7e4aea13bc25f04ed4d1e12292a0a68b1cf48e952b58bbe4ad2940c40525014a0e2029282a50f19a49435273880a49ca932c58b24c9483e126920ea4870f94921523584be48d23a9c3fd0ea547c629291f0a41b013c90642f987de0be213cc25f04f111be2a0846e8593098c16442cd84c60b32165c263059513ee29e84fa88831014220443b880a10ea21cc405087147a613291e886ef0fb41bb437b87da0dea1bec3ed06f90f361f583cc852f098414b429384c20a4a14cc26105310b3e13182ce863f099418f432384ca0c8a24fc407093d0a461308290899714fc26544c98a7e1322263c53f098d0dd61f6837486f30fb41bc432784ca0c9a190c26506410c96132832485a3098c168441d8806107221ec405087910fe202843e898714fc26144c58a7e13122a8c53b0aa1140e29e850289ff14f427f44fd8a7a13f2280c53d0a01478620291e0a637100c98d5315875a4c529a1c597249d4b5613192d4a47314fc91c47ab84ca1eaa923c3ed248d48c61309230a683045c1878145a532051299dc8550f1322543c44c2982d205dc0bc933b18514cfe8f782970b5e109a99ec51318a14cee623868306bd4ce60ac81b0852b16e414a53379ef2436416b90bea66b01042045333828a4cc69568408a65f04645c547b5912a1ed2996c07b1dd94cae0bc92f5036120de42d88368fb322543ec5225a44a0c3a994c041264f19dc992c4091002222a991c11717154c863c1888aa63f09440db531d80ca01c4213531b80e216e420e531981ce038c016440987f6102298bc01b0aca09ea98ac3ed0d1605dc1bc53138a4e154297bc17925ed4c4612f804925ce4c3e2af827aa61b097c2d7920b00260a5a985c23903820792984c23b10ba07943cac7f90f294bce12392f28a9b14cc2a646238c4a188c2bd530787da05dc1ba530590aa224e44a8892a6074c0c9828a7f071a29f2982c3a507262e12981c3a707220e8c55f53018b5e174297fc065008e023297ec2ef05953f5e22284531fad4bee38687150df92e2e1fd804102864ab42044ac397162b0a97cc407094d4bde29f86910836132297ac53f23de4b9c34884c8a5e714cc39e854924ba47aa978c217044206ba977c04900ca0232976c2510aa131762ec80930aba0af443387c18fd61f025c5cc5d07420e2c5c54c5d973a0e3c62e4ac395862a241c48ad48047006c011808ca5d74b9497352e9803e0232973c065052d4b962db85b30e4d0c3e12e830ea5c709240d752298e8248a2970c59704f54b7e2e1808125bb21bc3b3c84f0ecd4b6e12781b6a5b309842d78292a5af034417652d58be202b416752d38e5619c437352d18b06170a967c25b01260aea966c5d90bbe4652965c4af09b14b2612d8093057d11b6213846d08394b1e963819903223d3a963cfab031e3d527e8cc55189a4a9c62b4fbd9fa24b0c7de84451fc94b0e7e892c308863f02962c58308114b0e2248fd19faa3f442278fb69e0f3c1c804819121f14b068f292c12586308c1d28c28a5870e2c1c98c38a583479455d8aad071a2aba95fc04f02cd4af638a870b0d754aee0bc84c6a573112c22391a2a56f085c11081b0a56b096c04d82be84ff097c13f4801909e2002959c217044206da958c89702851e0e42787828c9b1934320872684ef013413b52af874e19da13fc04d04fd4ab640187858fd61e128f7c5b923dd4aae2c985af0d914aa630e83e901a20baa953c72d0d8617fc28686e90c764a9645088a310f50fde39783e3048e0fda951c73107e94a8629987390a954a7e2c585d904b6024c93282bd253b485c3cf529b8cae045c0a1830f25331f3c3be52978d921cfc39352958806150429f841ca5271abc3588726a52306440a1528f85f2029c075843ca51b026c15e47cf91361f3a945c6030bfe302213ec25f06a6013c13e5289a5120a9c150904aa513434c14e907a837306e42c7858b235106e684c8587213506d60da821903714a1e099849e86bb0f9c1ae410d821a1ff28e9c3e323a54a16201806b01d6107214ac26100e20bdc14a5283814610ea940c1cf039610ea3e5c8ad0f9549fe429878f91461e3a93ec179036d1b2636586c90af503362f4862e8193032400a80cca4f7098414a51ef84c247ba93cc5ed087a10e401386d10af549de0e184e8a4eb187431e5273814610fa938c5930bca1842934c533048e)) (q (ReplayFast.packedGroup 6 0x4f3630f84628cc7198c39342eb8c3e0baa9e5c04f24054f262e193c7a4221e829e2c7f5278721642a653c1892a13fc38a84c6a77f1d0c45853bd81a2187496b53bba6ca03ea9dcc0d101f54ede38e82f8a76b145c9d9c72f0a9549d642b88770eea21443e580d10c3a49d445082a501f94ec60e086c5077d4ebe2f382caa42b14fc90a53ad8e624eae8f586e9275321d43f753a7848602e461453a582aa0524016539f82b206d29a7c247269d4e569b9863aa677153499d819e97a71cec5e95381842230a28fcc7a910053e3e8fd854c98af1f2c3b94c518d8e10ac2744c4d8472145c9a74c478db2140a61cc17706f130b602580c4985347ac79180fa97a7304c5c0d36d0c752cce2ff872d0a32070c361842b0dd24e342744abb8dd2290e3ca88a8932b3e3c16c910a93272f4c62b8741185a4e546288b81132a264c5998c3907c61cf412393870fe21fd43ec88590eee4d3c2a685050a0e313429e86cd23e2073c24a8501188e133c55d824902b2082405880a323f2290c17e80ff01f60fbc153829d019e30a28fcc249011647e49cf4b33a72a31449c08b32a6bf4d7c07d4c57a72a314462b8c392747091c289934ea743071c274539fa3e606c29cec21b045206c29cdc17706f54e66032927aa72f4d4c2a5539588fa2f4a9c9c73123d503d69af80f4a723165c13c538f839e14029c4c61b08c531560e18511187f1b0c2744bd397a631449c4830697a72f4c3948c550e86315c61c85ff08fe290c12191eb0fe621dc31d861b08e230fa9c6c7eb114d4e2e3c28840a69b09240ac8208a67b1cb499e93468c7f076436c85008c7318fc38086389fa308ec2a54c1384724baa5e9cc55185a2e047e88c510e724d3462b9381166630e45e983e3048e4e1c301934f0fe21fd43f985070fb2216443b8c4d0a9a18ec31f853d23e2073c24a861b0c3a0aa414f8c47187e304c26783ef01d62aec1248c29985208ca9c0c23b0a2a4e029a6c7390bfe144c99e854b048e30e299ec85310ae21d443b933c9fa331547e8934d0a562cca9a6d36f148608dc05b934d0eea1fcc61c92eb8e7647aa7e8cfd118ae4bac599533d8dd21c0c31d4f238eee1fd2616d33d1e4630e45e983d3185a14ac628873d048e47ac3fa877705b60ad4609938b14860c1c05c80fb01a611cc61f538b85f64e2216dc2470e7a47ac3f787c305b60b7422a934ea71330e45e982470e7a47ac3f9887718aa180c31d861b08ea30fa9c1c53f092a47c2295c52b04993c8e5998f2318a214549c153878e7a47aa9c2c04924054e0e5998f2318a208ec9c0cc39269f1cf49a7537f836a05dc1d9537d8eea03f29bdc8770c794de60e081e6a3a71cf48e953778146032a9b8c1e724fe152a791d3711e454dd63668500a69b11c49a680faa6e309442a8852726794db63fb88829e472ccc5c08abb1e464dd4521807b046a30e49b887f50eee4db29bac50504a7094c2a84f2395764cf45c0936f148601ec61c83b90742149c791928f21094dc61d083f0a6df094c458533d98ae4dc49b7933ca6e74d9c2a6424d849a15429b8cc5718721cc49b78c51048e4d241fb51d38742474a9b7d20f07bd4db605b80fea6d7186c31e53698a964d9e42c8880a6cb206c3b953638b5e4b9a9b0c0fd0ef31de431e535f8eea1e429aec82d0ffd4d6e36184e6a6b316fc9abc631060d4d5611481b6a6a71ba443a8852a6a34d1c8fd80fca69f4d248f5534d81a630fa9a5c3f526931fd442c854a9fa309347e8533f90021e6299cc7c10f3547f612280b923fa152a995c06100c608ca989c7c505c14c0e2c985d09fa31544238847d0a3e3f4297ed1fd268d4bd610a8862a5d711c423e847f187e315452180d30c3602dc2ff872d046e4b5e07d863b0ef31de444152c5803a0232961c58d264d1576433855ca573164c98052ab8a0a12aa951c24926714a7e20b84c8a5371b0c43f529181a603f2947c04924114a3628b8548a4f321dc31d4fd1987e315430d8fd08fbf1fa442e43bd8fbe0ef2937c58d24dd04960258124a4bf012c92f4c5d84b6317293bc261267d49a6130932aa49b0984975523b84ba4a6a915c405251d21ae12f886aa4531414961521384c24bd2561c033252122ce1f19268916314ec98948af889a4ae2456c037258922ae36592289147098497e48a187d24b5a44ed3031585226e13092aa912b0f8c951488f85b24a7a444c5df251921fe29a927690fb0ff4909485b807e48ea3adc2570eb5213e39e924c9097101493c476380821d8a402c68710091fe6131922a85d70fa417542bf84b60afa160c25b05810af612d82bc88630ffc218454b8a66152a207c3fd081d10561fe841486bf0f9c1af428b84b20a2a143c259050d0a2612c828885db0fa4176436187ce0d82139c25704e509be12b826e8577096c15d427584ae09d2188c25d06210fd61f183f487e70f8c1f943f187c60fc2248c401092110461fe841088270ff4209448d88021232247c401091d139629a84e489d314d427444638a72118a271c53509c51dee3fc877a8fef1fe43fb47e98ff21fa23e4c7f90f911de63fc8778842b216c10a479390b61e4a40cc85b1031208e42d88228fd7216c425477790b61dda008c7eb00211ea63f587a88ee31fac3b847698fd61da23acc84f0eb120fe427883e8edf213c3b7482f909e20ba43bc87f10f9) (q (ReplayFast.packedGroup 6 0x1c846ec4ae7895e2b9a6ecc6b3076d375632b8ce29ba71d643d34dcf87da0fbc2dc8071053137066e08dcf1d4a1a8474d4dcf8d4e1a8c75c4dc19c4638a434f8e2e9b0b0fb41f792d89a4b173c3594c6b8bca49ca552caa51b81304600e80c4954b2a946e7844f08a2375469283ef0c96043c1814aa598d62a946c28c11065237042c8804304ea1e9c4008aa5293e36126dec467245936e62cf840e9b6b13ac9394c6b954a36141f58c6b1b6a0b541698dd51a4a1bec10383dc9aaf191c30b4ce38d3e19da635caa51b0a31ac9d79496982f04cc3348326954b305c92c8c11154a0d546ab4aa5954a374c6ec85811bb252d46de8c110652370402094b1069236e2552cc1707de2a9408382fc954b04dc60b8c6b1b6a52d46de822b07d608741f78ce3035e063c5638aa5056a2a52635c3eb07de529a60bd4b51b7a0fac389872107de3764a5c949b2976374c35a86a118d6305c15a8db505960b24a5ec561002a09eaa5dd49b1a4a30441aa8d57007237641a48db9296a36f4194822b043a482c6e080490b1a338c0d792af031e29faa4dcd2518220d546ab80391bb20d246dc94b51b7a0ca4a4d94b0a973349460883551aae00e41a48db91bb252d46de8329293652c49578b62a96f2fac1c58bdea96b0d3c60854b387de043c17e53af87d60fbc9d754b18cae045ca58830f0fa21f3c3c1888502860e9433b54b1871a0e2ca5852af8cae045ca59830f0fa21f3c3c18885255e050aa59c38f072252c60a193210ced52be10083d6a95b165c13f47a38eda1e8aa55c5f105a152a634f8992a94f028416454a58b3e016c20a54a3807e050c44b8272a943167c968549f8086516aa48c65f023e1242a44c19302853086a458272982330846dc94891821523613a948b8cee219c3d24c21a9223614a458c1187da0fbca468c1107d63084a488d85178e0ad46da82cb0592179c05094979baa0b646925491a94236e46e0949b291a0fb46ec94911aae525c020949f1846195c18787d10f9e1e0c44281430cee061c1d283b11b7952861f583ed06420c7c2b180172405527ea4483351b7152466ec83eb07da505402794911b72480c19785951b7a5276a4783b2a93737642c68dc0a933195c33b548da91a0fbc08882fca92f0fac1f68115022e0c7c6dc548d87da52341d8822b07d608740d8815907ad5236a4694958e261c8435b5493a9260e241c78aaea92729ec1c58b78a91b52341f68993076636f41c6839116f152466ec83ed009e480c2ca8dd3291e264c1d986a11b79523e38987210d65523638983ed0e4252246dc948f1b0a376419a832f1aae36f413e948d0765523ea44948b1b7152261f583ed291152362ca86b2a9170ccc6ec548986420c7ca0a8563002e355c9018dd9067a3612a43c3af02be06caa42c3ed07de520e0328290a8bb1344a2e548187ca1b14430547f8fae1fb2614c73b0ccf090c61446638cce198aa3ec6c50dd151ee05b823703cd51e612881790aa21c3426453cd81b24f32a3bc453205951d60bc81b0a8e721643f5854b041613a2a0dc24501a6506c2a65471806a0a9c2c7833928df02040a78272a8db09040ce878910aa1532a35c1d90db213faa34c73f0d6d519e3a386b69e4714a43a3824c837f3c8c1fa40b3816606fc0f354658d260df2a31c72f0a12152a9f0c24527c15186122854ca8bf1a0c0b8835ea8bb05b433f84b6a8b716442044cb389a6133c6594315a3ea00b418a8378a8b3186c31d54578d020e4c35454559e4e0644813544fa89e4a2c602544587265112a29c39302d61a041af5451a3de11baa27d28b0c0a3302a26d44d22fe1a8c8e8544d8d3e1a9c8c1536b8b7a4daa265c18309954cee120933aa897142453a54498d864e5aa23c67f0d5551160b59436a3233ef4457919108a64702a21c131025a08caa20c49d0a5d50fe8de8fe1088e467aa1ec6030bfe303a5a7c5130a2a141c5a7543b892a130aa1cc5130a2a29d28ead1d5233950de39a824109a64cea636c6c50d8631b2a1ac23f0e620e5c1fa54338e621b0c28693aaa8630fac0e68232a81b05c4a06542f869a4f2aa16c0a12857179c1665387848e4e1a9dac6c7274149e628c85ff0e5a08ec9da9279272d4f7611b872d016e4f729eac86127a94f7e39c824527bd50a60a6815d00591e5e3cb80fa8317091429980fd0ee61dd43ae885703161532a13c495098d509602c828aa84717bc1675421827a08d40f2541f84764ed2a0ec6c30dd12d4e289851916a5506e23194199042215a0a8c1c902a20822a0bc8810c755056093831ea827060c264541182f213229cbc72f272d13f6203840509f9503e10980fca81b1a0c1ae540b90a2152aa04c01f02cd501e39682370c0202d496b54058ef62092a01ca4303cd2aee0e086c51576079a99ec601267949e642b870324f150060bc929ea7ff484442f53fd892a48e29fdc7030dd14fe690887fca7ef4cac04653f58f121fc41fa53f3890e129a9f8c17703654dbe3a1936ea7df01242cb9202a7db20d442a53eb8c36034c9ddd3bb08c54fa64228852a7cf1fac27453e59e464d129f1d1eb03ce1e4c3fa53e181a603ea8fcd1f908114f7e30d80d325ad4f762ff93bc906720cc428854ca7b707240e5802ca7b308cc1b782f88f2f1dd43cb53d7908a20729eac8790c754f4e39893a6a7a3206c23153cf8856) (ReplayFast.packedGroup 6 0x541e29f853d0a8210ec21c80252a0b15c424f55038a7a150405685f1088153ee29d854129f55406380854aa9ff035406b874ca9fb219c33954fb95ba133456f54f9895252b629f853d29ad2bbe1e083d694db29b4a568aeb0a2e2bbaa56c50b0a222bd26d5d4ad1b5553de116821f011606da175c0d905d5539629f853d0a76328c2a094e5192953d61a783dea9e7135c41d87fca9e353b472654ef84060322a76c53d0a824a0c9f18d4908a63ada9bdd37b07e953ae39c934729d34d9c31e54e78e760fca9bdd37b0fe55396941842b1cf9538e123873d0d86142444a94e1a7521b9aa6fc065008e06aca64c1110119476ea6f8d3f1a92160c388871f1aa61acc34f91db06525344a649326a9a314fc29e86530caa34ec9f7c129093d476e2c183fb1326476c900886f10021024456804319b24fbc69151dba9a234b4a6a8d23053e0aac1998d2719b234ac0d591daa9bf34fc6a485830e221c7c690804108121ffc3fe88672422354c359869f2402534469694df13260cf4a6a8d22a9bf37541a18d2aa9bb16fc318860ea9b70d8c1d854d989a2310aa6bc407250d53562cb94d3869e09e2a68c2a9055a348c66c94cf80924b82a66c33d04e5532e69a931b1a4d532602180411a463484a50c59728970d549e553e38a7a15042f28438a403160c29f8541294234d498d92011a4d14ae3a1852aa703146405b82370e5a4e049f140058b1a221444587cf1002001420453ab8e621b0c9d5465d8cba1b141884a6d94da512c53754c78e8a1aea35ec7410d794a6608b8657066a050c94c8310a98b160ca61c6a70546170a52aca5514b953062c08ce2a97f017c14454bb8b5e3acaa5cc2d910b552d61698f129dbb3b7419983351db53b7676e833d1dd552ce2f39446a9630f0496a54ab8922524e00584149d4b3a94246544787820b3aa15c6cd09f54ce61e882cea61f179c30852dd85de50aa968c64b0c214b262f2843ca56b19cc2ff85bea5631a7c2df52578be210fa048c401023a02443a64ebd8b3e016c2094eb98bb20b5c9644eb386c60a5a741c5a128491eb62cf85c28ea31eb43a84e6b86c60c8a732d2b124c9132e34a84ca9cb3010c13a4e49807600d47674e338f5a1e82707c23927c5382e08780c89bff1cdc1fa4df988ce028c275843a80bb096404b805d002137c63af88029bcb080c0654ddd8c8e18426e7d207051136c600b8025018d36b600e80c69b53005c01280c49b3f1bec30a4d9b8d4219da6cac8010811363600b80251b13043c0624d8585b247626a7c07f25ba1702552c59f0b810a665528d850531351610080ca99ab00dc204810d00fd0a665528cd50531343e90e8d058ff6102267fc5df26724ad267dc2ad006e200c3fe8769242202041c992d099eb1da40404ce787260e945eb4cd587da0fbc148801307da0fbc987829290fb15a430a4299853221f42c285831b2921f672485911b510a66552829907de192c17f478b82da511c3c5819c8cb318c42e043e1a9262dda190c05b01010b4601f818f054e51ba14cc3e105a20ca414c8659064236a41998e0a86430ca414c83ed06423634197949d1b210c8619482991b9e0fb41f78333064237fa32ccd95066637e2168cdcf07de0b447198e491b2a167ca428cf500b60aac01a82730f4e1e843b38d4e85a30f846e78cd50cae343c1688d9b1cca19641558e6b088a396232ccdcf1cca111443e8cff0bb219646f242d19a1e0b446d68d0500860aac6f8840885a3343c2cf865704ba0fec1f583ed07de339ca428cdf00b60a44149801d0ad20b446c485d9088a1e646cf880d19f610f2673c65707d60fb41f78d1705560a44149948510fa00742b485d905a2339a66accd51a8a382a66accd51a8b0fac1f683ef1a8a0a4268bc04323f209ca1f0c3eb07da0fbc1f08eb919aa345c6a2c01f064e15ac1494d1787da0fbc1484ceb80b6063c0404cd59b9e0fb41f78df91bfe3634190ce0f05220c842b4804307d60fbc00e806505a233ac6ee82ab19aa0b548ec432187da0fbc149429987d60fb41f78321063e15ac00f829887c30f847248d0f9d6652cc2298d4499f7117420943e187c233eca428cf499f733ec682d4851a2d33ee2228cff0cb233ec2ec8db099f7111467f887d0cbe33ea67fd48519fd33ee1f683ef05220a4ca42801d0ad2341421f84eb089e343a43ec44507f63a0c12e885f100e373c1f683ef05220a4ca428053003a15a467d8cff087a117443e4e839b9e0fb41f7859b0b3e0a640328cfa9b63521467343e187c20aac6d843e19b9e0f82735c0431b9e19646f282d51ca747e48ec4cd5806e114c2228cd49be300d42cf805b07de200c3fe87691a9f484403f92570b8133562cf805b0f3e1e9c3d0921d0ece484443e808100fe170411e80d30c664eea32cc3eb07de17c405682d087c30fac1f083ef1ca639ac66a8db11d7a0fec02186591be2114c2228d4f1d06028ca5546598b3e016c12e85d905aa47643cf87a70f4248743ce8767242221f420a865f0cba196404085c10b86186ca2e8733106e218aa53c03506661d6a9ffd3ff0b85526e9e385c0a92f17643ce53c3a7861f729e4cdd526422b0a9d7c4d3194537562c083351ba93a96416880a9d3716149e4875a9c5f133c65b4e298d660eca52ac4d109a6295252eca571436133c52e4dd9829e4762389c71307da)))) (q (q (ReplayFast.packedGroup 6 0x482268dc10f24651dae18694a126863482186c30d27c6346ca8f876a9a37211c3b5857f061a540c29e85411a361284a17948b2956378c4358e3f04b60b5c2ec840110be317440382e3087610e400e8569252a38dc257875324f637122fbc5f70b7d53ee102852ea957114c3b5548b88a61284a8b8e3ea85f114c7214e7d81de12126f7c5a10b3e398a68dc45308aa391a3b5c8470ed61604760476b908e0c346bf876b1b5e39f474a95031bde346c29e85410872174c2b08e51007a3414200825b0f3a197ca178e10a7f3195433b4e7d809e4fbc7288ea30ca6158c2c1803d1d821a7c993832924051dae186884727f253eca458d7f1a361daca838e949a3714fc2a085a10b3e53f23b5c76b0b0a095c29e85412a46174c21c476b8126540ca55803b0b0a14f42a0876b0f3e476473e924105520a7c1948d1b1c5a375c02381ab25fe03bc05e81dd087654a60128166aa4710043ce86551d81522ea45951f88a63592a45d4fb061a540c9fc94ab108e14f42a09507087610e400e8569252a114c01d858504ae38dc4358e3f07fa547c3cf8d8524820aa414f948aaa3f17643ce95178caa395aa7dc30d2a064fe46ad95031bde211ca55858504ae14f42a09507087610e46f4801d0ba615a420092951bce167ca7d879f0f3a19546f954fb807616146c282a91bbe00ec2c28d8524820a7c67494df1b6d52ae16c82d31bdd4fe69f1830c9cb3049c0b34d03a7f210223adce590ff90c3618694ab2a3e1d6ca8b9529089a340aa45ccf91c36537c6e24d03aa46545c6d088470942522c68192410f4e2004a7d548b894239c4423857f29161c4438f835103561acc1dc548b9d0e19544238e1f05521a8419c948b23b154a6a9294aaaa4f168402c82a5051149062c29240aa2f545c740551d8b061022a8bc4471ca153f6734931b1bad1d6ea8f830d295653f42509523040a3a547608655108e3944a8b95251b5e0b4c6f7840910061ffc3d488672a3a0d443ad551d9d825474a8c83d70db60f0433c83331c21547671688470e221c7c76086b50d420ce44c954fd861a52ac16c88470afe548c250853b0a7a54946cc8da3040a14bc36d84091b661ffca8e865529f954960279520aa4700ec01e802f1b3254861aa9208aa3f52ac186853b0a7a0814a88551d8d3e3692a8dc6fb2a330d441ef475b845a1c7c194875b05520a7c1558ddf1b7e33cc1a5806505de0de414855178b06160472b55158bce0b3aa89c5df0f39543e2d0859f2a1b361c98d8d9ca9f739c471d8d03080222b2a76c111084d52aea558d64a7ff1a7c9ff54ab888e35b2186c30d1aee112c6b654058a7e15042d0859f1ab24c6c6b44f8f9f1e1a8434f8e249f1f3a9c3538e3098c31c4438f86b2968f5014231455b8ab6155ca554aed81a609147c780fc90d714fc2a085a10b3e137e6e2931b1c6d0c3643588470e221c7c35994ed1c76395c721869f061a53ec6e284df1b8a390c116853b0a7e1c7c29e8ca7196e27dc25184cf250e2bb46fe837d035631841ad8e1a89bf168412c869f0b020ffc26f8e3f27de2d1c329856310be1e7490888850b8619dc14f83292a1153ee72b8e430d3e16041ff853f0a7a150498d8e370b3e53ec26f8e3f080e4a1c9f78dfd168e194c2b1825d0f3a221433b8329066654269c28d98a9f708b429d853f0e3e14f46538cb713ee128c267928727de2bb42b581ab06f24b9a186c847012a0ffc29f854119f200c41868dc52636109a186ce431cae1a7c2c0853f0a7a09642d082a500b2170c434886d240e1d344338e830946101c94393ef1bfa194c1868676a9db11444354e638a7e15046e6931b1cc5539629f85411bb64c6c7364b478a7614fc2a0842d193e325c28584cf168e0564a7d53ef8a7e14f49f754dd824e0c9275dc5830a7e14f420392870252127c32985710ac619cc33b86db0dc20ca49e58ebb066653747084ebb8b0653746d7486b908e14fc29e8eb10b023aec72395091d1a101c94381291c123a6424f86570d3e158c9938329066621ac6d352e9809e482275dc03d1c8d3aa62f3860e9d3f4d9c31d4e9181e61dea73ec585007609d272cd2110b7d39360d592fe9c5f164472c4e0d802e4ba26d5c53d0a824a0a6bdd21d104e124424785590856103a244c4890f39352610081669a2b04240464cd380be169c20948479b56334c68a88471c9a334c68a803729da39f42238d4908863aa475d858d1b5614ec29e84a104063a7c748852f0caa1b6c20487ff10ce19cc26884d329c9334e72694ed1cfa111c6a484431d520424a778e4d1c5e3aec2c68dab19a614fc298853d1af6129c97c8041090e4a1c2048e0d0ff6200c3ff87cf10ce0172a78c4d3192d1d564168754908f3a7c0c88d7a8fd34c14356465d840a0f7a02ec6570f0a16341fd83350ec6045c33c8677046a070c32e8311061e1444273816b108e21343ec87e90ef6514c02e93b09c5f36ac388853b0a7e1c7c29e8e9f0d664ebc7178ca6a75f14ec29f853d09a24eba6d5d4f11cfa36ac2228e4c9d6f019c94a4cf599ea1e6a6d5d50d1a923adc29d853d2a1e3aa46d582032a231bec29747578eae1ffa6d5cebb1c9a1634a868d491d6e14fc29e8d7b1b56129c20392872646383243ec55f10f936ae194833d1b55543e72694f1088639f2a86d4f11cfa111c726550b8db60f7aa84c4870945) (ReplayFast.packedGroup 6 0xb5467a8e69020e18541ea80c8a52b16044429329067a4a52994c869265216042a98e630d3e170aa16c2571b8e16046a2856b0b76216c690932904de4e161998339280a35241b191e8a65316ec1868cf51a42371c1549384a40735142af804904f535162dd8eb71a8a5014a5692031cbe3524a168d9d0ab6539419d86a11c6e19542c19328a85b3514a0292031a9250b419c94e4a85b3514a0292031a921c4438f85bb285a3484a7286b50d420d2c4c9542d9a8a5014a568e5f2406352401f82a90b0a09cc3d387831cc60464a444d459d6e371c032822d0e3e0c246a28379052d351675b8dc725ce3514a72833529ca16046e38657288e1f3c442929599c6398a6a2cdc70b760c34690920119e9154e2dd859b0b42167c6a28e4d1d6e371c2a9830d1a4233d494a940529524e169008d48a52b166c2d0859f1a8a3934a6c92039d6e529a2a9c5a10b3e351472685530652166c6e392032a1e4e142b194e506760cd46a495332809480e1988337280a50b46a44d458aa60ca42cf85a10b3616ec6a282ab055a543c6a4855b24064a54a9795311c01480e2ad81370a7e14f4009801f2406158c6f7c49f094d35162a9859f0b4237bca028d452a630cd4a724d458b3616842cf95311b8e16ec1868d211a8a33d2a98c5bb0a8214fc98d8075084d52a62a985bb06560cb4a5454d99a925364a724def9bde01d42cf85a1045a1c4410f871f0b7654c409b819103625394359869f151154ce6e38eb386c60c8c00f8eb2aa63167c2d094e50b76156ca8785a10b3e154c2cd8e28aa5f4a547598dc6a80b14fc2a09404a9b3154c2dd8339067652a22a9c59f0b42154c73154cb855609caa57c01f052d511e1ac83631c02045c187486b808210243fd87cf022e0c3ca298b8a8aa7167c2d085bb29ca21aca2385532953156ca8754a79b8e50b60328eb28aa71a7c2a985592859511e34f85530ab24ca2a16c043264d5016700931b1b75397e29f85411b964c6c72f4e4d8a7e150467e931b19c938a6690830d19ea1c4438f8329067235246a28dc706c638a26a2c04b252a00746a24d498a7e150470e931b1b7d0a1e29e8c6b1a42012c6a482871c9a4ffe0508d449c9b211ca7285811a42156c29f854127fe4c6c7268d9d1cba38046f3825707fe195c2ef879b0f52476c0838cfca7ff211c2ad94e51a421c4438f8d871b760ccc3598e6306a252a2726c5810a7e150498d8d9d1cba38046f3825707fe195c2ef879b0f52476c7268cfca3b70aaca534d49850e34842ad830d108e166c2a985a10b3e543ca728cf51a92371c6dd929500ce12246728035294e1e9c400840910d53526a6c8719044e0f341a894ae99eb14fc2a094ca850f0c34423853f0a820a1c2d0859f2996211c14385a10b3e166c690804b040233d46e3929519d300740654287908e50146908347024e0c341438d53009633a46ed91db1a914b7e3188616a3b70a7c29e8c6b1d0e52b474b84010b0a095c0c381ab1a3a00d402c80810ec2481c1448e8305c60d648f4942d0ca6544c6f94ce98a7a31ac74394ad1d2e100402588470b0a095c1a3812705020d8c67494e523d237cc2b586530bbe0804973879d02ce34743b08187055600d41904287850e33d6690836323d2158c2b892d099d30d8c8f485710ff10a1ea028d21061a211c388871f23b6061c0d586b325be1224a238286927f481c3b04489853e0aac67242878a7a31ac423858504ae52b41438dcb1b9236dc6e684010caa177c9ff42878a7a31ac0d58187108e161412b94ad050e1a7c6f58e751d1634341ff85df0caa00d402c8cf4850f06aca5688470a7e14f42e1886910da481c433952f06b23a0c1438b6f175a2ed449f8ce91a120adc244552fa3d2194c10086732a5b1b6ca8c52df8b0a349c69f8cd9053e1a7c96f51db9a420d1c690952323b554ae1e082caaa47049ca8fc04b1a91545e33c8043264950162ad830d108e348c6d9950f280a511e2f380a1288d543e29f85412a1d501629e8c6b1b42362c2ef825b0b0252b46d1865508021e7443488851b4a1a7c2df86730c625012a7ec0a1059953662f387f8a3b70c348ed54d1840254626bdcd7b29274874a4952df806a016496f546f80b251baa50d4a129b22adaa50c4cd09a62aca900c1ab020e4bfa690c30d1a4248046bf948b8a76150432592fca80b1b6c30b5201861a3484a45855b1aaa095ca508d832402211ca02858507fe217c908830d1a42043c423855b1aaa1614a02853b0a8235d4242869f0c6216faa55c53d0a82028c22054a18bae17646b695031ab5522e6d58d6ca687013491952fd821e1212900c53f0a7a195432b8d299ae2535c6ae455b8ed6156c29e8541250635b49a18d7f088a35923b5d48b0ab71dac1868d21241a211c8ed8d4d0afe128469d84011a5a156c69382590b420a8c6a986a129a234c490088690f3a525c2eb8d292a0634da52bc5d70f39156e69684a11a76141442387110a7614fc38f8541263634d435a8d530d42156c69f84af19562eb421382ad0222295c4f4c24525f9156e6a994d1108e1a842a0853f263634d48ed8d4d0afe167c2508d3b080214fc69f84af0b7e27a4434921d104e156c3ce51dba3b634c2a4bc25b0afe525a3b5d5250ed5522e1aa8276a85f0e5c9fa819c8ed71dac186853d0a8234846bf8d77250611246b65233869e)) (q (ReplayFast.packedGroup 6 0x1e7a07bd1fb01ed52fe2d394beaadf55bc5fd559ba3863f9c22391a4ab3304bc355559784722252acac8450fdd3b760e194032839082e1338edd1dca0cc478e41eb87820d5a0f4c1e9041607aaac9c517283e49fc0f55591822e2b0a657ccbf15ee133c657558f840e0f7a5c4cb9b071a2e22ac6cad3073e323aac5c3a715a556260368296ab0f2a1c5cd838b1711561619a8feeaadb027cab65583a1323dc422390a6ab030d3c947557f83b20f32aa5d54b214e426422190b2aafb01c493d556b80da55aa50cc4d3143148662d0952724321702abdcedd1df151fe39b823f28fd1aae1e18324833b0904269868102d61cd42a688550f121f6444994d9033a0cd4355557989a63012abbc68102d64bd2abac7350482134c2a64c1180263042ab9c39716c555c654e84cd153155be26984d117ed3fb67f68335208d2fee5508c07099e2fea6f8cdf12a7155b60f880c28f631ec44068752aad70da414b5569889a118aab3c2472aad559604f81f10195558e3f887d928bd51fea29947f07e955861c68a90aabf08fcaaf420f833a083c0f1555f89a6555aaaec2070191556e0918166aab314b406455578e7a55569e29344aaa71a848e65551a886127a3f4c7e90a99553e5b58a77099e2d9aaa6c6810d59552eaa590950892423aaa5c445089e428a982d3050a99552642b88770c69551eaa3908f089a3d8aaa3c453088a3d9aaa2c0a1018d47168d491c5088e3faaaa1c03700b224fea93893f00fd550602280c6aa7f2db43028bc0aa7b195c961553b8cae045c188430f822e0c3a993c01d059907260e48134a4df0fec9374e658e624c9a67fc03b1cc90ffe1ff8cfea55f0cec957478b89a21e2a62ec2d718b9366e2c08d9aa90b160c68b54498a125122168c33705a14936a42924ca4770cd491d522b87de48aaa44c5a92911532e2c294ca906713344194d8580763612a9cc583266933ae19a8cea8d7b0fac35e54b984ae52e2a62c5a129894f3e06c93ce98a3071c628552f85ae54ba920c03524813a0e1528e829c93010c724539384724e4a456c3fb1159222612d888890b7095c42d55378092482a3b5c1370ed547c629e91f0aa6b0994131953387b254c61ef81cd079954be04985d90579544e2c68408aa1f13ac21f54138d2a504aa86c5a90b561c9aa55c52329555366340835ca833152ca0c8464a9571254a54c1cf09fd529e1108219041152262f085930af501ae0358232a02f52248a6833d202d522619983312081511e3318324940308fc0ce48f984c2100c2dc86c891ef23dc47c857a93d727ac2678a00a85b091c11f8af291671cf4459540b8c021cb431d53ff81a6186c23253ef815613cc21f53e781420b3a9c2c70f0e2e1bf29afc73f0d654ca62839346a64f1434361941d2866229c10593e6a53b186ca75529584760792943c24528c5489611c9378a40708e405a80d326be4de2187c657061d20ce39a82411066517275dc33d066a363a72ec827092138a625794909ba3045c1988b8a8e0b139c382875c9b930194a644db790c2502a164c3c1059135ee17783c1273215a41654d15808a019468a4c21984237326a2c75d2815308629f853d0b7637142c18d45080e4a1c6dd8d7b08121ffc3fe8867242230846db8d209843154c2508dd11bb6308475d4d7b8082010c2ad8d869a8b372c6bd8d271a8a37242238dc49af7019c2578dc50b06102c2dd84271a8a37242a9853b0a82042424286311af621a461085be9b6f37546ed4d45a7c6375c6d58d2708a63712675c1170cae48946ea4c6b84ae216c94e88889843376c34f8dcc850f00cc675406789be0fec0338e4d115a1ffc43385bb050e1fe42ad813729ca129c2dd82870ff2156c29f853d080e4a1ca028dd51cc51fe629f85412a190a1e0338e4d0556161429f853d050e397c2039287280a539426f83331a2d0a1e2dd8c21061a33d469080671c9a00d42c282570aa61004a728655050e371c3fc879d0f3e532c8ed9385280a15ac71447f98ba652ac3fc8e5c850f539432a8401184216ec1868cf50b0a095c0338e4d0aa614fc29e8541263635146358dc9050e1e742e985df1b6e028416792030f4e200445684dea407019c72691db07825012143c5bb061a33d40338e4d006a16143cf94cb06720a1c6a44d45a9ca195420085bb18420c3467a80671c9a00d42c282570aa6375c901879d0f3e351492052038ba6175ca558dc89a8b16ec6108d21061a33d40258dd705aa4ffc6db44df8a7e150426f4c219842398a671c363076530860338e4d03220aac2dd8137043e08b40d887110a7614fc38f8a85150613343598a888c2b080461640679a8a15bc2b685690aa614fc2a085bb29ca160461086152636019c7318dc50d3e480c09b855b19c6361ca02804306664c9a901d4e5184214fc29e8d21094e01049439327066a5012671c3fb061a156c6908cf51b0e011c09394ab04ae010c0168dc9081202843fd95131b6d308629f853d0caa195c72f9287280918569018d9d04ae371ca7285811a8a15ac2b485530b764a5430a830d1a4233d49f794ab1cbe3974200879d0ff3177c3fc8de68c2b480c6ce94e50b0200fc19e86151a921a841548c208c2b371c03294e52406367494a87cf067a511c14885811a8a15a42af87110e3e16ec1778de71cc61acc34f8ce3132622343d4942d05a6) (q (ReplayFast.packedGroup 6 0x2a1a7f4cb632ace2daa317c4752bc618bc17996690226164c213871d26be0b8c2cb85650afa11fc2fa810f01de1becb3c84ab06963fa493e92db00de11b27f4c71d06ee3b9c1948619272a22747f48f251dda521478f4fe9913a3fa4b41908b20d641ec84380310d3e54f27f4c89d1fd259845b18b6116de51fc53b5645a6da5912990cac3264219d2b41cf631ede550c7ad539587aa4e54b0996832cda14545dc5683ac9e2f4c5cc539594c62c349ca8b0ead033dbc14e8f82a207063c1ad8a7ca17f0a8482a46138c2616442c7910305a63f0a7f4cfe92cc23de416990bea2273b1c14f8ed6a1833dbc1528f5a9fd316142c78fe905a6444a309c6132cc23df402d82d3218159fe862826b2cc20aac1698f829c5f38bc2c8804323f142962c690b8a09b4294152904ca1af414c15290b69e070e8c1c88bd69dfb00dca9e414f806a01f40a782749dcf414477e8ef51dce0a8c7764efd9dfa0aa414d8f029dfb3bf47925051a1ae0ab415082a720a1435e86b9049054a421a86bc2ab053a435ab3ec5890b0642dab3dc5850b1616448d245b38b6649eab3cc351095556463c195909dfb0a7c77e5677806e4b0aaa1c2a52a85598614e9660aceb14846f74f118812200c3b4819100fa002c5c54efb9e220a7c77d46798caa19e2b2ec29d2cb959ce7909083053a43525c4cb89177d59c65f488b3180959be1a78355036959b65dc92f3173559ae86a9175054a3c82b34c2f705fd431686282a505564112862d065053a4312764cec905aa3b12b33c2d51ee959961699110a96b3b64a5a8ef6a0cf419cb3090c6acc73dc47c2966180b2184a4cac2d51329597602c965cacbf1c3c38e86b6acbb162c309565b9fea063c8414613806a184c1394f7d80b601647be565980824b0ab2bc5890371590687b82d520f5584eb209612a96f52dc54a56558e7253a2ab0d4b72ac22a82b29d17f05b2421ab00c7392c014e5639c82412729585e11f83a5195d584eb0b96128197006401380caac03180c9ca55e7991e180c5f54725ac021c9294ac1c30a164a524d6c9a113aa24844d689f10d02143caf3562d98f213445685601ac5a0e94b005651a6ce18e2b27c73927295936123964b8e7a153492e9386ac931cec31b56478e7618dc9b692eaac8b1cec31d56438806109ab20d617047e08e4537563f8266129aae1c6c30386144427353b1ab861ba23efd41f0fbe4ec2b1ed4270a5d1c963928904ac770c8c2bb91f2ac73088411480af23e54dc62f484690871465629086fca323073c9a64fbd848a4dc2457cfbd232222bc22a845123294dc605b851526e158de02f828aa51b1cac269928ca3db47b49d8538f8a3e4e3ab1ac78510e158ae39b962aac67091c2a6534b8e7a4d2a07bc0f70a951fa639a867f099a1fa2b18c1fb04a9083e11a813d041d37666ec8080983b133c60e4c1b89a6134460d4a55830e2952b17c129094509be9e3826eac5b58041c688eeac571cac646472593920e2c4d246ab8e4a1c8c38e837d04661aac392872302565692b14d17f1f5e114c8ad4caf8e760fd2654c521159d2b966578ca915ca2bc2654c4d309a232a2572c4cd15c9589e223902eac4b17fca2456239ff20cd483b56218e6a1cdc644561f86664062b0ec0dd00e5586e00f841c8e9f00d43a756198932131ab0bc247047609045345615804a0c92ac6d58d186d18be2af862eac272b4411a8b3c88db11b42d884268c5f158431756118bfe4712b07c5e90879027e04f809d046517ae2f582ccac1b0c2ca0641afa3e606bc01655938476564ab05d1cd067242bab04c407094533a60098ce8ac0f19a4253560584460f322a4c72b09a6144c2a451eda3da51f2521c6c30a22070c52142cb8bd60b2ab01c0630309577e29195deac0323cc1c98998916f231c1c988b6abff0a0ca2f55fd8e1e1c7469255fb84720fd20d7c14b035d57e62b585710c5d579e29c8c510d8e579a521c1e514864b4aafbc39713251e1e3c3945cabeb0de41bb817f24f557c6af8837cabe7088491b55f184420f32af7c48728b957b60258166abd7178430755e984c209941bb55e7908a2192af2c5a90ba1578e2f08610abc300d43099240abbf126ca5455dd83b20f72aedd17724b6455aaecc49b0cd5575e0af8992abab101c20184c2a96f339ca5b466984ca101c334857a91cb238c472857a92a725444a9857aaba705dc1d692daaba30cd483955cf883a01bc1be5477892e4aea7aad03928ee3d52ae6c4970985572639795c8a44b02ec91255cb839e08229a5c247269557262898544ab8f11547dd53d798a24f5c9e755c58d86070c37395c394860792aafc3a52abd56a605d95a8a6771cbc99d55c1ab820e941cc8a8eab832a541cf8bc8ab7f02ec09e851503d14d2639e823f0a264d24a1a55bd8a4a4e3aaddc7350a9956e61899246ab6f060c1be53098e1e1c743595075a612152a80bc241047a28b27fbd0171fee41d485c557b899e2eb2105c20b2af541d619a833d20e9407e215901eab6b085c27f54d982d65362ad9c23b26f14d2e28a934aa7871cd412093c2ab631ce42a655af8e7215127fbd0171fed56b628e8500a787514c26993c2ab5722549d4941cab5304f40f455a78d020e4c35655a5825e08caad1d1df1f623e8c2228fa6ab430464248559f806a490402d8612ab3b060c1bd4dcf9b9e) (ReplayFast.packedGroup 6 0x364176525787da1a2c39345c9815a495a2e2c5c90b8a15eab50c019004e031ab4fc69109915a7620384992631508e1e49422a91b163ca46569b8cca19843935699869e48d2b4bc5af052d389636783cc9c4738947118232ad2b1e3c3f783f0aaab1cec1239554ad271a1c342857aad23179c9f341bf848606fab47c3ad27355a3634486b2ad17090c03d81bf837e03f2b41c5c72d055a2638a935ea8c31ce4a3056858a46535ab41c5cd0d9159fe39f86fcacfb0e949a256759e920cd47af5585ab0a415ab38c027087d59be13482e0acd31a2426456678b6a1c9ab32d2b7041105560aa814907de4c6411981cb2749598e13082f8acaf4b5417c56498fee0fca9dbd3b706f91f3612191ea85db187c9e687cd05d9591630d9484ac87186c0a3563b84ca05cc0bb963aa9c31cc4a709434ac5b17b421c562b8bc6183ab10c5c90b8a1b225c0c17707711f3641187cc828f1cec5c083f28283051c0018140abcf164c2b485e32526174231ac42b0c361cb42ff850d0d8618d444087eb104613a4af2c21108c5577e08c811722552b061d083891581573639c872f192156f62c8967cab5f17d4b2b55ad8e6a58aaacec7332c41536636695ac87270e4ca6c55918b2e46a2abec68d2b9922c612888b0aaf700dca8954cb806a532a6c2c58b1b0955c636895deaadf1b34ade54778d1a51daaa4c6952b3951fe2dc957c968f14e45a353d987de4f62236d64308d94da6b2a95b097f72fecab79570a0b30b6482c505ba33a3f7422391b893d7158caf149e3897a127a481c9e313d6240a4f1d05b11fa13444f1505b89a6133447b494d89de076a472c57b11ca254c267894c9f133e2416c82d720b53e267c482d51ec54c962f48438a64342dcb328fe6a40b069411951ff97762ea42688a84a3af105ca0945b380ca16ca885c22109fd053e088814ea17b02ac27b81daa0cf3dec7b1829f1f7d400e2c68041264a19ea0a7c643029d26564ca910a9ffb2dac53b84d316dd3df61d18af29e9751fc1c483a318c93a7e39c8e9f2b5d3cce1208ef49e5f59246574f13899e31ea782cc59071e2b4277fd62d19153bd639c93690c752a0e6e98a89099a2a0a6e9c4d32af52e26b228cae90b71ce4aa4854a8c5f195c01e92c28c273b2479996852189053e087871d029e184c77a96690c5e597c42d8b891ba63b5c2298f2f05463bfa76bced705463b1a6e9c2ad05423e0c22990de8c5f053cb34862f1dea4e142828613021e11fcb2f8dd310b63c1476684531e3d3c1678284532c520a948694f059ef20a947d74ef58c26053c317810f2cbe59a477a8f0502be06d2782c70f0e2e1c745c48ee72bca1bf42b1889d06f60ddcace817b069659d25c4cb891e0a4e6c3018f1196c62dbc1c68b609e0b180c67f4ef58e1e1c5c37e852126e2568a67fcb6314ee0e945b746138c5e184c0a7834905fe0b8c38e966906ee03bcb2f885b19fe59bc44e4cff9e4e43648ae954322fd216e2ca95e48c27184c17982fe8c27053c31786192cd2184c2d48b6316da0f545e98afc8b53216c84485a91ded216e42d85a905363c1242dcf27053a4362309c14f021e18bc17f82e32cd203bca5a82cb0b52184c7b890530062016403f8761240e5a0ca5f841f2141184e16585a906523ff420f86128b530a9c1509052859742247d882d321f9053e1658f1310b618bc1a7837f021e0ca40778ef5083e595c1a1835123ae16a4b3482ff05c6053c67f8ec508a63bba67fc32919fe3c44833952f08a61efc7f9959120d93c4619492051e223d8a67fd68b08a6424a0a7d1d704ea1e7c3d392171002053c67f952f08a63c2267fc4091d9d053e14e900319fe3df47a58191029d400eb45952f218516a608791d70c5e595c2d485bb0db60ca407789951d9259a499086990ba23ccc80182d720cf416c7888feea0070ca48ff8f1124093cce16c96669deb043c317834f1e26216c23f93850a0a0dfc194871d26be3ccc80196692ce20bfc171968f1dea16f4af388b3180d400e1a7885b1e26043c194966905fe0b8cb464f33821e0ca40778ec92cd259fa789c85b08fe18bc1bf93850a0a374eb438603173622cc5dc485b8596419c317834f021e0ca407790bd083e0d0c1a891d72cd25a248018f131dc63d1c7998ef71e363c1476c94b504b6024c42d811707fa017c6e95003acc60a7487690e12006163c7885067a0ce0b2e17982caa0cf18bc1a7847f270a14141bf810f065203bcb349067083e0d44b4391d7296a442c3099663a1323fe485d858d1e21419e087862f06fe4e14282834f2cd20bfc23f832901de0b8cb4394b51ffb3ff4b3d966305a6419ab47d113111e3beab46d0c52d1a43042299097054a412ab46c29d0556223c7c1567fa18a59fcb42c2d721810b2e1e882caa17b18bcb3490d69ffb42dc8299543213133fe14e888f1ffa42f40c8811719fd3b26b428ec8a6430ca4b4682d705b2415c7f7932120d15a361949667240a3dcc9908f5eaccf0a74b33568b9f0259747b54995932a418416b8f6aa643045c32b9320ad133cf4873829d215d5a1e5b188b316d55a1616b82d91dd1442e8858fe105a642bab41d0b72a4e414a86bd0d721d642dc14e8f42a1af435c77b829f1e09435e15590d6ac934db4b245485ac8a4baaa3fcc8b072231629cacb99170e0e345dd4b89977e2e6c5c483a52736))))) (q (q (q (ReplayFast.packedGroup 6 0x5b92066c453084a3c5c896841f224e016c018807d0332445c03f8191202209f4836829d219216bc0c3809305ae096c1fe8dfd08aa44bc22691290d6203343df92170ede1d643cf80bd022a49940ee832902ce004c00a83b124f65bdc17b9256819b16bc229864f1bfa1154897844d22525bfcb7d92d92dee495c23480cc84fb165413e435380d208cc27981da80e313ac24f400786a6114c00390c900e2449c0328f172e025c121a9c45302261154897854f089a44a430391270842107c6de84671e2e44b489890f1090a00c42bf82d70c620d4a303c281000e114c0898455225e153c10d8219081601cc04381ff04a917de21d84eb0bee44aa003c4532e063c5c2109127000e432402f84252262167c2bf912d0226181c22e84730826203c90e875f10d2530c88b81ad011a0c1402482e320da0a7ca5f460788a6001c86497031e2e10948988421224e44b40898455225e153c7048dfd089a44a424286430ca217dc89584eb2d3610ec2508015004a4044046849f030e06b489a84ad222e1a7c15196e709b117de2bf85f6800f114c0898e091bfa1154897844d2252001c182927b08e619442b492e509e210e2003c4532e063c5c2109127084a44c42cf857f07fa44b40898455225e153c226912905c60bbcb7f90f10f7e1eec90b82d70bb231743c1880d242221cc329800708ba12143188606800f167c2098007081e002c25684af225613ac250849f2022005c0469135030e06b40a1833b222d5c0eb81970582260c1ab81c03100ea114c7048dfd08aa44bc22691290c62193c32184730ca244c4916857f21e20b5cb809127225a0d4c864931b24ee1a5491c872709d658b21a9c5a100b20a942e0886910de21c490387670f523a0c040924106b2061c0cc819120da445c808835307615c0632780750cdb102c21346078c0e16fc33691348bef17dc89a56fd889a114c894845d05da48b4b7e56ff88a60b8c17796fdaa5e43c2b7dc44d08a644a400e80ad24f643c4b7cc2e32a5d5bde2f684f1087d5bd605685f105995bce053846b08754ad6278962c8bef12bc2cf83fd0d3e195495a800f00161054405921d100e219c434885f0bee19cab78c65529194ad632a859f0b0e12bc34f84911052209c908888525695a3e345968e9dbb144476e559f8556567ab77c3eb07ad5bb602580a31bc95bae33183269c1f02ec70752c1a5822252b74c4ab2a1e129ab73c581107a20ec43688870b8615646cd56e58b5e130617a927a841b130420e412987860c9a07fc047025103e607c820d01fd5b8e1f3816b0ef55b8610e822b03615b7e39881c30a22383ab6ec0d3185113a62a593e909d15b6e25d8426adb30a8415286acadaf02ec30282e0a64f0a4c1488569264d5946b289346adab0b5c87f47db87464d123dbc7b70fb5558630e873929d251829fac23f27e916ce38e85b306f552deab094b6ada716442c2915aada316242c1858d23a142962c190a48f4700ec13a87a3017918362c996630c19562e1d1958aad9f2bdc1d08c8e9ccb10ac732543da87a302c3028cc4acc715a42b085d0ab4b15b42b285d0a9f315bc2b385d0a78f15cc2b2860ca5fb098cb31525da47247ba758d41328fe5522756c3990ce20d0273cc3ed02f65694723c68b06f1389e7c4910121320b4c7e047518ea20a22704c3ef1b4f0bf424082fe9aef0fac1f68347063d350e11f8243142d1f46027920a86231f441888da70ed612aa688c25b01261d323e8ce470fa239e46d58e091a851f4672387d1088e350a3e8c31124b2369a188ce471aee3ac4188853d0a824a0c73c86450fa10c4675886311d5a34442c880430622211c713855329364902758cd770a76150497e4ead8b22010c6bb8311084a211c713855323b21e8490885c10c623a3629d8541021212126bbcd431aee39e47238e0988a64f8c7564ded8c9e12126eec4af29493656050925086230c446f682d505a64f1a188d5031cf20c446bbcd43088e391a188c0a11aee04dc723831129f23822188cd771d623a34a818e7924ba0c443e8c4451d590c4619e803f0b1e54541dd83111b2a1f426bbd6d1108e35dc2c985e71bb935de6bb8ead05b25b3ab68cd770b760c34b67cd43014208040878c2ca78f350ca458eac9d33164c323860e9d1b046408b8e8c9c4f211c15482ab053e389c6888c211d6249749e3833d291a1a7c74c53c79aee0c349008d42a4bb195c32a8e8d9c1252b474647ad8b0a0aac92093c70f59373e6e791d883af518492e8cae83a7075c0e956ab808a5aaab66c179280709240d846e7a8061b9ab65c689253d5b2624a84a483a7074c01656c7875e06d2b62c73f075e1adab38d6710af5311e0ec8c468dab128473746d18da21b542bd56b18b1a5ac2b61c5ab0d1a15eab60c2ef28fd10c641d8886813714e429a809b0bbe10c26cdc33b1b355afe3a2968cad7b028c92856bb907a21b2749ce93094235f215fc04b057d18560518614ad73028c06356b7894234e2b5ac4a11d115acea9782e306014d769ae8408ad6310249ae96acad5f195424656ad8caa14d429b848cad57028c01656a9907a202ab53c19109ad36e629c85371b7104a6094802cad4b4874a5253ed80b6104215fc20126ed071690b8099057e07143a6408381064b6a67dc5a100b21fec67d9207284912e6ad893ed09715a8e3a392ec85db) (ReplayFast.packedGroup 6 0x296e07592209493173cb5f4a27875a4fc250cc5ff1de9278e124943090e7551cac1485f8492572a417c3a707462b5a37ac3ab2b711bbe37a86ef0e4d207e23392c88f8308ec28590748f7f145c11d93968f771eec7b3803d211d1eee01d80431f6d1dc61cb83851709178e2f085e30e4d1dbe1cf8b788bf716442fd476da0763fd419990128ecb1a2ca34476195a63c4c6444133826648e23acc6892c31181e38e870f0d7517f6b3d95bd213215fc84b45fb8086394a2fbd5532395153eabc8a9e89bb09240aa81b2898f2c3458884d314c512fe24c84a6896b2a0c8ff44938b6a1a2420e448b899a2922235ca1914b511a62698a8681b7038406d843c8867421c34f908a881f060c20e435394520e3451343058b22345a180c1790d12131a176c23b0a16152a173c6030a2a3bd2172c1050ba245d20c5c391184504e612295ba824305dcac440cda662050205ec6952b6d02b68c196d51f6501c636b83cc801f0664190400788a6113489480712262003c78b8421225a449c2cf80ad225612bc05e8007082a103c005845d087213740668831091d0336229800f1e2e108489380712262167c89680ad225612bc003840f02721f04b7e400788a604e48648121000e38246fe844d225203340538233002a003c78b932b101e1f0408896ff011a05dc14841398242001c2298e091bfa113489480cd014e08cc00a800f1e2e1084893912d015a44ac25782e4819b02f40908453001e3c5c2109127225a02b489584af00e244c42cf80071c1237f42269129087a1174235840f0466203c90e87a910d203348648139009241b414f8d84819b114c0078f170842449c03891310b3e44b4056912b095e113489480bd087a1174207880f0f8211d423980cc817b11342299129017a10dc219800f1e2e44b403891310842449c22a85f7225d02f62268453225215a47048007001e3c5c6fe812126561084893912d015a44ac25796f3046602f421d801503164324172c753243604e20c5d2e702ee532209cc4531c12001c0078f171bfa0484995807122621084893859f225a15fca6191170222069404640bd88a6113489485f121e2003c78b8421224e44b4056912b095e01c4898859f01790486229800f1e2e44b403891310842449c056912b095e167c22a912f089a44a427980ab0b9210ec87880bd88ba11cc23a82e7081d02b622980712262003c78b8421224e167c1fe912d0afe001c6fb8e091bfa1154897844d225213ac2e496f321e2510c12d82d7012644d434f80ad0376088405593ef087615c422e84a1093e404425694130072103c909880f1016487486487c10ee220f4434805f2a5e135426c85bf00220b9439c8139031602f2056c453089a44a422a912f1bfa382400384eb2de6510c89a85c921e201c4898800f1e2e1084893859f07fa08cc99580ad087e10e400a8475011a05e491e81a5093e404488b8653292e22146cd40ad88a63824003800f1e2e37f4226912908aa44bc27596f30466510c9b885c9084215a42b885ed093e504c25f92e70e4e0be408886510601003e038800708a638246fe8455225e11348948075001e44ac27596f32886109c233843b087202ac2b889e30465003e22991350802121c2298071226215fc22691290caa003c8938dbd08ce44b4878869f00fe43242d082a5292e487a03fd25d2635003e32a845300e244c4007805b0b3e1004018857f089a114c89484dd0b9243c412d80930bb2217c3cc88070eb2122ca52400f88a601c4898805b0b3e195420080310afe37dc6fd844d225202b425a800f1d7a117491690f104b6024c2ec949718ba1e643b082ed05ca4f343ac82a5104a0474748807e801f195420084870afe203c405880d0f52219c4168493001e577c3cc90110bfa17ec92091dd20da483488b40ad9d4a5292038c45308aa44bc2269129084a107c78b912d224e016c03885f1015a48b42e4950f08ba137489584af0822202c41696af08a644d2038c45308aa44bc226912921e2193c03880ef02420d4c27593712de60be4182435388a6107c89390f1024243242d3807101de193c2128f1700b644b489584af082a0b9e40787c12d650486229809304b6107c89383fd084a3c5c02d8031225a001c22a912f089a44a409087bf101a20bc3b38759022a0b9c26e84eb225644d425796ae85cf16bc327841f224e109478b805b225a0b9c93b9589003a10ec21f845d0ae2598c2089669095e127c89542e79bfa382432782e705ee0bd4130841f224e109478b805b225a0a34a0983532462445c0cc8081054e41b42348015241511a6202843f005a15c40278dee86a708cc05593ef2dee598c9498e4685cf16bc96c927b003a01b403496f7046613cc9f793712cc6495c3588e46824301c4077864f019b5bfc18040718bb2024c16b825b08a6107c89383fd084a3c5c02d8031225a37dc22a912f089a44a406687610eca485c90e81c50e9a1db4a978eb9022a02f417183bb03ba048486496fd0b5e4b641a98411282657d4257868f00e244aa090ccd30ea60b9417393cd096612bc5a3881f03be04821a9c00708a638246fe8455225e113489485af24625bec1a9927a819b114c327841f224e109478b805b006244b40038e091bfa1154897844d225201fc03e81990322445c808827d20da0a748649231019a598c9f7823300d2)) (q (ReplayFast.packedGroup 6 0x101c8388f9d223a25a418249a9816a38ba4c1c403080e44ac25791269303111c7cd49699c5e0a6c16982d9219643cc96e914092b7089c393495785b23eaa4a9c20502cd252e08889478c960c1a4a1c68b06ed03d60f4823701e90b36166802924a2250a06cc0d301b2260c5c2895e928710144798407094615942b98d9e91e750fc479918f089a3eea48cd05b1232463c2258fba926b447c199917881b3034406c88c508ea260a479c44511e5246622184511f9d23ce2298fce9197080406148bf8b224762422c58d19a9151638a870b0d6d0b3620184270b76193c16689570aee159401485730ada006c20286110a8a2e14011894b0e76186c31e888110b21ddc411963312a611fc06388bf287e090c06980fb089a4e222a2c5650ae618444ab85770ada10144a1861d108a11fc0878953115e1ce42828544908b250c2b285730c22255c2bb80290ada006c20280c7117e22bca1f95610bfe254c293895a859b100c21382cd0aca193c2b98611080a0c1c08788ae903b169cb1b42cd902e100c213801b2416193c7c68995005215cc16680230a0a0c1c23f881d0c064bcc4fe481d880a50fa40bc029003649b2175c61d2c0109361758475049a273440b89bb0a42260240bc817136a270412689cd004625a4283842b279e4f5c40e881b1352211442888cb07a62462465c87f0dfe0bb240bc2eb049a4dbc4e642eb80460c0c175847313690bae40b89c1119609140118969080a101c4a380b927720bac3b982b5103626a49e78c5c902f27a41268527139913f612280fa849b09343028946849b09344e0851309fa2714397893526a609344e085130e5e152c1228481119513f612689c109fa141401189690c3a205c79988f2902f205c48c815925f113f6318824d1382205c48c86db09fa26ec28489b7278e043c75c49b7804625a430e8e471195093640b89190a52205c48c86db049a27149e385ff102e24644db89bb0a1a10148e0842b08e226d249ac405080e1b1468b48178db6205c32593c6902f24d440b8c57150611ec4e24c57938208ec3978519004625a42028407136a152c428885310361e3c43a93cf279a26ec62389a926f21134a3e4817926a270411d872f0a32077436d80290036101420388cb018a22bc2a5852f10a6311c3c7881713512a0e011896927ba11d44654935926a11f44e24935804625a49ee847f1195008e011847f126a24645c289b50046270411d89470a2a12044e2861b0c063bd249ac02305f6008c4a38f17139a27145c289b50aca15cc307824b080a101c49a931718ae311c0e689bb1e2618042b68405085618d474090a705520bbc541810f0595315e4a389cd138a1cb430d89a928164a9c43d89bb10ea13f42828c569e2f008c202956f1376251c5c289b505f6271449a93171f1a3c5c17786030856429c883810f05a63f527c6c5650ae6184278bc4052ade26ec08886030856438c853829d1e6d3c4e98b89c5128e15942b989cd0c1e18040888f131376148c27e4f13926a271486b85bb0c693ae620288ae9d4b1ccc069861b0b7a4d82748c6010c363bd2729c36b052d391e1228ef49bef100c20385370a7223d438489ce9b374304155968098af1804a3e4545a9d21512502cc5714061ce45024c578e661cd44fe4a8387de0bd4ab5823293031014203942a9027186cb2740238046204c23e89c0849b1d241264817816e4de2409c81313762a0c40b872f0a42273240bc8cb170a26d45418505048a205c4e4854a902f205c4654813950614144658245170a26d4069842b130217d44098459102f02e44a348139026205c40d88572a02118a4c0cb85136a10ac46580290ae6006c2028947018e24d498b80b910e63f5413482d50c0a26047c6933913992a0e01189e98052006c06384050c9622ba4e4c8570eea4f824dbc51f09f9266620184070e1305e42624023804624d227dc6892ba9008e5c289b51196008c27d8709138a27343968405278e17fc7988f3728b2111c440877701f11c264e284fb139a1cb40118b85136a186c2018405080e2a0c38484270b7656942ff86350c7a5a8c4dd887b0a0a311c43a947d13511c265c2848489f72e1420284070e1226ec36684fb0a3a1212384c023138a232c5c289b508061c2454187471382109c2dd899925391d1e3a188b08e1327145c289b501a626da011c9c511962e144da80d300ea008c38489cd0e8e26ec4dbc9b7138214ac48c8237085603f49b29388936f091407e877510ae4d1c4ccc5052c111d1e20284072ade1b3448c84fb0a0a14744e080b713d11c264e28b85136a186c29c8403080a101c39689991376311c4d483e50d8a315c3a38709139219f433f9411136d315e3968c56933327145c289b50e5a186c36189990e8e315e43b85ff0c7526664e289c90b7a18d23a3c72d00ea2e144da861b0a72101c3a3830118ae26dc1d6899907ce1a0c3844b858c5a2e1262bc72d080e0c044db853700ea101430d8c57138214ec2128607257a1aec2ff92570cfa51644cc887910ee0f9ca4087091a2f26a43618c5d988e26ea62bc0d3048a03f43ba8857268e4a1ca0f8505137613f448c4747880a101c385870f0e8e1cfc5c289c1139a26d412280d301fa1dd442b9347250e141427d89ba970b100c20280eb08dd2a0e46588f300f624d227ec1cf09f90bae9f08c5705d5) (q (ReplayFast.packedGroup 6 0x1014114846f04421c54281801b07ce19f423f920f123e246c4928929117614d4215872d0c361b0c069886310464e22011c52701b2000c06b811f2baa100c20384c50442101438a850302d2006c4cc84fb099614141ed802913f227d423f88d527ba4e04011897287b7100caea871d080a101c262822908de27644ef847f119e4f749c0802312d500a611a83e708fe00a208fc4032baa1c742028407098a08a423782210e2a140c4cc88fb11ea24045998527120d035e23e80d68053101421587bb038614d41fc80d51092213441087f70ef64f3406988c311ba22dc01440d7800603641ed84032baa1c742028407098a08a423782210e2a140c00d83e702d2266427d850507f20f8c11a80d7140627dc4ed842b0f7603544248843104221449e6854b12f61cf401140d782d2101426989f113aa10ac3dd81c30a6a08d41f383f901aa212442688210ef64f34069897705f6236206ac1c304ba21fc2728703023e52445a3883101aa035c00843e384ba0fe420288ff120a23ec47a8df70e6a08ec0e1842b05da1eec42888430eba139406a80d7023e1d54a4843db88fa079620195d50e3a101420384c5045211bc11087150a06006c1f3867d133213ec28281e511fe238448288fb11ea37dc39a852d0856241c36194730fea218c30f88e90046091c1c683f483cb101c0f284d31242093610284a683cb100caea871d080a101c262822908de088438a8503133213ec26585051406249c4fb89db048214b40f2842b1412214442e881b10861fdc9e68c5112f626c401183cf258103662bb85650ae615b4394824d13da0f6c4f284d311ee0364462891c81b327944f7872b0a0a1014203823b01b2311c4d581c10d8a3ef44688481272e17fc4f340d981b227921edc9ef0e56141420284070a52146c48e89e10d86070c1ed88d1046e02dc76e86e70bea1a8c33884a72b460d444c443db93de120c4f38b3308f2273a126c72913de141412689e50a52146c48e89e107c6070c4e7842b16664a6c4f3884d09061e54a3d88d0849b000c39485050aee15942b9856d080e09341ed8725094e247409b815f0fae23dc3c787ef23a624da1edc24d048e27bc1848505080e26241ed89e109620cbc19a84a7112a08143fa891d0f264a52258c9e113de12c4a7193150702266a394c505080e14b42938521094e24744f289e1026e08ec0e190750e7a093206cc0d913c11c960b192f88967100c2028407236a12bc8d540d993de08ec0ee8407094e04dc0af8a4301b10f8e5c2847908ee25bc46893dd13cd08e68c684af23090796120852d28c62822014cdff0045006e20184072baa1c344cc84fb099623bc4d284d3134211f423f920f0a4e268c4638915134e4e049ee802312c5000e001832900362664014401ba5f20f8c0018405040a006c48e84cd1242149c23e8929278e249433896108037000c00d83e28057422c87f82d31f65006e194801b040a00ac0b381370a0a09341cc873704720fd43f887f50faa1e4c75681e50fae133439283db13f10f8e00183290a0a00ac00d8405080e0f8c1bf92f9026e08140b3824d09660eb449387290fea1e4c98581e51362311c4fb4729a68a565cafd8a0314121ca445844b38652006c102802b02ce093409b837f0a0a12cc48e82392d2a1f5e2028407261607944d58c4713c112ce1268505080a101c259940d122a08e41f887f50f264c2c0f28997188e2672259c24d0a0a1f743eb87930fda4d1439284b303ca24a41f9c73107e51c9628286f91162148449089f103cb08e40e181e4896709341ed89e113f22674a0687d70fda4d14acb89f10a52247a1edc405080e311c29183da896315dc2b285730ada23dc4f089ef0d8653821f1c003065215dc01588c507c60c8c25889ed0eca0f7a258c405080e12c425984af236e3f6c223919a8967100c20291ad1f96111c8c544b18652100c20284b109660ce48b08fa5088e4542259c403211a3d9422990a10df60f7a258c5650ae6101c25784b1067242447b484531b3e42aa258c405080e459c7d4844722a90f8e0018403080e0f8c25984b106721c92258c403080e450c257913887c7000c4f685730ada0f8c2b2857711ee4c544cd8405049a0e042589116918b081497c4725a23212bc88e44b38806101c83884af20dd0f8e0018329030e00a697c802b0036254a001c505080a4be4102802901b20d2c001913f1f42111c89a4003a5f20814282802901b20d441f181370ae615b40af85650aee23dc48e84b313da1ae41a58407000641b47cc912b00761954a4682d922661c1637d8e98800716344b486550cee4b0c44280031cb912ce11a8505080a134c4f2851b0a4e27844f781c30d861cac9d895c50bea1a8cad143e3a5f20814282802901b2057c1a8834b09f6100c20384cb080a0f8c39284b19f2e111c88d43e389f6100c20384cb0e4a445a06cc02b0036059c4cc8988805315dc0158029003610142038981069639644898323064a58ec623898b07c6070c29b81370806101c4c189b50116231411b80d903ca1e34259875d09621c148c343e387c60fa4011895e8e0b100c2038fc713524272259c8430a6e12bc2598704936b070c98f8991049a1cf43e04983880606ac1d6842713265694266847d132126062028407130626042578f9d088e44ea4c0c403080a260489b49698052) (ReplayFast.packedGroup 6 0xbfa00cc51d003226fc065882105f65a84013851d00320984065882105f6235c121847b13a6034c49c864f0ade097c131861300ea4a447c48773088a206c42493a6804f147400c82610196208417d88d7048624e4327864b0ade11ec4e9825f004e15d413190d700ea4a443ba843d2d421fcc439932105520fc2410c56f0a3a032c23d801913a6099413089fb0c360c1c088810f1272208411f88fd10c6051c1bf8389260e267a431c0190a3a180c4fd48218e761474065847b0032274c30d856f04be098413192eb290a1fcc3098877116d15be28e8951003322ec065801901be4bf430c810f02220bec2b78955128a1ce41239387269e52143f988770c7a16ec22a88208adf22ec00c80cb04c2098c087811105f611ec132825f0ace009c2ba856f117a270c21e86110c06218c86b85d10d32389c43983f9006e0a7413492c30cae433a45ec0cb0032037c97e810f02220bec2b388bd2bc6218a45ec0cb00324e1c3f98877269e1cf445d80df25fa1864087811105f611ec45e863d004e15d421e85070a2a144c4f989232ade281a45ec25f0ace098413185bb054a0aac30995e320a522ee065801901be4bf430c82fb127624ac49982471173180ca4248b58542413a07ac26504c202f42bc85670aea15bc9838943120500860bc966880330c1c45a89331172008412f826104c60064327864b128a03d404690d72d42184a07ac0f504c2098c065862905f208a410d89450c96193c499825f004e006445d90d70362232c30948bb81962514325893308f626cc122825f004e15d403a92910eea10f4b508857017221cc91482690a9625fc39a83af138d03d61308263019618a417c822904362514325864f08f626cc06989330042097c013857500323b9c828808d036610f4b508137017222bc914820501ea245a3bcc7390c361de49f048b9919222d645a8306916f16ec31e48b5a69e192cb5080cb0a0a11ec0138575087a22ba458ce2507ad06fe06981be912b186c5c4487fa1b245fc14f908890c7097c13184068f93034c3e4485b848632ba426c26504c2098c1108223276d1476065847d0a39212638084629043097c13087e59b36444c76247dd9ef23d8414e8ecc8f9b1b14286842b2741147e12196448a3b11fc2ba847b004e10f42b396a10c22147c3e6851d0a561f94410890d01721f72410c47b016e08dc3ee8949129e186c069842b27751f9645e88b901761f76301847b1faa1f7421588cd1366090c4108c288fbb11ec4e888d32dba26e228ec7430a3a1b3437e47cd8e8615d4013843d04ca098c46d89d712aa483c9df8923042e536471289c313e626bc28792028a3f11ec3f2847b0fba1f3442480b91faa147c4ee96dd1395147e05c847b0e5a21344d9861b01a6147ca038916909b4f4c1218821819e521430c92fc8a3f186c069842b2dba4b5c4dc823d271e147c41088f09093233446488df0c362f4c95394851172234c11f938f0a3e22d4410c70b25d91f363ee847b117a25244ac872d28b2220c3fb87cd12891f9646d89d71386255450380d327a51f7630185ff12b1120e1d0968a88f703ac31692fc8197032c181847b08fe25d223dc96704c2091c3eb938712221fc4b25934f0fb2144c283897d12e20f541e9938312ba25944b687e5099e1334b0687dc8197259c065847b1182090c23e89752c964d3c28285150a26141c488897d12e24e0c0e7896d269a133c473447b88f6120c4ba447b92ce009c2ba934f0a2a144c283847b1221032e4b396a1090625d49a780cb2d42120c4ba80270aea144c283847b92fa25c423d843d2add205e2fa86388fcb259c130839707320e043eec8e712f25a3c4b047d78a2a4d3a315c62b05f11f2639b81be8ddb139435c868b07611bae37686ff0dd5193600196210c991eee18d83cc8d8f071c36383bf05be1f143f240058cae001433b479580821634957475d80061c54b41935e8eab091c30d85488e530bbc17f47259572180455e46e78406028c61645b38c5216ca36bc5a10b0a0a7c2e1461f8e7a06fa2e2c517116515de00186d30dae17122b9c23b0a2a02dc07b456d8a2e1ba22b2c0eb01c20bf22a4c73b26f5149e841917705aa43e227dc245277913963a28d2489631a2c25844cb8f922172259c37f0d7112c639f86b4880f3b24a5a4405a3c63eb2201c1c30a1e383a1fcd1c51fae465c2268fc287c708fc65743db827a4a52176c5832a72167c99f42cd8df6246211cc52d095107967f790070666403a0b4d0f905a63eaa08fc39b074e264a06cc2410a91035e123872f278a0fda06ac8230fd610acaf28c3e8007000c1664029870657fa001d609102e000a011c2210365000e98b8003004615942b986110006192c011c403080e00a401180d5089a035c7dc40298806101c01484b3088e3f642578fc881af12bc7da40d58806101420382388047114c22280228053100c2039199095e4622011c403080a101c7e284af1f99006e30d885a8007100c06c95d50e3a101420384c5045211bc11087150a06006c1f38169133213ec26580030a0a0fe406b8023140a07941f181dd046a14bc0148a0313ee276c176842b10a21eec42180d4805308d40ee8405080e140c1fc84d313e227544fe81c30856186c3dd80d5135a21341e8879528422642011c0d701b2008c29395d50e1a100c20384c50e3a)))) (q (q (ReplayFast.packedGroup 6 0x264418888470ed626742a984a104ba368c6d984010cbe369434f89c30db61bec3398daf110a175c3ce400f801e0a1c19dc32924690ce6009927a850f003c19488470ed6156c19d8e572a72200c3b4928f06fe27c41438d1c865f2364456400f940a0cbc19c804706520dfc0078395073a1c7c38886b709b2396403a81370a7614f42a08b4118ea3214645823b252a1e443ba94f7252229324f3cda3095e1fe226cc991040a0c4219cc00f0672338415087f913220c4450284a11b460e741cd837f045a1c4429f821f0e3e27e435b81b715cd0ce619c82a71a39003e50289910622003c6d989fd0ff212846d1837f0e2214fc38f89f90d6e12bc3518bac801f28141978991062212844fe837f06520ce474b8ddb29ca08144fc84af1cae164402184090bf6200c3ff8769107a003c68e80471cb2061c26c8f8f108e280c6bd8df2865f0cbc4f38e1893fb27f4502ca051b660cec6aa4a05866e0ce46c149fd86fe1c7c38889f90d6e0dfc38f822d05020dec1978991062212844fe8a051b4636cc35191e5045a087c0c381b7084636744e696a92595281619483391c3250541e08df3140617ec72b4a0393220c4416a8ec10df6355a4fec37f0e3e08b4140837b065e264418884a1026e0ca410f8847061a1a9c50183391aa63a5c70c81272a460c8c0c381b70ad6395c75b94c513fa39b2501c8470d4e04dc1868991062212841bf871f045a0a041bd821f1b46348c6c7804b0406049c72c8323030e06dc2b58d991d6e53146ce89fdad764b2a4fccea7067236924fbd31d052d27d66198c350a1230ea4f9c34b2a4526b619a9322850f0ab40198081050e26b24f8ce311b06063c68e49ef93de010401b8cdc93df35940198cf893db16bc023927b005a0b8c04782c093c314fc2a089e093d3064c5c549e78672363a197c32f065636ca4f2c8271c5127862d6841c936f08c4116821f044e26da4efcd1d066633b24eec27d0ed5276e2a992b093b3541422049d78c8e4c0a4e1cd21061a270a4eac0410199274e4e689d1883e36724e7cd0d19ca34244e6c4af0ea5272e6e58d09053a52fa4e3c53b0a7e23ec25a49c58a7a14fc4d094d7134635c24e1d4d11a4526ee32a86571376368a2ebc5d70bb23684a818d8a938314fc29e8e0329ae39c24dfc53f0a7a3844a6b8e94937752b46c749b9822e38624dbce231a1a063c6ba49b58322064c6794489850212241528ce0935f0d544d7496f847e25ba4d9ce05095e38024d8cd53066634aa4d7d3cb0b2a1daa4d6c05900cd26ae0ac92aa93530ccc6c949a782da51b24d2ce11066a3b024d1ce97067a368a4d0c9a11b0635541998d5c93433aec70c83311b65265e2b885630c2126464d08991132d2686221844908963944a458d3093234f8c4c84997932e38ec7408451291634da4cfc0131b5926762c085851b65266e32a8657133338fca568dfc932f113c2248e3a932314f42a092831322394422a8d309323113c2288d4c9317141c950456d8e5a18042b64989ac460cf4b0f49839eae0cf47b849819fd60b4c88a497f802a0074054808d035a48124bec04527ed25ee28988b292f303a456f84cd15b103a626794f081cb0394074890692ef1644a8b468d8d1a05f4262497597020df24b9d05705ae41da4b8c2d7217525be0b6942e92db09249a68159004525ae39c863c92d317fc5c449678a2224ea4b2c4950989258e116823100e5258648081b080d701bc035495f8b9a171c2bd495d8e723f42372c72d0ce20e6437293a929cd256e28992a092b3247c104495381f61c049e8877292a34dfc95148b98c3622e2376c5cf0dd9253e1d493f092931cc430295aa928b1254a1385212be524de49b94689277070c9ad95952b2d24de9af929312264e12274c1c3047613a2499c24526a11a3626194130d1a0c8a495c0010016050a06ac50d0c360352173c23b05cd086628d85510432509a494c51314311ec63d8881c924f16c4b3344dd872a4d2a001c00309b903fe00180fe924b000cb554923800659c2368c0030da1248600196c283a7000c0e9491f80064f6a48ec0032d05246e0019620922f000cb49415580060552472c00311c924560019638835f000c0d749138006522218ac0030629244600193a4920f000ca1446238006188a44dc0031135241600192968d93000c3644903800647d2480c00323e523fe00191f6805b000c016457b800615ea371c50d0c3617fc39686c301aa229c37148fb97f609a447bd4a1132523d6b3a8f728ccb1994276849e91e3113422990da91df1a2435b48e985aa0b647ba48e79eb60b5c82248e1a18e0b4c7c2486380320b8c43182fe91bf431477d8ee891bb173c34494c691b73de414f8fae844b08944ad48c38ac6230a46cc2a119f5235e366919483af091c0eb47bb83a21eea45fc043117d235639e9632841b16d41064129825e04a2469c5912149020e0ba808291a3091c6a148cf8d0a4d7a466c73d2b99232e0938d769193000c17180192631017629a805c918f0f9cabb48c5847641d207bc24501ed230e2b596069183010c93748bd855657821ffc25b07fd22ee11a928c833b0e7c0ce48b785aa3c32431c01905c6120417e4849a266001c7cc48218a0e3bd227dc73909f515be344935e8a3b0ccc32b948c88f71d2490742fb80320b8c17e40cb839e148c9a6402785c6) (ReplayFast.packedGroup 6 0x16c0088491091e2b8c56c92cb085e196c39a84e8821b0994194833d0b1e195466e810d29b63562086c05b006a203c3d4875f101a095c1fe85a7053a1e6414491d90ba60b8c15b952b1ab5014e40787a90ebe203412b83fd04ca09f41948991062204dc10289a91cae33e46fe858f0caa00d402d95231a620c34a5d8dc50b4e0a743cc828923b2174c17182b72a56378a007cd990802059c670827f1b4612bc13e8d8f1b6626ec006826506522644188957b0ff6487441389cd1bba56846c388471aaa52ec10289a8801b10040b3827f030e014c08d800d1b66368c6cc8ce10b1a00dc20487fb10061ffc90e88270ed220f44e6833a801b08b410f81b1030e0994194800f1cae33e471f803500b612bc32a810d259620e44209217243a209c3b489cd082a12441908dc50b36003413483630526505417182ef07760aec6f1410d84ca0ca434c8341101e1da41ff810c86831a641328329139a04366718dc4801f08b410f81b1026e061c13e800f0086164420487fb0ffe487441e810d1d2e0d0468e84af1bba4b2c3e9805b09ae1cd444884150b4a1aa2086c591008608b410f81b108121ffc41e87fb243a061c1328329021a34244e792cb06c61a641d9410d8b22010c20487ff107a200c3b487fb242e05744c88311040a04dc0c382650652043419082ab04d2211c24492cb1b960d8ca5d941525b2007457783bb05c637946f492cf1a75122613283290d3219bc34e848919c6372a244c7ff107a1fec41381870a7e12bc248848d09ae04743e08b208237059c029840b030e100413f827d0a6238646c78ccd1c0a277c6fe89b30caa00d402d957b0ff6200c3ff921d104e1da441e841508221244246807d2596135c2d185a501a6046c08e82450d3a2d1c27092f480a7059c0c3840104fa122436b805313be37f408694048daf395c68e810d29c9014e116821f036205740c3805319f238dc26f83ff0ed221c420f86d680a7163c132804308121ff490880530f720434033884713c252ec6e347b99c9a33f44f086d7908e1a7c36b40538086102440187690ff6485c09b87b900a6336467e841f0619014e0298043021a02040338cf504d2211c3fc841f12c51fe613283290a7e150498d8363282a4b641dd83c105c64b3c6f347b9803a26446f283108913059c0c3840104fe36cc6d18d9919c21fe401b957b00b21fec401921d0ed2020424489d3108d175e2eb8d228e0b39b46a985d793c20c32200c1671b4a10046ba85d7030e343472187051cc6043601a810d28b51c167218d0d006a09f47038265065214f42a0945b0ff6200c90b876906420ffc15582691b9a211c1b194bb282a47a496c801d078215c41718deb0882222473a45d784fa381c2008d75024e2644188820504ca0ca4af68d3f1c86114ca8d8ea282cf175c13f84a704fe099413e832913220c4410280470356059c72c81151c32363c7028dfd0caa163c021935d0921175e13f826504fa0ca44c883110bae081402381ab1cb2381c21089b28baf175c6ba89c51a4212bc2118d688baf04dc26cc27f094d1006753833d1b49043608683ff806a016414e80808677332432a89910a621fe44f3805b2596124420884d700fa1a7408d811d01a609146a2427f93220c4424384a113890996007827d1bea38c419d8d93067a3584093827f06522644188822d0e3e09941bd83230ae20ffc3828e2c87ff003c718833b1b260cf46b0899106220ca438f827d1bea08b4132837b282a0eec102821f1c3614f429f94d71c4236fc2008ddf0b1e09fc32a82d508a634b4025952326ee06dc70f842307fe169c70e4265801e09fc2d784011bbe38c419d8d93067a358413e8df5024e163c1328329046208b4388821f044e1c7c26c83bb0d6e388c4eb89c71c5a06dc2ec8e1b00ca27b402187b9081113664c88311040a0f5a200c00f1c620cec6c9833d1ac209f46fa8329045a1c7c1e0941529ba0dec2b888a286770cec13fc00f0652136413f82791b2509fe13f800f1c6214f44c883110a760cf4a7d8d6084ff003c71888470b02154c29e853f04fa37d4a6b8e210caa10044c883110a821b6c37d8e2d04fe364c12b833d061a34b47c792830ce6387c52b888484ff003c70d899106221bec71684d9065209fc2298d2c89b3003c26c899106221bec71685610bae386a456c025059d175e29e85410872111470f44d98ac2264418884d90b2e175c103800f0a7a150432fc4392b45175e29e8991062214ec29744d9801e38c44c883111b260cf46b082050cbe166213ec27d066a003c718827d026e0c244d0827d066a0c24194827729aa395c6a9845313490a1e50b8a15099a286a13ec309001e09f46b089a12d32348213ec00f09b209f44d78d9284fb003c4c88311050e1364456820509420ca413e8da31b4a2364691899d1b32163401e89a913c2175c6ce49a9802650224cec27d13220c442508da3035633846cc957b0ff6209c71489d091b309f44c88311040a197c6d7853d0a82366422292831b4122b6718827d1b65175e9ae8e2889b30ccc4c88311065208140078e31061213646a9951913220c4437d8ec108a6395a26cc9910622081438c822700961362143c00f0ed60a1c4d48e30850f0c3418482870bae26c232fc991062214ec29e95108baf2644188804b040a0ca438c822709b30f5c68d83cc850f)) (q (ReplayFast.packedGroup 6 0x59c6e28dcb0caa542c4bb411b8a7e14ec00682271326528411692a313220c4410f81b1094204dc0c3869f108e1a7408e8281023608c44f389910622128401a945b10061da415b827d1cbd0ade00686552a5a25da118ce3f095e137a08dc00d132214ec29f853d1882310c59781c31189043609f8351094e08c408e899106221284a56810d02360adc6c7411b801a163c14e8167060a06446b2410d93220c4411384a1023a046c08682b79aaa36640c88264821b089c08d89910622128415b81911a4235642d789d72a0e043215bc9ef044e14fc116821f0362150415b8d211aca3564a2d931b100635a43b4827d80b6193c13e42b7a4760d641db411b93220c4429f84a1295a121c08e800d0a7a363c15d8dbb1332163c0c8811b1716211c08a85af093e193c13fc5630ba108c6113811d001a08b429f821f0a7a155432989bb0cae195415b81b1057606440b38231093e04545c5899a846338146e58363076d089e08e800d0e221c7c11383ab04fe08c435985550ca626ec32b86550b8e0adc15d819102ce0b241a18e04859314fc29e94ad093e52bc6dd42bb8a7e14f469442b793220c4425083471c0909fe08e8c610b9e0b246d942318d321c7c272823084e726441888da309423552118c11d001a59dc6cc80350b1e523433b888d0f5209cc14e8dc5060e1ca46f1810f05a634c2113c699001a2644188853f18c216ec2e782b7006a0b242c78227133619dc442888b111a48743c18767107e1ea4139829d09be016c13f82bb1aca128471f92cb095e065420a84d5188a4a842d19654844f1a642e782c90b1e00d4006945b25861ffc32988670cf6218c4af86db05fe264418887230e3208c4116821f044e0f641ef82c5040a0be41e681b129b50b260068e57060a38bc14e8ddb14061ca46f942bb801a264429d8541032224ac5588ab715724a7403e42b7823a00346d989bb052759dc6cc4289806a3a6a13fc18704fb01f4138c0ef060d04fe10f822d027e04746c98231044e09c44da8e2284e3386c0068591265e3884a568e3104ca37d209fc231045a087c1138d61027e388a0b3c035053a51ba09fc22d043e06dc4c883110942388408e8d9319e600d4006853b0a7e14f47188e1b0caa4b0c4bb94a10db6058c297411d827e04740b38e3113220c44118822d043e089c25094ad1ac237d47118e1b136a09962c689ac827f04740b38cf3027e08c411687110a7614fc10f82270e3e1adc71184b504fa09c46a48e1d054a099442342718e3e047438881670d6e00344c9827119e509f608e81670a7e14ec09f8227046208b410f8e2319e600347c794a1108e099470e8271844e08c4116821f1c4638847188e1b094e00dca89834d0ff627946fa426593c2004c905416782ce04fc08e82650b2a09c413e944b136d09f6138871f023a059c09f800d045a09f41bd8dcd054229f453d834906b6381a13ec11d027e059c13285950e3e1c4435b827c84e309c408e813f02ce09942ca871f0e221adc29d853f0d4612d4150827d1bb509c609f871f023a1c4435b8167001a264c1aa827115120a8413285950c9e129c98094ad1bb636ec6ac87951b8909f6327930084e306644db42658e3e1c4435b88470ab60ab47c7818f1511059e68e811d001a1c4438f86b71a1a1a8c4c9816719da195c1aa89ef00a5059e0068d1d0d460d244c9413f823a08b410f81b6823b0d3c4ee822d043e06c4b4c811d0d320ee208ec00d0e221c7c3598992823700346fe8e070d3e5962086cd651ada11146bf4053801a33e49618d1c801b099400689dd065208b4388821f0e3e5a64ac086b303620ee2008c53f0a7a33b4a6b8d08801f37c440e400d89b2003c006827d065226441888137040a26a40088d8f1b3a548c2eb401182ce1004007800d0652264418882051352004468e8cf90f72163c0218d028023003c006832913220c4410289a904ca09f400889e11c0239b471b95231cb252ecabd8d35002a371c401829d0f52114c1388e692966379a008c00f001a0ca44c88311040a26a409b8265045a1c4438f88470d660c340338281076a0d641be8e832a46481c69888c10e09003e006816704fe099413e832913220c4400780111c0a27144d18d09040a26a4a918e59006a38fc69d801528b60c343fd88032976481c3d48dcb13960a741718271059237a2008c16708020034007801104fe014c08e89910622046c102810c823b211c6ee8cf88237004420089cd04fe059c006800f00a6099413e8329023626a46fe94bb1b89046e008840104fe059c006800f00a6043672b833d1ac9014e253804328b61fec41389cd095e099413e832913220c4409b82051352014c32a84910016045420a95ed0aa6211c0868ced2976273a086c4af0086516c3fd88270caa124400584150aa6211c08e848d0ffe20f443389cd0b22099413e8329021a065408d94bb199a04fc34c89c6827f10542d285a3132214c409f411b882a16942d189910a62332c693811b027f135433986c30e5e36da08dc991062214ec29f867109a632b437d84531bad0436257853b0a7e2b8c53592cb0d3a1f02029c26504fa386468e8ddb1bba52ec4234011801e00340b3921d0ff60044a4f80528023202c41e882d101e1e1420084af001e095c1fe800d02ce264429d853f0a8226840868d831a3a04640c88033027e) (q (ReplayFast.packedGroup 6 0x34972419f801a49320b3c00d252504fe0068904824b003491f4123801a48ba08ec00d02450436006812481ef003439340e9801a08ca066c249294e06ca045cf351e5611447684067801a5a6caa84053922e1ada008c3a52acd00360298011084a0034745808b002226441888d75061a34fc02ec10929dd00360088053084a211c66880e900ea00344c883110a7614fc29e8487094252b47538d751c0e0104a9c80670cae1fec40187ff2cb21f3c3c288670d4201741878763288a05ac11a8ca30f0e067a045c13727e5019e07494ad1d4e0994703405380a6019c04580e913220c4442380f7021a128469095390ffa4844008899106220424aac80cc821b03dc0088991062204240648203094d03de033808b095e264418880f71a420c342508d3a81ef03a4033808b095e0474423800d2a721ffc43380f7021a36cc34f8272821b03a4a9c88030f5200347179265021a0b4c610813f1d8208c46f9413f81d2019ca9c87fd24221ffc4338583011612bc006869f200637544ed86db25be26fa08ec84700ce022c25780e90ab654e440187ff0f0a219c074855b00821dac4238583001a1c4438f86b3023a3a5ca568e19022e050c4f484d11c620d3c4c9411d81d2160c006869f2cb237544c98653094e03a4006853f0a7a52b424f811513d20d3c6fa40f79a7652b46a98dd51a55033607480410b06154c008800d13220c4429d853d1d1a14bc31881dd0b7e1344066406781d2004402988470b06019c07b811d1a6a04346ce8e8d0ab618c402084090ffa48444ed8e6c823b108400840f780a60044210884700ce043407b8d9c821b03a4006829f060903de423806701d2160c01e84090ffa4844a628e1d0ffe219c186800d0e221c7c3598e6d0d3e37544c983451c01022e008808b01ee0434212853b0a7e1c4438f8847023a36aca8386b3094e32ac09b869f061a354a08ec8470e2214ec29f871f0d663a1c34f8caa821b03a404580f7002214ec29f811d027e014c4238167096a04346d0829f0086516c61087ff02224bfc2538e8710ce34842438dd513810436667884701d2003429f853d0ab61dac0209539021a1fec40187ff09a6064c3e788671326329c70f8345094e3a1c701848700b9059e2a0853d027e10ec00e80152992004209fc11d011603dc0088425030e0044423810d1a420c340d581670d4e04fa0b3ce1f1b5634b209fc00d2bad043607485830aa60034a9c8b8b29261fea045c9910e2214ec29f871f0a82325404586b706fe22cc638408b8a7e150429d8c950022264464b810d0e6a022c5278ba1048a152c42e8c710fee1f6a07bc45f01ed047600887110e3e047207bc0e9001a08b429f821f0a7a111c222842b188203dc653813f290e2b8209fc53f0a7a14ec65189910e221c7c12086b309ca16ec00d8ca481ef14fc29e853b1946004403a89910e6a134c07b8ae10116294a086c53b0a7e15040868c9481d3390c72b899b00220034074813f030e021c0b38e3713c2211c2c0869f0cee10c426d4167802204fc0c380e91cae266c00687110e3e059c26d884110761e1444386770cea0a4c2be858f0d6e0ebca844293830e00344c8822d0a7614fc10f853d132632ac65b815f095e35940d9837f028224ec64541679cae004434f8425108d04fe0748e571336004403a800d0e2214ec29f871f0a8204fc61e8c9515ba134464f86b70d6613941d5837f0b76108c64e8ba326c631cc71b8dc50e7608fc1fa8cd30fe2202c3da88670562163c33b413f81d2395c4cd8011001a1c4429d871f0a7a15042128421108e1acc71b85810d3e27fc09f8cb70ba610b421c8e3a827f0ff433b888511161e7441f840d09a903a600887110e3e03a408ec4250d6503a6008842501d1043629f854112f103a672b899b001a14fc2a088470b021a7c33b88872422276c08e810d01d22b7a086ce57108e1a7c008853b0a7e04340888a5c821b004403a89910219047672b85810d3e266c0068677110e48444ed8631002214ec2a0808b09090436069893280a71094008c11d1a1a04344c883111a3a1a8c02984a10021014e08e8d1d1a121954029411d821a0474153800d027e06641828e57021a0474153800d060a163ca38816700b6137a13ec65512ed047608e8ce11b4a04340068db313761a8c149427393765962118c64b0e5104360868d0d027f04746d2853b0a8204fc72182311bda211a118c591001a14ec2a085530556532c3d092110cb21212113c7a124222a9209fce430902343408e8da5006a043c69f813f0f4e2004a2d413f801a2644188926524c63a8a086c13f021a089a029c11d19c233e40218052844f0474670800d13220c4468e858f19f2010ca2d83050ffe219c00884a11a12195433c805306a21a6436d811d19c208b429d853f11f64a8ca8c4011823a338467c804328b61ffc43387fb0f9e200c6638cdd094e121c008865704ca014c02e93ae821b04fc113810d04620d4408e8db304e606446c14273801a395c6c184a70b222e2ca5689b8846304740068991062208b429d853f043e14f44c994a1030e06c409b84a1254636cc74b86d7095e31046218b2f0e6a046e0e187c0821b043409f853f0a7600341138993294208b495189910622087c0d884a1026e061c34f8847023a046c11882731b3255ec3fd921d13a6361a118c00d0b1e) (ReplayFast.packedGroup 6 0xe541d1899298bf0e84ab34c5daace301a62bd567153931462898aa28297056c0a5802c916322c41ef4c438532310c150829b19bd311e7818beb07122f7a621c29919de0a746c84c41a5123c7a61ed08322ea0aac7904c2d89a62daa614cc2917d60e845504c2987460e9c54a4c2196c629dc1c58b60983f0a9c14d8f00843f0a6410f440d87da1a2c206935e97a707c408547198e320f625d6c523087519063a286410d5e15da5d0c1592a312e56055802c971b434c1528f1e965f141c28a8b0a8d6b144c59746498c16182432486470d692e165cf838f18bd2e06a248b9696ef2a145cc838b170d2d1e4e38b9896672ebc54584cf1779260e25584a703ea13bc297431387be0f74189898294af2ec42878b0c93370f7c1ee899b14ad2cbe28c8b0c95cf43ec7d782d3210d2b860208f4891b7047c46d8395073a2b5246dc8db1325272e0be89ca849b09342974ad9a1a641ec14f915a95530a8c154904a91b70e9c1d18aae870f236c7b0406b870e01aa541cb1116060e3458248e191c2414a149c11d0526129a535c569083929761ee83df14af0c4c1e64a5585aa0b647c949a9869226a23afc2a50ebd294e8268ef0867309e4904855f0671293e1d383a11681290e1ef83dd06861b6250cc901005a04740d94a15a2ba3e8c16b90f694130b2c20382a70542239c2d445a78b4e4cfa503cf3d054e42ba502cf7d15a1280e16c915c93ff1a2c35949fd855a0a9c99089f99ede0b5c83249f1977a59345cf49ef809e057c90449ed84f248242b08015087927a621c94bd0875279e87c917705ae3eaa4f2ca7b14fe0e64544418ba15a0ab4779406b80d6264c1d1818a85970b2c4f282d720b127967b082d51f0d255e8bb89572105278e1a4834f06f1199633284a693c316ac34b49df851a00b24eec6051cc92316114821b0365228e46288a293b748c40d849d3858a0f04445837c93a312ec07b49cf8be615ea4d8c3df13620f724e5c49909891b5e36b860c938f29fc2678b94938b126c29749c38b26184236bc6d7260527065548c1b183d1ab639986ac937f16342c895af217506be0ad81ae93770c8425349b98bce3aa448b86f70d6d26de22191bc936b0c4c1ee41338266491a369c5ad2d3d04961f580f7024a1b4a4d7c715135d26ce48b86b293630d0c1e649af8be6222a36cc6d92afd10be022956d085d26b6006841c93530f341ee49a5986a19c464549a3849608224d0c6f30d9a58b445748ab8de622aa4cec62905c600641f786090e82182c378888b01ed266e38a83c506f10c761ec831d2a610dee1bd837d06860ee24ccc73f0619202e90482790026202a4c8cd8d2bd9260e1d48c3892ff0e2c5c6497d843e0a5a4bbc36b01ed1a363d5868c8edb25dc64646d38da615ea32cc76d0cb25744858497795ae133c63f4963809a551249dc473263524de31482e300320fbc30587869267090450946bd859e15a435e49279fba1a9c7f149058fa63b8c0c98f3c91b31a8c1fc45f7a89a17da462d2c71d86064c76948c18c06224444648ab8df203da451d2c71d99226e7d5869f1f5d2246b139034911b3d447ab84451ea5222e349868f0af5221e171801907de0b0c1e3890101d10a1e52a828690e317b407b484783d64b5235ec5710d2d03fe07f86bc907f0f1c1eb40a9878e02a4a8a483b8de21bdc07b482da9fa1584927481d829e57aa35ac9170d69203605592c89017157c14b48018b6e394a3fcc7870c1d1f4e0cc818f20711f067858f0f08863c223dcc6950306027c18a41f383fa07cc074479984aa03a23cac1270ced1e1e48b813e8ed706b40d2809e8ec706b40d280e88ebf01642d08d4e8e4f027c0634723923e03a2085c10b020203a238fc71f1ee215fc7b7471f8b0a162c7f347198496073410447118d921bf2382c90124a91bbe1f583d107921d2c16446d78de20b22331c663182d1af660b83568d77163c01f94cc8d535aa426a46a1907a135234ec0ab014e0bfa33cc9831fd519de15b83228cdf13e4337464d8c9a19dc7e482d3220919de16a82d91f1519be2f684408a031b44280457787d615dc07b46638c7e535a32dc06709490f2e1e580e88cb31db419e8331228d19367b290a105ae417229fd0631eda0b5c85941ed83aa074401640c5809606840d3809f0a7e03140f682328bc702ac21f45d7899e58022d2c3ed02ee03a22d1c24b0561156e0a5815b1191154e12780df01d11506a0e938d26b514fe17d809f00962444062453d82f206ca29dc8c905f1021617796f480db01b403480e880c71604204406180c6021403082308a63193c93044e9a8ca05ec24f44e18b22374226fc58d26690c3e19a830e89b31d8c956951289230cf4717440181d2247c200448f8b26226cb15448d8d121aea22fc45f091312240cc81911fe1122677681931db5117eb2d8ef280d70e1c5bb8993071a2de2006c00d00d510c600693f6885f00344be442d801a249a211c00d12fd10560068936881b00343264401801a556a1ffc00d0bc50ed600689e286b700343774003801a000a1a2c00d2dd50d060068e7886770034a234155801a055204fc00d013d0c86006969a86230034af3430d801a495a17fc00d24790b26006950c8577003435e42b7801a198a158c00d28610a4e006944284e700349ec4233801a4caa118c00d24bd08b600688aa843f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1c6d380df0b9a218c6c6965f292a422c33986b7122e174c3448c450cfa151418685bb1bce133c39c8c2518620fd43db87f50b4e216428292a09bcf19f461387b705020be42f387258c064222339d2350b9e1cfc6f387250ce5379e91a8eed00f248d41838ddf099e37726c6cd451b19379608782ca9b1b0c1c13486b9246a422c77694952cbe151434c8de3210a379439f89990a5a19747f8833520d61bec33b8aef1b1a0b2a6f2ceed1bca19747f84de5866a41ac1ec958f0782498c165465d8cba00dc83d4de3821e360e83d84511ec1169e2d3908a8f6f0abc3db835e8b4f360c83582598cae096420f907b20fa0fec2c685a72af5377ea2786738c2e422232ec4a120f642042c695130caa1ffc43386730db619726eec41f021e41ec83e86172a260b2c3fd8729243a1d4c8244ddb91662a526ebcf25032240926eac4891dce12842624dd1a2f224d4186833d056e0c8c0939020898b48e48f784c3098a16dcac44dcd85c6369a6e5c68b298d371e30086389b8b2a14b268a7e9b7f041413c8c3c9b771ca41654db79ac21ada6d9cdb307360e0c5484db394ee0e145b048b5916a3bca6d7c0df0b460dbc39495329b570e3c5e34d618e8a0c1a6acc12b0649236e6b08d5911b5369632783069b47180ca9f4d838cee1eac09384a49a8b193c35c49afab020bf24c1c47f08fa0c1a3ccc43909df129c27584aa868f32bc1fa959d197d0bf670481110842260c1db9413077233e418386510c96190c23e82fd1c1a10942cc83511aba0d1c33289bb05e203dc2778cf506da1e621a3ce0d05f60d1c4d78d829307044418386510c96190c23e82fd1c1a33e42128d272d7e1bb42cc84e5061a580c342868706a2129c6ae8cf5093e273c12a88d705e2260a0f2c1e51a8a0cc419e90f492070b14b02862a868f383467c82fb008e4bfc1a3890311924eda6d0c8c90c552e561e687bb1729367e00391329b3b1a240a7873f0eba03da0e9c1d3194d366e2b492e70c5536661348b989b27164c2e387f89247120430b441990e2248c20c8d689b230d941e180e89b1f0d1c2a94d8b9a5609d26c3c2c31205360e33280f685bf02ec16f4acd959a133456a41ff83fe07d40744d7f8ca65232277c4ab09de129a36bc4f70945183eb3185930dae1bdc3074d7b83f607c40744d778e3a26ba5efcce7071e2f7a097c041266504ae095812e86b712041ad8616880309841b484009aeb29f41c08a7e9ae3073c6b84d45ab0a41a2202d1e3080a35142218fa69ae3148c4d14891887a568a3b8c39b0ee122364468891089a114c8154d6d899e2fe2622cc4f1572133c6224d6990e210e26b2cb792ace2df26b0cbc9151e0e845af4d5d894e12acb7484eb2a0913be277849e9ab721c421f4d5987360e5454a49e587360e541c18abe8bd317a42f681672cc512468ad902509224602438c5e910e1236eab98a768edf236c4f2876f1aaf0e94afb476f8ede2e726aac999076131c6186897c95972b2c2678c709aa7049cb1f4d4f938a129a6a6c30d076135269af86169a8b478c7d14d2b808634aa6a1cf77000e433a69fd0e111e23dea69dc703275934de48b9468949f584c5028979096a186c77a8515149e29ca562c3a107122b121adc14f06b5325e18889c292ff25fc5c24c21992e308269acbe91a632a7c1d08b6c9a5b1a4c9cc4d219a5a2a1c6908b9a9a5b562cb674c97992e2f5c1c78a94936b26d41ab4ae1807a2b82695c03b007e3d4262bcc57152934a638b814f1361349e38a870b0d65272e4e58bfa84ff15ac13f4d258cca059a691d64d160934861d28bbe9a3b053c41d454f8a9e302a3adc731037d10262c1875b0811346e68d8d1d212a112c7b14d1d8886111c7b64d1b9ece423c22890a2934f2f3c5e684cf151d252683f8f61088e41ea2bbc7450aed018600e806085130aac1444937899e269a461c50d129105561248154903b16d491346098c1224da3acc4811039018e020806289b3010426c45538ae2230a106c3ef0aa505f60be875880df01bc1064d1786920f042b185612c2a0b3a305c60b0c12120417d857a843f0a0410f475184b21d420e2c25b0389343611f942e9a131ccc9b5401189a200422f0c2492cc90c462f0831099ff0a9490c4315abd20c5267ed5dd14b930b66168b6e99a350e466885150a260e845894cfb874e293267cc015258930a66148cfe982f47348a282652071273e24082fb139d108e1ab8c17094d0296052842299eb129c2558523093d04a6094835699db0e541cd8ad6992756b43978c92940b28146764cf38e9a3412677c01d24f5281650283a1074e322a676cb9917760e945424ce58a5e13bc2534503934a3232280c50309421402670c4eb29ad337e2fd915699bb52543c34cd9888a45aa097c12f01d12cd65a083911669335678f84531e4d2e165c28ad692ff25fc54549cf8c46273a563cad7158e1cbca3e4ccf8a26333a669ccd31da2111476c4cd388a6111c79b46658cca12aa4c1c721130603a2668c5130a2a2d0a667c72f26a65722666d5c1154257dc5f54ccb94ee2dbc5b593c316c1332654e8c07074a2f9a663c91b02cd31fe54a8c7f153932de090824f00da154c93d4cab873a31845f54ca7815610ea060c0bf018200b2652c51317d9328e1e283430675168e1ef85a307b1325e1d08389152131fe62888b298c3) (ReplayFast.packedGroup 6 0x14c3b78053031a035c02b84d314fe0c1c12388b908ea2a0202bc05700a6063406b813f096a2a245ce816904824d149c187f5176a21644c5405780a6063406b813f0c2e015c5448bc3173a09041ae83f6831b2a145dc8b99047e0c1c45c8475174505a65448b1104821454950927f2b5104fe4c98b7d09a629ea06bc469177d015e2698a87151619c4300918280a71ae4029813f02d2015c5be85452cbe0f845bc899901ae2e0a02bc05302d20a1409f80570b9e48d42a2965f13320632142c7711ae906366e2839717362e7c30086172c1505a609f8057246a014c6b29083031a1cfc8bc8935067a0f641ef9021078208040b4418d831a420a0ebc2f30bd5063670485452cbe374209fc05700a604fc0c68b7d14f60f842678c4916f506362e785bb0a8a597c0c68a85150e29fc1c0938714fa1fcc4cc88771b8e2a2a0c6c771072e31245a3413f80ae173c2dd8053027e2a145438a7f268a05863f9887703ad04fea4a965f00ae171c2e785cd0b76014c0b08b7d125e2dfc5bc84cf268a2dec3f9868910ee04fc6e38b8282c35254b2f854500ae173c91a85bb00a6063439f89990d6e05843448195168e0fc43f98877050a133c0eb8baa850b0fc43f988771772075e3018638831b015c2e78053031a09040eb8b9b26922f020ebc5450b76075c5a38b9f0c020a145c9801b2892145c5cb94ab16090a16344841728762e020ebc5cf0b761d5433980f5174d06362dd8b9917722ef411f85a7195d015e46d805316d629dc2e78b6d246a0634790908316be45e45b1833d0b1e1ce40eb8d0d00ae1d3a0c6c05314ee2d7caa78b630d1251a45b88b6b0482173c5b6835d2869014e35c8053031a0a141af839b93ca0e6c557838915590e6e1d0838f18450d7e0299235031a0a142e783072cbe15144cc83f31b5e369a142c5c70b9e48d4704967321060d7cb4b92d92b1201a417790f905a63eac6bd8ce8831b0e6c0c6839b0b8e173c91a80532ce60a04b4b92d92b12314c17b82f5003e45e48418e09060e0a142d1873f0cee24d45478bd117922f1c5e682412ac632ba142cbe7180a1cec142439b80a6236c1cd43f3983e22d21cdc5cf246a59cc1afc5452cbe26646d38daf060d0a165e78a9d17ce2fdc19e896e80a7014c35c4181899e0a140c0418d9b6636ac54741619dda3ca4199833d1e2a1e5476f40f588ea0c1a029c05311b6173c2dd80f5179e2f445e48755060e11d45e540f5acbe03d402988db246a310c2e385cf0b9a16ec0b088e3153a2a7c54a8a91048e32bc3aa87f10fda2a5c3ec87cb031a337409f867d0d12492c54c8a8d2c1a517c0758a9305020b1417c418d8b9e2a7c46d8a9506be2a720b0c54501ea014c46d85c70b9e17342dd81610e7e1adc342868911ca06040c68241099e2f9426e8caf16421fcc2968877102e59fa0c6cbe717b62fdc11f8caf0fe21f64b06802928be50345f08bc505020c24481416181ea014c46d85cf073606040b084cf031905862e7839b03020c1c2dd8be702c208fc2fa8f2f08ea186c5f8439b8b9e171c2a29535060e597c2e68c531b4e037c17c839b0af6107cabe41618b9e0584602439b858a0f620c6c24117b22ff45f2835d109d05862e385cf246a2f9c5ed823f195e1fc43ec816117ee314c0c64161a8be0a040c640f580a6236c2e785bb01ea05820c0cd6d180905864d38bcf17a22f248eb8755179503d607a9235188617342e3868b2cbe04fc02988db0b9e06040b08a9d153e2a541afcaa3048e32bc1aec7f510b2256a0c0c0f50b9e48d462185cd0b8e1a2cb2f813f0c2d058602985cf02c230142678c4917f105862e7805301ea0c1c0c084cf246a310c2e685c70d16597c09f81612a920a142d44161a46a236c6d38c430b9a171c345965f027e037c0b08c49050b17fc5fe4161a112460c19981612245060607a9235188617342e3868b2cbe04fc2e7805303010636a2785a883032f9c60494350fe621dc2dd944f0c7105f64fe840680a71bb402986b882c30dbc2d140538b76014c2a2965f02c205f455b8ab9155e0e245568999157a169c1fb417d87420e3c0cb8c35186e308c2678999186230ec8eb93fd0c0230bc4fa801a82c3597c029839507360e0c2a28abf133233b45698601060e1514b2f8999246a058430b85a882c326646d3872907be0f64a9980df049607341394053831a09ac12b86b90b8e173c2e6965f0a8a363434c81610db61cfc4cc86b70cfa1a246228053156e23b44758aaf155a2acc66e934502e205f2029c73f0d6e1a2433e85452cbe266436d82570d320a142678985130e30c4612805303024d12142c73f0d6e19f42a2965f13321b6c12b8699131a263c61a8c2719ba08fc657818182d605f62e987f10fb20d7c1ae829d050a3ca433d86570ab9058635c85cf0b7636340b08ab715722abc3398abc82c31ae42e783071b4e037c2a29535031a1ae42e385cf0b9a16ecb2f8d8d07e6133c3db817d02c2378c62982f91d523c9c16c83df0b463b340c080c09bc7312435c41619b4e54d42e3829d0322312462981611ffd314e8f795892cd1058606f83df07b2168c0b0958911fe0b0c17c4c49883e504a3dbcc4518623124339c5a726890fce2dd8c35189e314c1f985a78fe621dc6e3418d9b1a1ae42e79235060e063455b8aaf1bc622ca0c6c6b9246a3bb40ca818d0b9e)) (q (ReplayFast.packedGroup 6 0x404239830b0c9e10ca0cdc19b14210e4e029805709020404239830b067e193c55b8a1715ba02e4069839304ee226c7d943938902285c05c8269210e1a943338ad0867f28345428a8101724f843ba87f3268a29fa185c48115e6286c56f80b927c21dd43f9934515a90406029876f02010abeaba819581722722080c10100ae12041b984730c9645dc16c82d51f5643e4aae922d22e611248b4410180a61dbc0868057020211cc0ca920904ee09e49748427002600546e0855f0b2e228c20e86430ca2513416b8f07094e508c4e84195832a0404086805709020abc03d8f250d3e3ca2157c4d31482066e1348432832b0404269810d00ae120480b8a2d08e62e8c05c80d301f61dcc3ba881b0fe619b42408a2d01a6119438083f517310406086805700a6264c0ca82690202482413b8279002a15842cb84731121040602b848100a604046218ee7098a109c20b84bb0c9619446ea84951ad2552a0cac05300ae12045188bbb202e11cc5d280b901a603ec3ba87f3268a2e72086c64f00ad040625a828711f64cb202bc05300ae33340808267241209dc13c923525d20dcc21380150ac2165c5fd8417094e12540ca410180a6015c666810114ee2a8454f85bd021a04141579174821b015c0808a9f14ee014c55085bd153a33345fd810d1dce421c26284951536141c8bd84a109210436029805717f6040454f8a8f14ee3334b318307078209b42628499092a0434551819b095614b420f8475282610e493b8ce92b4504fe2838dda821b2a8433885ff230504060298057199a0404086854f187a2db2086c10100a6015c666810d06e630f466f410d8202014c02b8ccd17f630b477384c5021a134c08fc4c5092a300c28388b317d5043660385bd1e4a01ec0c88a39204a12848ad917b021e11447d7410180a6015c66681010a9e0cfc5b6410180a6015c6668101067e015c029810d1326134c5e7410d80a6015c5fd8ccd0202598c08684d3023e11a409f826d098a126424a819b180612ac296847516522fd421c813d203d09b62d4810f04b3310422987dc827f11a42698241181e04fc26284952c4a300a09fc5ff0b51047e029805717f609fc6668a3d00f63bb420f826d1396504c1918f150a3a3ca2086c05300ae2fec66681012cc604341e0811f027e131424c8495033612ac2968b25027a3b7c813901d08a6043c963419b88ea547c32f413f980e1ccc2dd95490b522f6c2fc813f09122f9c11f83470fe21f6444983930666515a09fd54917b605ac60387330b7604dc5f3823f068e1fc43c487d91126066ca29839328ae0a7412c411f980e3024338928b2305043602b8053180e2fec666810104fe28e403d823d1d4a2fc420b91d713960c8c5ed84691e2a0c2c66a8f2717c23b3494583d3019104062dd8b6f16be2dac12084d3020a0b9498085ad21aa458c0ce87e90f61015e02980570202264c0868ab9023e1dbc974923504f209dc133813f06e5047e029876f023d0d7e1538f3a823f014c080899300ae043455c85bd156e047c8ba8ee711ee131424a8ab50c06141c8bf926322f5047e02b8053067e014cb318101021a2ae402b88f7060e11a430185a9098a11d408784950cbd043602981011326015c08f810d189e134c0828279055e30f2086c05700a6047c08089930b7a0434133923525d2375c1b9410d80a604044c980570b7a047c08691751dce3c94269807b1482109cb60810f15cd043602b8053023e043419fc105055f4c04b39410d80a6015c08f810111ee11a4086860328a90436029846900ae180c2d484c509321ca4a8f82ca8203015c029810d0202047c1ce8af68203043402b826900a60dcc5728101241209dc13c923525d2129c21380150ac2165c24a8417032b1104ad14101821a014c02b826906e6040457b843300ae09a4086810115e20c1c1e08ad305b60acc6f2410180ae09a41b9835f0866014c02b8269021a0dcc1af84d31dda01ec2358ddf032a064422f8c4315ca16ec64483470fe21ed43ea82af067e0a04aa48c63061631bc1e98b5102020fc21afc05704d23bb403d845f18860434029837315ca32fc530835f09ba14b49c190850a0e32ea26ec10116ae0fc605d8f6086bf0434029805704d232fc1b98ae5198a0d7c6ea851321090d7e02b826900a6043466284690c0a4222086c0530ede0d7c086418d831a0c1a09fc5970b7a51348ad8faf2302409413282d72242345c87d410d80ae09a409f85bd02190f060298468827f015c1348373027e014c1838ad5285a22e423a8ade86e7041413c9082827f015c09f85bd07e204fc02b85bd04d20436029908708d21c92080c101021904fe02b8269027e0f020b4c475083904fe02b826925d204fc02981690e4a0c1c6d380df04964ba462184691dce0bdc0f786f70de220ec074806d06e625f2234d663138505a602b826925d2422c7768c43060e369c32e80df210a04346c1413f80ae04fc2de816907e348d49748dd682d3134c1348dde827f015c134813f02d20f06244835fa41209dc13c8307002a15842cb818d88ea22420b4c4cf25d23bb48458079060e37740878ee70c2e36ea09fc05704d2014c66186011bbe09e4974859728a9015e029876f00a6015c4c98b7d14f6557c5bc405780ae041413c9083020a45e449a833d204227cc7d582d305b243e4987917680af) (q (ReplayFast.packedGroup 6 0x13c15bd2630955087e08182f88253109c92391ee82170d5c22f86f70de2087c39483071e0e053c68e82d3056e0dc445195890252042a1a3c3470c2d0e3e3ff869f0d410d1e02b807904d73b9c704842703d70a548f7883b0d2a05861838475263501e600280790b2a17442d593012416013c00a925904d6598c02b805302c207ac57986a32dd20fe20f5c3a7071e31941a4837682c3001403c920b009e005492c826b2cc60e72080c8a3027e0b5c78380d78dde0b3a03cc26b000a015c03c8af115e6058457a860101ae1a8c7a382a72175035e02b826b00f22bc40b08af50c0216a42dd805301ae1ffc41e84d7095a040425383570956535c27595a303d3043caae410195e22bd4300816306962bd457883dd02021ca436c8a6c8337129c1ab84ab0a42535a03cc005140a058413580052cc616ec02b805303d605940b1834b00f2491ca2785a903365a5c177801d1b120b2a03cc163026e2b941c9860100f213440f48b4883d704fc22f834705aa07ac7834393998613446564373821e0c1a1a3c13f08be0b6416a88a327ce3c1a13ec60315c9058602b800504d6014c1ea83d12c26107c0b0941308460d1c2d7827c868f2814185c26d060d09f6a0984c52b12128497d84c882c328142dd8ae51dfe05841a3426b88d2001600286b8827f2414a2a410195a2584c69d9646800b04fc1358101000a2bd457885bb0d32015c2e684db108220f43c287ff04fa129c185849515d618d45688add23ae2b02185c0530956129c57a860106520c2c13d924f002a005c0178d5d11820fe40a0951301763f02185c05306ae5a1456889b5158109f657885bb00a604dc0b18a6f03d31cb430080bb0a3207a43c8879310ee229c9fd863684d704040028af515e2180434c813f09b620f43ff80d6827f040430b410dacee195c8914101800a51a4345805702022b04568410180a651a40028af10e2a0404b3f850507aa0f445378ac915a2070439d8e0e8203001447e805328d21a144af85e504d501e67938079020100160298057000a0434029854500ae1d94631838f027e59fc282852d07a22d446378c892c265a54912413f93f649c4135410d80ae04343b2813f07420e3c62c413f80a615140868603027e270c938857504d509c633d85550ce909ae13586fb095509aea3486890d0a171c2e6815302ca1bec0cbc5450946127c2809565080904fe36d85cd065259fc79391830322409c250944b22e2457413e9088821b014c02b80058c2e513c34c810d03320e3c4828f4702ca482c77b826b1e620ca4002834b1e35043630b944f1e4e01e40c890270203460c194915d2586195c1a5912281af3c9c8c1957b22b9015e0298101096a04fc06b810d00ae09c4301851505ce02ec4ae861b0c3a214c540830b14f1015e080810d1512015c09f80d71516180430b944c821b04fc08080d7096a014c26983931786065c300861706e604344824393896a0dcc1ea8b1086e7180c28a82e70176257430d861d10a62e945ba830b902a105c52d842908b1065e09f824109a6040406b80531786180430b895b12523c9c4298703032221d4813856d021b058c5884057820212d402b841f2826227202bc10d0b76040409f80d700a6065c23486030616015a0cbc101021a16ec09f80d70c1a2a2c30085132ca2015e20f8056821b16ec080813f01ae014c2698241021a06640c984690c063b8c31c816311022c4442c85152541043609f8101021a035a09fc10117762a1409f81970d461a9c0cc8f44832f2ee45428603060e2e6423a823f112a2e8a09fc101140a04045dc8a85021b014c234860306523c9c0c8902702ca482c844830522b9040635c80530202043409f8a87099e2eac34494691782561c5cd86f527fa491c1fb8b9118da2ecc18487ed038e0ef209fc5bb021a014c0cb86db28d21a2430186391102220c42c87f7027e271c60982708617594428a827187aa298a09fc241099e4a8428a813e832f17342dd810d0202014c19486030c2e18e444187f7032e2a2c1fb8a7e832f06644828f31060a512c77b410d8d7216ec0808a85032e2ee449c86030c72220c3fb82712cbe2474086427197722ef439691eb173104364cc8b7682031ae42dd841f04e20404086847506162a1c540875514fd0c2e267837317561a24a34953f06150dce267824100a6180c31c888110b24a844ad8515027e1a24a34830b8c2e015a09fcb3307aa2c22086ca2f141a180c12084cf0c7228ac440868910b251a44ad8a3282032a145dc86030c72220c3fb83e31731015e793916522ba460c02d884480a7014c02b8101199a043409f864f1b7d04fe0298101199a043466f8372821b014c0808ccd00ae12045fd8ffd021a11cc185833f072604fc904827704f24ba400a85610b2e0e76b7495a2827f3b9c2628495027e2a6a1c9c4d300f62fd4069861f17d50cfe51e84d3141d0c2e02b8473021a014c0808ffd199a12046038a9d14722fc403d80d31e4a1a942418be683373ac496c410180a6066c08681010ede36fa080c19b0202015c029819595122a1439a8481141a0914239854d032a2a020cdc0530ede015c239819b241209dc13c80150ac2165c448419b80a6015c080847306160e4c39a8481067e193c773819b048a0e7413488fb1562131405c93e1092a1dd455a88570a0e152a1cec05300ae) (ReplayFast.packedGroup 6 0x26520c5cc3d03160aa41af43bd81620b6c6d382f50c9618a4240800500a6149c44e9631019207c4100827306ad0abe07582f88203283451883a5145102c6240800500a60ca405883f3140a11ccb268b9d14fe28a41578b92816318c4790908321aa59cc32791750b0a532c2d0949a80fb0bec927804d0abe36b414b817d0f7212ac0fe8254800b014c03e80b102020014067c42705ba47bc1a4924680fb033c080807d000a12041de84b5050e02e4027c04f1dae0ab41508f82877b552400280b108e6192c067807d00a62274ad1839d86aa13bc4f44169894e05a425540cf81620134067800486ef0134067c4810c86258c063809d019d02c6002807d0162040425a8ee705bb24ec21340b18162040403e800500a60e741bb82dd0696491a1bbc00500fa0404058839d06ee3ac417a862903061a5470484ab115607fcb1e43778162001403e810106ed0e76aa48377884e105c3258377113a0b2a1bbd22d113a568a067c2f91b4d02c60588e09000a120417d8053019e012c1bb8eb1051a1ee40fb825486ef02c416ec101027f47bc21340cf800a1204aae84aa816302c4704810100fa001424082fb00a63b9caa484270c96190c328841b0b3203240b189bb1b4e22742bd82dd05f204fc0678a85141a29fc9f284fc85bb0bc42f780f7103a35ea16dc2ef1b4d04fe09f8f0705aa12220bec2fb02c6059412a87b88203193c002407d9a8a001202bc2c51b4100ae1779326800b01f435c802b00ae014c0028ee7069204020b4c4bb2c79058607b842d0d2d054e00e801f129a0032080c89d060e55241bb83750d2605fc06bc169084d001603e86b90056014c0028349113a491c0b08426800b0c1c087802b00fa1ae444e80571b4e0bdc18380531c121ca400280d706ae0dc40be883b0c2d035e44e8d210696491c0b184750c06584c4bc8a4f0c3622e426682e71675022e08086a3217e3be203ec07d02a653e4b31808b0056015c0298d21113a035c2ca834911160dda06bc6030b5101f60298057000a00ac045815306e64c042ca83290e52389c2038199054e0434351957b15ee035c40187ff06961e143b48867095609c42828601267a3fe4495807c82a70dcc0a942b789de11d44f4415380a6054c1a482b70e52250c159920b002a1654133825f005600141ce82cf1a6e0f3c466961305b633445c286050a96132c16e439d80a6054c04582b705660d54133802b000a17c41ce82db0c0622340c98ad2873b014c0a9808b056e0acc1aa82670b76001409f82dd0f8a1f0c3f9887b270e18e456942b7856e0d1eb2f8078856f014c0a9965f0a8a0d241aa808b0b760014986868b1332278c923822113520f34a538505269e1d843b686031b8e04fc9528ac682a7014c02b802b0116054c34c81010696211c39485a903d6551a080c3290e5216a40f5810105424a248238efd20a907ae14d82a705b23b1a0a9c699080e066415384071c4e0ca4086957b2cee1fec4018559243a1da420f864d00b6104c03e845d1cf9035e0868e272cee195c4b980d6821b3dcc4b890688117022c135805280fb00dc03e408b856e015c0158e090c1e164c13e87d124c6022a080ceef1d8a3be43178eea81af3dcc7b18efd1ebd022e9388d1b054e1f0404582d31d9e110c76a402b86e6040401580d702a6015c0298349056e0ca40f583bd06920d1c3948b8d0652114c0864347a04a456c8c082652241035e015810100a60e740a9920b24b216541a48015077a0d1cb3180d70ba10d1e0a9825f00a60ca4080802b073a49641a4920b005e0ef400a869907c6369c19483f1068e0b3a1f8c69907760b144af865307e216249619029264644921f8d15f203a4a6488b43e3a306448ca9e915c877b285405683bd04ca0f06813900905ae3d3a1ded12321de0b5c7cb415386e6054c1cec02b056d09f613189b884d709ac705421fa826314a015c3bd005507ae7d78fb31d9a3e8c7cb869f1df9013e7d78ecd054a3de2015c04f00ae3b9c394802b02160b2a015c10b0055065e21381eb0c2d00ae0298057009e3b9c394819702020014573802b0d3e087c135c3d50c2d087e53987d715a9065e35c804f82161f44027846902a7054c02b404f809e042e1008e0a809f1f44027805306961a6402b832905961ca42d487dd05b23bb4845906b0062195c9618c408203065c080821f027e1ae400284d3287a014c0cb8101043e1ae47048307029e04fc25584a704fa5b6c4554101832e042c029920b24b2165400a821f04d6598c08085d084d7042c12f819724b21654905821f114604fc16b8f0700a60054a11826b06920e74167891712be0f3c33589c509550e76085819724b2087c451813f05ae3c1c1a3c5f12b4509ae02983d125aa568a10fc2b7032f0ef4085c0570216065c1a38ee6832f185c085826b00ad04ae09583268217015c085837302a70b2c394830a8217014c2c98469009e185c4318e0928d2597c48b810b0bce01e6183821f1b4d013e30b80530df6164ca3486870d121a140b28153138649c42ba8196800b0014502804f00f2001402b839d15e22bcc2de860322fd0e76027839d027e513c1ce804f027e01e40028e0900a612ac253827d084e105c25d8485029e22aa1cec39d077b0d54029410da89a3c9c8ae810d23050e7603c80571dce013c1a3c7291bca0c1a027c34725c2)))) (q (q (ReplayFast.packedGroup 6 0xbe4445804f058a00b40ad94dc80fb057c0354011800a06d43e8864f060e11a403e81b50fa20c1c234826d00d6043c008407d988e09b2027c2c705f100462d48a0903d60d2c045400580221ae4027807d002200146148fe9020a062c13d924f060e455c00a8fab08ea576c22392c922d1014e3168a5b01d6595a027c0110d7201f40028bfb1ffa153c1838011000a30a403e805308ea043c0b285bd1542301c5fa8beb0482186c08f8b89171a114c0274165ac52456c7d785970c22111c2f2916c80a7369c0088e09000a30a40298ee705b6131417b84950226043c23a84c501be109c8f784bb248e09cc65395a306b6101203ec0110d7201f40088005185204140b2818b249e455c7d5864b24a5059600280f596d629dc5b7955f16c501f600886b90c96001461480111ffa2fec704848100a611cc07a8165098a01f424a89e92b4505961bb9629009e2e3466a8453054a436207ac00517f600447fe8ee7098a125424b80530b3230a424081651c120ca42138129263a194420d91ef09761064334822d2b4631fc0be848900f638bc78f40118022164c0298e090c8e03d43ac8469032a15140c092e10026185c39f8c7100f1060600880530c8e164c002886301ea1d6470484691b2617942a286990652043c30b8d9d133230840cd8949080a38bc72484a122be5bc48aa40f58022006e32383068023193c07a864f00221f4492c801b0b7600140c088a32bb63d54482818f08a63cb20c0ca9d153e2a5c39c861b0c7a220442c88d51529004600d85bb000a00442e781810022173c00d8005032e043caed8d3518421d940c641978022173c183418d940e17fc55183a117d906065b58a7716da0904ad8885710ee25ac30d80f516c90046002801b0022193c2dd85af18520b92008c181000a006c0588b6f16d629dc5b3801116c506060c085c70036063420f821e831b1a24a3480050b9e16ec0588b6b14ee2db45b882412b62215c43b85ff0c71060600d85bb000a060414085af0c9e0b9420f9413032e332a0c0c01b0b760014058954916de2dac53b8b610e6a090467393052a99059619f8a38803706042e381652416005c00a87d124b2193c00285bb0956141420f818d1aba568c4468193153a2a7c1838c21152a11d43b28247152e2a8c2ff801a831b001410f826b060e0adcad1418182ca482c00a859524b2193c00288632cc62fec7fe93010ba22484aa485ad287610fcad18bdf11b22a820b2c18d0d32193c00280530652171c2e6824d083e060416d821f06e61514b2f83071b4e3084081811308ea0a343458765068209f40b288e5087255c467e427d87f217cc43988e51c9235fa0c0c00504d6553c2d48d3518421d94a2785ff03022a8a135d549184109360c6864f000a107c126830b16d6553c344946928762dc45b4850911662d8a126c41f0b9a171c32780051c12014c10f854506e60c1c081811308ea0a4cad1826b24ee1a2c3b2816511ca10e418b95d882cb15c40b2849f049a128a0b2c4ef086e059418a424d893e0932135c01d00da10ec27986d6831b00145fd8ffd031a107ca098196831b00145fd84ad0c9e3ff4b318053065209f420f941304d65a5c00e818c84fb00145fd84ad1ffa014c194810f083e504c135899f2d2d09ae2d48c411c5e1624776904920fa00dc6878752832f2f7c550839115210656b2f8263054102c61f99672800b065435c819700a602c413e8261032a0014704965f1b2609ac30b85e5059909f60588195032e597c2c9827d00f10a862f38d92832f065435c8053032e0b6c0ca80b1000a0a841578995077a4c343e883490d160de4220854528d208844d483e3289e0c1c4d1850525e6180c56942a193ce49642934197832a1ae40ca80b1000a014c0cb843324161f441a4802f12860f8c150845f065e3cb222fc32f21ba40b4881912c854311ac1508f2d1dc23cfc22f8f1888d7437480090e9219a117e2c492ae8867014c00280b1055e0ca422f432f8c06113cb364197865245dc8ab95db21aa3c8492c90832cba113c077955d22e50656197846b016238240cb819500a60014058832f055e498c30b814f07a2246496a80788827204c58343f7a61e578c17c435f817602e450e432f88d600140298483055e0d7c19782db077a279c1aa844115120fdc2fb432f800a11ac15795db0826472c79e919f065e439a209c005055e576c1fbc0b10c0634821afc35f05b60ef44f382ad0866104a1afd66b07ee0d7c780448388d602c4002805306520abc4ca895705b634846d382e30c06472c79e90e7215e532c719952688d702c423480b108d6482c00a92592cc600140ca8475087a23ca235c0b108d202c4002805306520abc4ca82db08bf0c1c077845f08d63cf4873919f0b225982235c2d90b163b4cb308f8088bf424c85784531ed50abe087819581620c1a067c62d055d02c66a280530162193c067819488673f7c16b9108825304a416e41958c9606521fbc2a305423cea1afc2ad054243920cac3f701620014029843306be0ef41aa95db05420654220d2c70fa6063c16b900a8867193c21383f7000a36f447943f780a60fdc058864f0902382403e82dc884711148dc4413a3960ab479e43f786ee02c21f8c48101910f8e8cf8905182d0ef679e8ed305ae3c321afd0c321ce0b5c7c040b1800a02c416d83bd0c96) (ReplayFast.packedGroup 6 0x2924a479309100a26bc03383531b4d015e23e80c908e6251c17d834f06a20f7425583eb0a9e015c1538169084d015e253847d095614bc2cc8d4f0c4651041f5865123ce10dc15b89171b4e0b6c0288056886f12ac6a7843709da109a0b4c2550956129c672816928820034332841d0ca210b22e8c4f70875172e26c913c8b5b26ec27645abaace32920a1c88d10e638bc6958d8b20ce1e9c3c18143022e367a2d4d6d11715169e88080931f81165e77184531d8516567988f2b0aeb1134767456da8261a322aecd53063d01f64f0807c8a1f314454e41358a26143a061c245126500b617d802d026a030a18fc31f0ced07de064804b03ed156e32b82ec814b0294016455997922f3c4bd8bd4814b0094052853a8aab129c2908d8f1aa6127a0b0c32102c1153e521852e89db05a425584ed094d152e36c836723cd151629985370a723252293c08712c114762868c808a1f141c64344e98d6a13a458943bd877a2d3c5aa850d169914065a98b5b0a2a330a276c52f09da0582274c515177911a6234899289bb086c114855b036502065608f0480171d9c005808084df161413785c2826b247c09a43e198220f821dec5150779125e385849688bf1a4422f41b78a4606da027c0e3009d135e055866e8997141445744c985f612044aa44ad8de2268224ec26313a5126612085d685db0ff417644978e2e328a248cf4b272912261bf85f68337066c2a64483802a54a20ebc1d701ed100eb70840288db143c5924403a56e109ca3a89ac833709040cd430b8e76100a181c30b060511ae044808700590e461d18391148911a659683a514cd0ef628c83bc88bf106c2614441a50a4c6c17c4437854e0eda057c1cb015d10ce5868b11099a2c2220cc48712cd0fde12881b087e70fb4a4e432f865e234c84d8581212d0fc6098802c863f0fac18f43e3892e129a1f0c2fb1b5224921dec50f19710de64e083bd06f22aaa1dec9c1183630721cdd62f09550de626684d3154d0dde58880b714610d6e2b594d709d10d4e9428426869b2cbc52b434b922a06c21a3c97507650d060d180e8867f16846e7432f91a6163c2c291a6858b0b146574317860248e41d943158b7a18e2185c0cf09090bf68f4832302e606c2172c13121790b3677c90b9054a4152163c0b701f10b169b68638856f0ebc17e42af8bca178a153c3a9135d0a8606791ef14b50a160ac92e284b3111c22991c282cb059412c41f783ee1c9a13eca83166a0e8c1c48b3684db369c32182f884d703449e9425996c62dbc1cc8b5e82fb049c19d4133890204ca080c17d0201094e5f69567181104fe343813e849b21c4939422d99aa3b32115ca352ace28e210fca35147a0e94507421d919203a20c0c181043a1144229917c843b3ec42278fac83d71b3c1eb418b83d6062c2278cd883d745748be844322dd06de24e94a8835f2d8cb268b6a8337091411d8a0a832f59048ae419595d22bd42668afa82d3129c25e8168831b142c459418ba2b211248a94181a2ba456422a8fa282fb05f41d08cfa82fb284c1d18a1a82b70e6c14283e082af311c78841339e460322094cb6d0bfe2dc2082c64b06e5039e5c28ac512fd020e3259263060e094c3a18616800b001404180728163594c7d7408388fa0012039c47f060d004634a841c800b041435c8011020a00140be80b10de21bdc039808325b605dc0bc80e680e701cc18340e78902265c03ec46d00f902c60398617002101ce3258011800a4e7c08286b900e60044002830725b605dc0bc80b116d62dbc5b68b6316c22d9c1c684cd2aa902c60028073060e4b6c0bb81b52a4a02c408780e68163369c0028073060e093c0da81290161047e44383d680fb0584213407388e601cc08286b880e700140da8159000a06d44f78da700e60044328815b0c52001409482f9026604140be81b5059601f4147811e80e7369c1778005036a01cc983815682b72dac5b187d715f9055e9168133000a06d403e95a2826700140da815907e104166d280050266574c0419697020a193c1a341059b4a0014094808302fa06d409995d30056098c2e385cd1b4e0bcc08281571222013c161878707b1041609980050b8e17346d2824f0106369c17995d30056098c0be8129036a04140ad81af110e013c3c383dc82fb087411581b6827f1c5434289ce826700140da87d10b7604a4008864f04fe53e46d3830701064b6c0bb81792d2e04cc17c8913021e039c5b58b6f16c62d845b38247071a1fa2099c0050c9e0c1c0418da729f206d40af8159120e0b0c1eb412984364d52092c353146102c60af83d702ba221a039c34b15dd004603980050022020c96d817724ed00460398011000a06d4183864b01624ba41a681288163369c03980b1051e004418382f71c120014328811f84c206d416e812902661a542cc8125023d02c6008813f00e700140da801113de3b9a008ce09000a06d495987d1002202c42d7807282cb31846558bc8823f057c19d410587ae0f7c1628cdc81cf01f4165408ba0be3da416b90aa8023004400285af25663824039ccb71b4900460028da7002205d4073841f00e5004600281b50fa2218c04580110b9e0c1c6d380df0b9a0fdc2d4810f08ea0964082922d068d0416439829b054e23c4763408b9b4e06d40bb939b260e4b6c0db871d0d1e049c183821b0b96)) (q (ReplayFast.packedGroup 6 0x11fc0878103022611d402880bd00f24b540b0825911e501460288da725fa00841db836906d60a3407488ab03a622ba153c34f0b320084240847f0e96369c087810302260edc1ee82e300a200641a382a71b0e1272153cda706860a9a1a3c3690796029212cc021090212d41a38ae482c300841a5816117f63fa42de8258854f0a9c11093b6875308941558872872b12541de43838892463a185cbcf189e30d4598830b18950df63018c9084b3472c12c8fde8527593458e425384a617fc1498e9f028e2f9a149c1470b562f9a0d7cc5d17d5038628a81ae81bb0084240876081b703740708a6b01b507ce25584a70526148c0f988ff093d0dee6ac837c86eb23cc112819111190d6e76580071e350d4e43880da869700842408a9f180a0d06605955f17d10c5e0f78340859b0dd46968c38854f120469480788417082c7fb82ab054a3fb4166427f817a519420e4259889a46ea127d59d177e1ce45dd422599a616520eac0ab03aa08920dcc9bf03710836055843c83ab13e421f411f872a0e0c5eb40a585ee25da010c111021e093c010815928ea047c95181b502e60294a69411f804205646b8824f28ea1204028811f25464e740da96e102e633d42bc827f12c2349423a93712bf20bcc057411f804205640288d71049e51d424085e125464e740da96e10a5a14a40b9811f075e1d2c6d384a719ea019c2bc82f326e20d2a08fc24f004205640da811f254605dc02885e10a5a4e741538da683a35b440e891a70b0e46920e8c57f0b0246a20d8c44f136d068e97d94108043043c0888021000905d614d90de80430444010412389e6329a03ec259089a464a010c07d02ea068c09181b10da6275c20f8020836301f40af81a302ba05d40918da701be0834171801907be074437b968d0765048e03e815f02ba05d41278da7062e037c250812282eb01f40ea8103083e369c171801903460834704815d02be05d40d841d583aa01f40d1815f1b4e20fc10641d588ea01f4213931b020605740d1815f0902369c03c82e3041a4c2400c81b183a20eca0bac1a3041a057c1ef83d70d9e07540b3890705ee587203ec07d02ea5a64213417580fa093c0d8847528ea05d420e855f29a50cbe2c6875685fb0bf47df8fe7089e3f8a17ec2fd234a11448e742fd88aa114c8d0411f836205dc2a982fc80fb093c0d8817702ea05cc95b939d2dc251d4028811f075e369c25584a70cca0b8c00c8961065e0b0c17983dd11561be4330807c865f26c469486f90a42019a08fc24f036205dc95b939d00a2129c3d5811e826304c419741d187ae0f1c0e881d50786277c9db43478c06435a197c0ab09ee2762190c901120e06ca08fcda7023e22c216ece0901d10ade21c8914854f0f641d988871a4e54c210ec2d305aa19e20edc5850b0215fc85d41af88da2ffa091ce091b4e54641eb81230d9e07540d7967f076506be42683df07ae4e1444381d113be0be209fcb6f16ce04fc7f44169a64205a44fc417d8c0a0b7a0b4ca55264105865f58b290fae301a0a1cb6f16ce2dac26681ae827f13345b540c391a2030a08ac8d1022a08f45254057977217fc5de40118022015c0a187410c9e04fc3218160827f015c0b481ab128e050c00882fb08e6109c321815d0e82235c1f992330b3204fc37e92fb2d1223e41a3413f829a06a40ac874109421bcc4558317085a107400e800d0876076c1e3813e82c3232c0be855d06ce0aea0a1c05700222e840b0412d85aa3e5202bc0110956050c02b8a490c9e0fcc32183b30d2a22aa02bc64302861d04008864f02d20fcc4dd84ab0a5a251c46b84a708e6535c24f8017003e04c402b84e50926369c1eb84271c4a06b4178888680af127c012843b025a007c00b83f30e82251c17d94d71b4e0ecc904859900ae06b403382f105ea04fc1be4143894e12ac239847d0022251c17d864f043a14bc0b083f30492050c9478087011206946d38599123e03a417a96f305e25a74a6b813f09ca0d1a09fc13f1aee0eca10ec4ab0022148c1ef41698022058637683b880af109c02b85b50839054e2458a4c82870924b66939d08060a4c2b58cf4822b23440618ad0809f0fb46b4843b08720dac02740118c9e194400840a58ac633d2008c01102be054c12483a9128e0bec3218da71c12045425f96cd24d2021c04480a4822b38240af89bb1b4e12ac2918249094e061c19494d700ce33d417a96f305e204546d8814282a71944008815f094e12ac1d4847308fa251c17d815325ee12fc1f1849513ee14bc1e886431b4e38241a785990af61b24455804f097610ec0ed84270be606b4178921482a7251c064801102be12ac253818708fa0ca43218da71c1226ec0a981ad034a02240b088d70aaa019c24f82f52de60bc408a8143869e0cbc44688730b52528c713814282c33394a20821c82a7057c25383a9075e4e7421382dd05f216b40b083d10d9622b433240118c9e19440084057884e535c16e835b2b9d004602b82a707560fb400881630956129c23986431b4e0c840a981830d2a0dec17a81fe82a7109c2558523094e0b7467a835b2c35015e328801102c611cc1db8a4909ca20144d78685084e586c67a401186a205a4153842707da11f402b83d10e82095423984ab094e054c32186f3115610b4008416986a2251c02b874111ae11f412a84a7076e) (q (ReplayFast.packedGroup 6 0x1204008413985620dea072c021060d00a61418a6500420c1c57e8139163a00a41418a650042287c0728b250e7a06fc2398b1e82732c741418a6506fe0e2458c813907462ca209cc68b0eca0c4a072cb1d00520a0c5328021143e1d1c23b8b2b0eb62c7a014c13916520a0c53280e5164a1d1c5958b1d0e62008450f824300ea00a40da837f15fa0fd43f9847d10ee2c9c2ff831482730a0c5328021143e2c7412180e5164a1d1c59596a30a362c8ca1985ff038903961418a6500ea00a40da837f01ca2c84010890d03462ca41d696c715fa2c6458e8b1711664d1428287f10fb25034b06945f06122c6c14083070c8225ec595935f25f65354105402981ca2c841418a650272057c0a6815d162e0ef41bf81a905262c940d18b29075a2bf458c8b1d268a1fc43ec80292c1a517c58a8b1b0502232444382f885270ef41bf847d164e0a0c53287471656008450f8b1d08e2090c0b78b1e8347133414940e580ea0a0c532802101ca2c9c008800481cb0a64594828314ca51dc03a8021143e0c0438a87210d2a2c641ae927d28ea47a40728b1f0346102c9ff881b10f2342457e41a385322ca418087150e421a5458c835d0506299403a947528ee49f48f480e5004218c438484a128f21212072c28314ca057c0bc8139121a105c072896508de1c2490a84a10b920abc17281a32a610d76399828314ca05e40108a1f04a22c74592838d1166216c3fa87f30eee0d7458f841712ca141c591435d90ee0a0c5328021143e4f8422a945886030a0c532817900ea008450f929f28222c7c20593ff104a1fdc18081b506fe216c58e430185062994a08840b0042287c0bc929f163e4ffc40d8851284e2c8c14c8b2902be2c5c1808b2b0e8e4ca459243018ce21b8a14cc28314ca05e403a8021143e59a414c868906025b2c2058b2b284e2c7c5918a49164e4ffc40d8851250e2c94b5184a107ed0a661418a650d1204e4486873f0eba5b14b7780f685070a6459383c3164a0a0c595872f04822bf458e835d078d0e9e20584c285330a641e18b2505062cac4bd8b1c85330e9c594829916420dfc46e429987862c942678298874f120450f8afd07862c941418b2b0e5e134c120854d10ae1dd403d83a7281e4cea109c85704264df2141c3c3164a0a0c14ccafd18be2c72141cafd07862c9409c890d09a6133c5948b210e7e1d74344830d01ee2c641f7829905062c521e3c3a107e90f0e23f9357038b11f4593416f8c3625a209cc16f164e0fa409c83cb004205bc593847d164a071458f416f82720f2c58f870f0c3218c40b7873307862c9497687470a362cac59185ff01aa505a1e1c63102de04e41e58b1f004207161e38a1e82730f0c59381c514ca04e42388b1f0c3211fc50f823d01a62c741d2961701f72e243fa8777104655a407d43c394ca11f409c41c5965257f40b7cb29164e0f0c2dd81c5164e1c3c1e58b1f02de4bb43a3851b165618d459143cb8e3a50041e543c3a6122ca20e2ca65027207142388b1e838b299457e813908fe287c03d823d0b76186406992910ee61ddc40d888108c618e421280c9088a15d20b7c13914ca008450f80d3164a2c9c39c861902de4c242dd863d0ef22204411844b08c505be09c8a65164a008450f861929d616ec9844139964a04e41f98b27165209040e28a1f02de0f0c59043f382720fa6afe8b2882732c940e28a1f078e04e20e2c241090207145938b2915fa134c1f18475163d0f8e39c93731a110f2e590845d0c4e18b42388b25164e0f2c33f84cd0272287c0108a652aea215457e88930b7a0e9c35643cb965249ac50f8021038a29920b7c4cf02dd04e609c823d163e18b458a8627164e1ccc1e5957482732c7c2388b2514ca2c7c3168b150c4e2c9c399871d048a500459084cd02720f2e93a8afc878f091406983cb09a60f1c53243cb827221743fb8b1d0fb62bf21e3c7350c321c742668b212576504424a840b1646141ca0c41c589022c9c39c82410c321c741e38b21099e56c442b88770c7a16ec9af81c4878f120459383c38e72186438e892916564d7c4a285bb164618f49b3898a838b24a4595416f84821ce430c890f12165184b27885110ae21743e5877510ee18f41e1816f162a18b458f941b089a4f820b7c57f048214cc1f480d111424aa427e80fd00b216842ec80310126170c43492070e9a0714a12816f0ef50f0e42b877500f649d49488b150c5a2c7a1dec07500090df639a872f181d0c4618887f8869741ec5018fa283af508c0eb43479e9a3d5c16a8f48854f34ac5704259849e4752129c5cd2d19093e12795c7233d093e228844f1fc1086628d84950432154438a95b4807700ec8ec4161806a37620a1c3352a7504a6302837c817b01b4400408f9b4604a2028c05103ba0ca41bf8021090203bc1a783d5079e0edc0878da7020611fc3a580bd0a0a07fc0c1836d06d2050c3f290d7089a058417992d501ee294ca11858b05b2023c3d1416180420be4309861906962fec129414386fe12043a58021049e050c25a8da313e2058417980f70d7e1ba466788a92c922e620b0c021096a265205ec05107aa120423f874b0206369c1258021076e043c1a189a3039e058416d82f3017a196a0b0c9a3039e072ca5384810e9600841db93b706d6356c457405186fe0084240834f06860a9c0a783d1076e) (ReplayFast.packedGroup 6 0x3fec3259043206212040268310844f192c8218227201e40c42c4823d05fe3b9431882d5117e114c3d0864f1eb248448208aa5055a0afa113c64b20860bfc77286310c9e410415e8ffb057e5b048198295044d0af681882ff1dca193c820864b2086162431882db200a33fc1718453105a3d62156d033057a51fa11ec23d05fe3b9415582ad1ff640a432590432062114c9a18f58857b08f424080c905fe0bd46c08d7b03f607c477282ef05a20a5415e42d18556099c3148631044e40cc2dc91ef2ad609cc168835716bd0af63259042847b193c820416188a640c201ac2ab00b600d40b091d90e9e1eb4113823d0f3e1ccc3c596a4852b0b5416d900e81275b04807947f05c6252c772829520820b4c04992410c961e7c90b82bd0ba60c7e0378610852b36042988647091e4ae414a831582ce001217fd03102220bfc4a3904285ff0444229844505fd0c4e930804925c2410c24090310623114c2228f592d7240da17fcf59206e0bc602296b884bf493c2af810f04be345403293990242000c06442bfa00a0afc80282f105fe3d64181c10f020a410caae9031089e40f217fc585006a02e43af42f18c62180c82183731eb2498c81e845120610b461b4836f20520cac00342bf853a17ec818426d84da0c1a137c2a524463a0a105c20b04c3173c072420b8d7203b60e6820b034a0ed40768d27079a08ce1788da681db008417d80ed0ae2158c4d9874501c903b610580210492056451383af064600940d283b5039a0fac11980e50e8a159407686290ab908c61188bb1172e4e8c5db42318a0e14345de420b82b2500c0b996cd01ca1d14359868519e907de5548ad8831f068c002412b80420ee2054c15500de008409587130902265c37b86fb0c22578c98785e507fe4dd40c78351094a07dc34480a883ef127c00f880100f1063e37b820a8257382408884810217325c00240f386924a3a078c2970ad604aa074c7172be10266010920f0e920c1a04ac70d06ce0c7a016d2bd0c0e31c200dc22903ee1c9c022939c80130dfc0024007800e43441e1907900120a7414f8f1d0a624532004c3c320f244d40218009229e162c8fc801a8013192c003802d1f42043c70580090c2d00b60169134801300242958302803744d400d8fa1021e55748a4844f01d102461ae92508037006c89a83c320f20b648a7802d8c96498c228914880370f0c83c88bf22690026b4880c907a6185a003cda71c2a098417b8009229a16bc00d802d229e001c7d083730012193c8a6402d8c8e164c18889d6803700140168fa10036453c18a9134805b0ef478e801b000e453a00dc009229a044400d4009812244941e19079005a3c742c28da705de43d4171809505aa1764920879f242e0fa415e8fa10012042c168901a812b369c17790f5078641e40168f1d0122449404a82d31f42042c80d818f066e0c4c0ee8e0a812b369c17790f5078641e40168f1d05560244892858505c6385c70992410f3e1e8490b9211111244fc04c8b5f06ae0afc7d0809504dd02660168f1d1b4e0bbc87a82e3078641e4920879f242e222489f87a12422024489282ab0b0a385c709833720360afc7d08095057a155c2ee85db0b860f2c2e040919b4e0bbc87a83c320f202447d0809905aa03a6082914e813302441e19079005a3c746d382ef21ea0b8c920879f242e487444480992272089cacf83ef1d7a08f49f54099878641e40168f1d0556369c17790f505c649043cf9217111244fc0488fa10146161417a8e151c2e384c2dc956b01d2453c2ec82bd0012026404b8161117a03bc11e8231203606243cb40e98146207a048c3c320f200b478e82ab0b0a369c17790f505ee0b8c70a8e171c260254169803b0f3e1e8490b921107d20af48a785570b8218c40488617227247bc1b5883a805b369c17a8e1507e603c41c6806504c2011468a8107240206940d6835d005a0fc407440f187e6369c17790f505ea0b8c1e18e15224a03c40038fa107ea03cc17f835687eb44946d382f5078641e470a833705fe406a1f9c94b229d09be15e85570bba176c2e0826f07971ccc34d93d485ff3454083956d05fd03ce89285bb228e1ae41e540f1878641e402280471f42406c19b888e812349043cf921d006a095c02d959f0f5a0fbc75e94a501e603c4399867f09a205b40488881000e5162048c837042a024425b42278b0a0aac113924087df1614155805b02c10c4e1e190790626532a1e5c6a71325025604a8093227e021487a43c38786453c1e5838c87d30b6c171952f21e90f2e087804d0786453caae80c72292028c224913e878f557437d892287870f0ca67800487870d3c9c8914f26860e360038fa086f706444ea435d8ed633e218ac44524a2028c89f4313912e0502180c6c50f7d0b9661593b518650abe21191c8839305240e4429985f6005c00f8db112b10a4e95e86fc838b011c0d9406f928e044400281c50c96185c7048d1d0c96185c70481c50042159c0378d9d01531a541db406f8c96185c08981031c1211d40888593084e01bc0748da7038a053c2af80a908810a0e5f380bb1679082e01083b913fe0ec20e2c111000a0084325859307720ec43458d48834700841d8415582220012046c04702aa02320d0c5190a2a30220aac1a102a905762b1855f1d65053624082fb0d5e331c2bb83d88023))))) (q (q (q (ReplayFast.packedGroup 6 0x365c16c803b24ca0a7419483331b4e370c6fd8127057a059a201c41f1c950f1e1e3828b04de390434f85390a6a14dc29984d51072209c22696ad1c7238f42338dbd1bc2115416b8e4509d62fba1e3c28b04de38d4720869f0a6e14cc1e3426f81060a2c01e826f080600f4041828b2a261fec90e84531d6a399c21284011a31100e041841f0806114c75a4403851600f4041826f871e114c7504083851604140418415000200f422384032d6209bc73740018a7214dc69c96b12d5a000401b882919ae201c21084111a6510564a385390a6a14cc23f8475193212542a244038a7214cc240841508e611f405c8a50878f1aa46dc40838a7214dc0378083084a107c67b8e3500b6104440488110c8a4c3c9388de1013638e2041ce410516392c34f8083128e14e4299848108ea185c2a2856f193d0e3e29b8533071e544a1c1d38b02810a2e1c18ebf078e0a2c74243c79caa100c6a883831d7e110c1e38eae883706644a344158a7214cc23e847317e1100e2238e54870739541c184531aa1100629c853727d90e0e72a810f2aba113c75741b183620e0c8cf42af855e46721ffc089010e244438243f79d8a3bbc2298ef682cf338c17b8166853341ec22990888293092401081490531004e009801d0a4d0fbe7a090b507de46ba1fac6bd03ad0e1e1c3809285d3121cae141c582f2092417481c524f90fce07b86cd07590fc69749391204d0fb63008ef487d70d1c16b82d91fdd07ae0f586fc83ef2e74ab38bba81272b640fb809285370fb414d82a91f050e1e1c383eb07da114c85b82a320a50fb67b782a31eb50e1e43f8453070d0fae14d82a91f06114c87540b59c1202d204bce09012d0fa6704876281e33824078435d9c120d721f3ce090d39006e704801a8273382409c402d9c1200b20a6ce090299075e70481d6879b38246c840a59c120292126ce0904990f2e7048726879338246ac43c39c12356a0ffce0903fd0efe70485e8877738246bd43b59c1221c21d6ce091ad10e36704883a86e7382450c43459c122f4a19fce0911550cee704842e80db382403640679c12019a006ce0900190cbe7048430864b3824216431b9c12105218bce0906890c56704833a813f382404f42c99c120b220b3ce0902cd0476704811c81ef382407b4313a84e1254885431184160f62131c68b075a00846db40fb8486186c06980fb10b508ce7048314835338241a8823304c606a41d983b9062e20fc2d242639c120d441318167079224741ec41a983520ee2187c585067d0ba670482490e45000e0bb800285831a24a13423d8e9208f2076c31b01da0eca145c06f06050246704809084df179418f425d8b4209ba10ac22f216d01f603e91d083fb4fd450041e18b1e002e19e800a828b340ca62413b835626ba05ac223039e019a02cc0592b023cc4b4c91a5069e483413c902f2b22345c8998335065e467a02cc0592b023cc202cd3431f820514b4c91a5006204ec05a81e11b4e43841718059054a24fa09dc13b21c207869a18fc1028a0774704834f241a53d46d3880b205e0bdc1b581e11156468a09dd3431f8200c42d381452d3246941a780590b420a949068da716be24b481782e302761d420a2c145241a40ba0a2d58103fa44cc08b93431f8200e41a7821504f248242b09591002a0b3c19a83bb028a050a10acf312686169c0fe9133022e4d0c7e080392d3246941a794d32b22369c19a865705c60854870880b06b24d0210ac0590b420a94498875083fb4d0cb4c91a5069e560413c92091e6215842b18d1702ba005400b91010b4e4384191832500b21684152835907760a2c3d787bd1b4e0b8c06782c1087a4b3202ac3fb00b633ca019c5870cae00cc18884df2cb21b7c36e87fb10061ff43c2805483e7010418841c1802212120b5c4eb0b91025e0fe80a309d636d4b79857103e50146010805107da0eda02ac4d904ca08d43e7814303820c3c32b811704ba01041fd8ac302d60efc2ec879d00aa0c4c2ce88c680ab015404b874c82d71a041f3816b022e097402083fb0fc61f9c3f087d911260854432886b2b4e53fc2ce86330baa0ba4310436f838251f455d91ed114e344402a821486a71f3c0a1432f822e4f22195c65726810c4eb7188992b4d0c461979512860717949684091820e024217fc41b084d0876aba88551126134c39a93c30d025b64a2241e583ca087408688f505ae2622004c11100110b4691a86b2857f0284924400b807e1aeca51800b0f4d08be0f4807d80fa112422291a0839301f42228449234201f4222844d03d23efa03ec1c91fa617d403e41c9821e03248c9844f040e46fa05ec721017905ce1178352818b382406240619c12018204ac71d012904560b981c880d301a426040c3822a150c06140ab8156174215ec71b092d06662408198855b0fb4200429594ee0084512423d84a2146c2a84213842650da113c35f005202dc512419980de4c3a0bad645174505867048c96821709244ac409382ea425a01ad031006a410c18184531eb100d601a8313000a00d41bf87b3272100d64a3811102c236040858947021e3d640888ee51ff6410401a819900de0584169809283330dfc03a9041207606d435c86a703322a82049d30f201d00d62c282bf02c2024c819803505a61ca4807416182c2089c7ac41618c9605848214227844e) (ReplayFast.packedGroup 6 0x7dc9b78bba84cb07dc23e8bba83db07b495941f783ee2c4428a934f173907de1328b9d03ee4e8c5e140f785e60b3c36580f683ef055451881f7176a2dbc5ce873d000a01d428391fc83ef150c145848100420c4c54481f72706374a145cb9d14624d3c2a1893d0a2a141c5888bb52ade4e0c5ce842904ca2dbc05c83e12c9a2e9425a843507fe0012132c54306fe2e740fb897b11662f0c2828507176a073cab79383096a05649a683d52d7a25420f9c23b0a2e18041f687030f7d077e34489448313479c1ec4095812a54ca0a5c025014214ea0a2c5830289050eac68d5715720e6457b411994e60e5c5a040ad9fca0b4c886407180e21b6421f404386d20b72018c0431c923bbc0188f6280df0f9c0a540399a563d8c01c8ff280d318a4312862719de583a031c64b13061212000d267000100f6000864b24c6000400bc06f06061012000c03d1f4600f47d88f870bb2096c165806300023b3421080f32a4a02b47d28f970ab607a2000c2cb023202b401e80631f62137c3fd92070002005c7cb4001866a0002031c03d05960a2c7d7403d815a2854165803d0692114c1f88453059600f41a4923500c645fc79384df0ff6481c00bc2cb069209e4904855f0ac6005cacc832306b23a0c99b833900d20dc417b8273071e044c3288306807b114c03191231c563c9c165803d023354941e0403d8cae00f41fd833508a2045c0f984df09b20ccc13287fb03be1cac0c487cf0232050a031c2cb2a6e10840799525142a07a422990fd2246459412d865722fe018c17687fb05720d4a148cbe9090228d20d6c13d005103c61b18087035a0a4417a83e903da03c2201c64b070d100608892ee87d71e9413a41ed810e02240f6403b816e00ea1dec3bd1e4204444a3917722ae496c1de8f210222455c4a39177008a5ae4222916883f348c415f41ef83de07e416e43e18486034c4a98666845f08bc81f404b8a36012a1e4c24902b251d21e3c17927810f1639f88d6868f0fac1a38ff905a640321c8c3cd07910e3e07b83c506290e261b4807886570cd419543458c2212142f28a5a864b35541dc42c985920c942134125824a0e441a24381814209b207ec4e10069034606880fd26ca4f321b7c8e911c10d165188a4d0712291a15fc64f057d07a60f481051e9e192c1a286170bca1bec8f143458c960c7a0f4d01d204e114c7a7844f03d2408a188c31107bd010e01e803700863b12199c657066a596218bcbf5152e0e945f141938326275215ec82f15160e945cf40b583ea02d2040c08116ed0a4e1bf82bd0626120417d864905250c4e1bf82bf82aa0c1a149c52d0e7e1bf414982fb12360c1a0bdc34502f6030215ec3d50edd0abe38194848047085c011428baa6e0012005c5810556002a099c64f026611cc24081c10d7102d605a84a884df11f423984210902070400242198c8603da101c60b0df906c624a84bd03fe14ba006c111084e044c0818475001a103c16e416794e629a41cc8a6682cb0dc42db8297003e0c5a046c08d1b4d049e1d8828f00f1047e77f8acd0067133c2698c7c80030004019411980020dba084c00110c1020e46d81650106098c08f8b6307022d8204dd36313b5025e036829681072d7c5e488db02ca0e241318bc680bb06c4157405b83ba0502025c2190e1a1c2c189403b817200a2000c05d0002020c01d805b012e012c2278615088639fa025c0010076016c02e80970096020c75584452d7239da01dc0831c9e000472284491c7200ec697805d0c2a025e00084aa80bb000401d805d021e34ba02ec10f00b700ec0418d4b089e3502000c5350a6e14cc000805b1c82025c04d8d6300ba00840848cf703220464575849515c5046601085390a6a11e428d8ada80bb017406480008137128404bc00100b6025c6b1804b051638f4b56882b10220afc6f0809b2dda38e204bc28b00b638f4b568827110a20c43c286551c82046404b94c11586392c2128cf6812f016c000828b06520cf413b8d9680bb081c000405b80020a2c02e805b1a1600dc0938d73012e5ac426f8e890ff613ac90e92830802119c73041279a1600dc14596b12d69016e02e80010516059c137805b0096080c25093771a0239bc01b96b080b709bc14582bd00b634040938d6a857b00dc0208cda80b7120414585370a660e3cb5895130ffe20f426a86a3057a049c02d8d6f1abe0efc6da416780ba000413781671a021b9c15eccdb051601041c78d130a6e14cc26f96b10ffe341c41e84eb1b6a135494186a319e211cc1df4167851600dcabd81270ff65ac490e840102ce0af46b58df91add0af637386d484df0a2c041826f006e049c22296b11d2509be04184451a31059e72d86e71acd025e0418ea1088a39ca02ec083012e3a84000810905f60114145805d1ae60104b5884451d12059c739409780020424a77826f010635f404b84451ad5025e000810905f601141f08097094d09be145800102120bec0228083026e0104b58838f084a3ad474784451cf6059e04b83e0800300ec1458d2f0002347c0208d3d071e351c093842519ad049e29b85332af60644a79400180765adc01d828b090e000201dc26f0106393c137828b078e00ea02dce9d0a6e14ccb538d788077100c29c85371c6a392c2128cf700b6104440787a9000a5a6401d8d972972358a01dc5872d32)) (q (ReplayFast.packedGroup 6 0x1d041de84b5078a2014304405780ae01dc2898081060e2e6451684731746034c9e98b6a8103015c183847b00a501de02b80531466020404c8f2303ee2e7c15e807708f62f0203bc0fb00ed020602b80530a0a08c45198bbd173e4d5c5e08081018e02d404f8a8b177a2ccc26993fd03ee0ec446e40b5977a058c05a96c91665031e5458b9f06fe0e9432780e71b9607da05aca8b016a0dfc1d2864f01731ae40fb40b59466027e122955681032ef44f88277175e032c266813303ed015e029802108fe08c402b8941177a2a2c5cf89f12abe2ccc0fb84952956117c38582530da1015e23f851309022ee40108a8500ae2e6411f847502e9014e02984e908fe014c274850501022c4c286809f1615020602984e90a3228cc05b8080813f287458280b514c6031c05c839707162c0404f8b028173287423e80b9161d031e50e81f7018e11f458740c7874a02e607d80b8816b2c1412196a304a208f40fb8b0f0bfe02d40af894f04fa05bc05cc471160d02d65828b01055e1b92040cb9f146611c45d396dd08fa2f0203bc471174d014e03b8053130614141a68081060e192c366924481030084542823509022ee45cc8b6b182602ec30188b90fe21fd43f78ba3106a1f643c987c305be0acc05c81bb03b2078c5c78137027a0ad45be8b73029e033c140808103ee02d425440818d9a1cfc0ef830d17520204a2f8b86817312045dc8c130fe220d40108a85246e02d40fb80a9078902d6243849528ba2ea203bc05313062c32029c5050a86145459786cd016a014cb3f84c71a45014e3258a6300a61b3403b8b09092a13fca158475101901de58785f50482133c23a841280a72c3c39c85f514c609042a18a1d044e00a49ef84fb160e2bfc31680eb00a62c24267816d0932066c383885310ae12e440a877510ee102c07c863908de01dc75e8345085248742be8d0508ad014e24a84c5082e51ac02940b58a0a150c5978515016a128c24a8b050866593205ac4a30d9a008439f890909360c6c3438203060d02865b58505269e2d8a04fc68b0756519a04dc48723e1006e04c809f013609240108307020a193c13780a100360b742d28491084e06941788207031502860f8809a813f0084183813301370264010809f01360f542968be7186a369c18380a10e8218a40a686b31a4e233c3438202814309240ac852d0412072c0a883d307aa00841d98da7060e26743a0938525f603dc18a81e5251e0f2405a409b8132323404f8021149605641248be70136319c1ec83e50d8a253c1a183af00160c3c62c8c8b0a0a148c34095ad190202e430281c7283a1b1c2a088a7113e0acc15a84870fd6042460a8115276a1f3430c853b119210a4a288c728137026464680211496082c1e7809a813f05640668099013e14142968523191a32043618099191a30d40108a4b02b22f9c1ec80b90c0a082c645850325a600d47d988a5066e4c4a04fc1590492253c04c83d5191a0f3c6338be702b2092429e8c790042292c62c81710d06027c1ab8309019a148c6409243017218143f187e70d8e1f643f582b3056a0d843e68c150502033c639409f84ce02641ea8c8d079e319c5f38159049214f40108a4b013e082442f815109524bc424f80490ac609ea04fc5050a4632040e380b90c0a1b1c17082b3056a1f1c60a87eb0f9a30fc63984290541026e04d80b90c0a1b6c1ef8099134a30d404f86eb114a1f14b378b98813f1b6c1ef809907b207340ac82490a0a147410482770c7e028c0a481591ab9026e36d8be701320f7a03ec89d076e0ef2009c3d7018e0f7a005c02105f60924009830f0216002c02683068017002c01082fb061e0924009810b00fa240415d407d8492253c04f82f7014605e41ab86630949002e01082fb0492004c18783d50216253c04c81dd0652061cb6681b52d8e25841bf834f0686028c050831301360a5c8f7859b10fa0c1c318813f001601f410a81e11e8e0aac85d41e18892078210ad0a905563ce20f0d10f07de0b5485a400b830e002c11781410f0a072488891b12386452c85b825b07fa177c32b858f0f35002e0ed800b03c21a7c2df886d10ce526413890190dc240520f0cee105563fd2005c021030e05043be877f0f0248443d293590d3e07840059073213e418432b83fd292d002e01f800b116e09d20f0d1451e7a476c857413f83ee04fc19181e103b61a7c2e089f110de18143c18141207107861178215039207847a1432380fa00d40ed85c12c6a0502189c02105f60c3c124801302162584050939d04d90c3e1248013129e008400a80892d9a4e74b6383cf24ee0c1c136865107e9004e01082fb00250c0e52c8a5f13ba294215dc089010e0564124802105f60f2c0854277839e0f1a056c53f015a0b5416c8f90812b1c5404a425fa89a12241de40c7a5f60aea04ec6290a75013613b834f09020134063809d2a8a09b412f8004854f1cf464941658e1a059200dc021003507561da81d4829700540a54039854e00e217bc10706b90bce1aa803481af044406b404fa64a013a00dc21b00350bb614f830e859b05dc16642d3820e0cea145c021076d099601d8a3d0176288a0fbc2ed14622e740fb8bbb04ca0a2c5df8bc30bfe147c16942ed83ee11fc5dd428b973a07dc5dd852b04ca2efc1458a3106ee5b74169c47117490ae669d94848517) (q (ReplayFast.packedGroup 6 0x1e2039c10f11e5015608784ca806f00c423f80210902020401b804b013233045a88af1046a322439891eb07421fd43f788190f8601cc23a8c9d289e399405d851902fa32d422c82b30852290c0574037810200c423f8111004212040398475289e043cb09808f019e513c0788c73167a26f4141861b0a323b647e0940b006e220443d879310461f0c0f380b32dae08440de859100aa1192078c2b9117214645a240cf991a22e4650408f96d62f9c54e8bf10742590a040c0cf022a00c4194847f00421204b09811903e6507c28b80f101320204429934f18d21f0c40a8875011e1efca2486eb017605f435f86c11906564c22d82b32cb2076410e8a5d18b50466010847f2c2612049d18b3f1252186c23a8b38819f00c423f80210232033c09c8a7516860e8445995670a0a133c0968b4a819f12040678c908273045423a851505ce4d3c30d8c76825b0e54251411996261f5c5cf4115806200a408a8b7117da008455183a1269504560188029090249e402540f18602507c429878f0a2e56cc16b87de819f4e8c24087d716b1023e2408128810311fc010848114e22bc46268ad280631204018808107aa023a040c3d508ea05541bf803108fe120404c80811732590c5d140818902026423f802101020422018c111000a058c1a780a903ba0ca408880f10372043c01883cf0206369c0678225111a21cc1ba88f306f60a7469f814105b61e0471383ea819f092c24092d5077e478416e81f9019e1e62078c10f069e02a408880f1015204441e792d500a20eac24094ed23de4c2403c410ba1663db4229909482132e7c53f8b9917262d8c02982411d21037e06f8b7081fb11fc01080fb01fa2e2411f824715e903f630d861d183103ee010848115f232c42678cc081bf014c4598a8501be2e8a07bc19519660e4a079c3690b4503c61d480e78392566a06fc23f02dd0366470836f11cd033611f82b881972cf409e8c34818f3de486c845321a5005e00b818080c704440c08063030210142f28473063d03062f8862a817f11a40b3839f023102e614c8f60816b007400a94c8815f043cad140a980e6251a04bc2f50b4a025a04fc22304362314197409b89a60ef204cc307173605541bf847f1772020602988b280ef00140448261000a098c6b0808700ee0bec303853b05f2009410d832080ef4d8c0164007801e001a020c2cd290500d60239520801f043416c812c800f003c85d80492412001c09b800f05e642ea003c00f21760124003920b23a1001e00790bb000e100487691cd235200d40208145135e460a003d1a9001e42ec024920b00ee460c01a81872da20204003832d2645020600780f3217501de00795812175003e03b800f230501de1bf842523a20aa403b400f84ce10948e8808121da42ec21091b3135e46a48e6829f030e06ac07e8035000e527c00783050ff60d64194921d0f5627348e3408182220bec85d94df235226bc0c380f101fa001a03bc25f017101ce0aa89230332120437b86f10df602a410b82210446265c0399679034501ce6d38481014a01e40a786aa80db00842408ad3167e04f461b404b80e6012c602851500d9012e5f480e51a6201dc605802900960204606404b8052039454f804b17f214ac60284cf2acd02064bd8f23180901de014804b17f2039454f816d09a201dc602852b181a1cac5f4823f074a37fc0fe87f1026e14a441a95ef094901de5f480e500ee30341498a9f00962fe4b3e88b30fe2141c41a8c010136517203bc0e5153e01dc06c404b8096039454f406da69e2fa2025cbe9009602040368c0a810302040258c0501322db42e385cd09922fa41d088b30a0a0c1c088800502c2144c3888c0c81331c2c3879261046502063448081091a0dfc9af8c0d009630144bd8be881031a249af8c0d00963014040870b29562fa46008509096622ca025c08117d208fc7918c0b074a37fc3fa87eb104614ac606804b18021b0c907870d08e211fc5f98a3b0856034c28684e308c2121c1d34081805208d40408c0d17d202645ee838b0b8a301404f93930fea1facb6f85112756113462a4099810230340148be927261fd43f58183015e302c1608098815f0204606802917d24e4c3fa885911760e94602804b24721064600409f8096300204cd23905d23002040c02901022fa439f8099180a077c4778c0106fe063204cd36f060d02061a08983180901de42e87f72cfa2fa2036d55f1809015e12c824d00b9014e282805300ae01b403b815507aa0f4c6d380df0496008424082e3003214141d883b90d161cfc04f80f7013202040bd8150813f0f5401083b907621a2c6d380df04960b8c00c8505002a007405f8959055a027c0cc838d26e202ba04fc73f0a0a4e1417c81a90d65026601083b90e7e1a2c6d380df0496120417180190a0a0f0c07b80810182132c24081611a9102066d3817f051a01e409c89eb270901de029850500ae01dc04c894701020a4c0c0409980a6015c1ea80771b4e0c1c1718019076210341dc4081860e0f540408133077102060fd82d3000901de4d5805280db55bc1ea806d00420564065810505e20f144a8406daade0f4c96a83d52706073c295829300ee01b4054938480db092c0e78da701be0b7424082930d9a06dc9c1852b064a01e40368185133212d41de40779b4e1b341838629064a) (ReplayFast.packedGroup 6 0xcc23f8481006e096403984a705a20c2c0b5817326e2075432c811304e6369a021c00d006200dc02184ab094e012c0d1812b0e7e1a2c08181131b4e0f5c3798081079a0294af8404b806602a423f8111004207a408795a3045a05ac0c880011539010e01b8031001a04441eb86cf000a00660108031006e264423f96130066006400680a90902068c0958325241a1cfc4ff83c50c3216ec18593710a9221cc0258269013100de00680a900621204296810f02064e1425583d3030222bc0f792d50712068a019c019001a02a4018802111661414251839b0956547c0c081030226068c095873f078a010c0f5401988fe008400c8ad1006200cc065848119122f9c05482830c06014423f801917ce1204644860300660a0c0108031186a02a44c881030226047495f8d991ee100ce240847f003232240188c3517ce003405480090a5a043c3018033030222bc01b920d0b9202b471384511ee209a40294051821e3d5a00cc0510042006454a848115a6180c39c800d015200c402a80090a5a043c0c088af006e483456785c90a0e02b202ac137152a29a44c8851501763f9408d8ca880a3008400c8a9509022b4c3018031155e00cc53485150176257442987c32cde29fa019c00d015214b408788af134635c423a8ca6803300640188051165a2f242408031186e0b9c30d803280a312040188019186e090400680a90012043c2968181006e22bc61984290a0e262c1e993e905c900de0548031078a04aa019c475185d006600680590066003439f80310152006428281ea8033090401b92a110ae21dc39c80510066003439f89ff0b7618f430c861d1332006448e403780a2090423f8481006e320c0338b3f00aa0f6c28581c30dfe1e343c7884310a6139c2a3848724720372033c00d00b314b4054800d0066040c125803700a2128c021d3850e7e019c0c181ef095500de0548033078a0032019c051008600340188021090200cc0a18c8f09a655d442a88530f1220d43c780371906016459f80bb041d0166240824b23e2073c081848705ba51740c18c7a806f12040198c8f08fe5674010803102860144021800d00aa00dc63d8937106604dc2438238806f11fc2408c8f2b3a0154081824b004200c40a180a903060ac41dc803680ab00c42408b3f00da046a019c0510086090402a84d3006611d49fe8c75190a186c301882080ab0904ad888530f1e010c00680310042016401880210772015202cc2932b7e02fa02ad5b110ae21dc054811101de180c1758f2722ba18e4aa1810f015e031c042803c80a300c4088818e808700c40218bd7070a06745f5805103460ef2028c00d006200842678be50d120ec4a344043801a010c028868b099e2f94a09841f26bd0146240804b0482010c345800d08ea2f8c30d93690b764d7a021c481009609045f584d308ea2f8c1f18b62801b0554028886306fe11fc0188559021e010c054800d246a0154457887307f20cf41ef8205111901560108031076217342e3847509020efc916884b063a257a006c055021e02a400680e680ab008401883b100a20dfc23f85590226040c0878481009602a408885bb001a089423a805507520a949068279111a0fe42b183350b460e441b48d4280ab037c084400d88ea48b401080310762369c081811108ea109c02a800d0156083403f80c080ab12046d38031004216c409340518062068c021805900e2120423f8051289e02a401881110d16369c02a807d06d2435c35883d9010203a403c40818586075a03ec1030062168a038c103006200841d883650b4501660898103006200841d882790ac60e440189209005e00841d883590152120423f8051289e0164906810f022201c476c835b1e8e165c05d832a80e300c4904801504f21584240847f00a2513c054969903a2010c01083b106b20164906810f0d3201f403891d104ba43b203ec03100420ec408180f280e302a40388f5706663e7a038c0a9088e02ec23a843d0b96223202ac47f004212045cc8a85177a014c066809880a3043c02a80510152096202ac48100fa014405480310a46043c03985c926e2265413c920907b207d403c815d002a01c2028c07d00a2148c02a407d80620f7a02ac48100aa04a4466847f004201f43b680dd08ea2b2c30d863b1252220412080d5159d01f601880210206168c0c183b080a30154054807d0a26043c457808100a21724056920d0955020605480550a26043c457803108fe008406e8475159648b430d80ad1252483438c961280fb1204094847f0042324456b876d048211d463b861b1dea014409a405586fe559c459897b0a0a141c040837f1166141c05480550a0a559c4bd824700fa051cb2182c50c3216ec047805108ea326a047c11108ea109c07e922d2636036c17c40518062014203ec03108fe120403e4081806211fc240860300fb03ec65e8051892a51ac1ec4043825600c6088803106a20012018c03102a900de08780af25aa00f2018c08f015200c4010847f2c260444240837f0516014401b85bb083e504c0404037811e11d4054803707a204440108481000a01cc03e835125aa0144b31820d0085023e0548037029e044439f800506a2023c379833f059208cc342868901ae007c1e28dee811f0444b3c800481032fec572811f0c060b12021c037029e120408181130086)))) (q (q (ReplayFast.packedGroup 6 0x10402780a5256a13d42524041801e02741db400f8056192c0058015130611cc32784071b4e0b8c0b486510c8618c434c804106520d441d783ab068e003c0ed8a4919fe03648f7864d0b3e0a242df886f10da1e0c43393f9011604c44ca84e5017a064402d8058808311cc02083b1008b013c186854b0d9a0f62020c473062200c452486870882109a00ac34f04f248242b0801508e610f2015c4732459002e005802a807f1f5c028401197c6012c5f380d30ae61cd40088bea804f003c34f899480130afc0268005004e454c0208fa300f241ec8ad8009084207a48a8803f008a434c02f8dcd05d9011600482db21ee369c0f482e318d6457a020c0bf004f009c002804d008243dc6d380a922ba5af47d1907b00f20b8c4478329008a02c40144045ad7a005c2108fa3016e45441de856d008a12bc6709154808352c4013c005009a02a48ae907b222e009cb5e8fa30082011c0f4833124ca1e7c903806321ee0214b7a90d3012602ca031d07b2d7a3e8c054915d222e010402381e9066249943cf92172d7a3e8c054915d1b9a54ba020d6bd1f46445c054915d20f65b4c8ad80630f3e485c05d8093010a372487b96f9008102ee903825701760214b7a90d301670b8ca5f80b2817743dc2ec80ba80c7445c054915d20f636149328093066201946e481e9034e01041f382f500c5009e88b8005009a01e483d96d322a602fc7d18d9521ee009c061803f0181009e7d1879f004e382a061c2750662030600481e8804f001402680790006485c0138888817f02a48ef40bb884245441fe859f0f3a195c8af40b38842454203cc0b3020a01e2059c34b1b2a065a026c0b3009a006a059c0051f460ef4212915b22be1ae434f808f0163000c00d408188e60202030c0612cfd02be292919080231ae4008801a81571c740b240a3863203b204fc0e10051027600880e48137194410c4091847608dc0284079883600f2005c01b0122382c1038201026601e4005895080f3006c32781330ca2369c03c80911c160ee41db8343013608a417a80eb04fe109a04dc01b1b4e18a41dd836906da01fc0a581d68077218c2354001800200ea01bc001006d026643181ec80ef000403b406f90c601ba047c00104c902360008226810300040e0407f800209b203ec001018501e6000899e80e70004115407190c62e52036c86303a5019e4318d7680c7218c1b9406190c61d7202ec86312290166000825480af00045124055800228fa028c0011471012e0008a34808b000451b403b84ca0d7c01d80bb07462882007c10d001e2602018c74108e60fca017c003000900ae240800500060322012c2132ae900860bb80030509006e0008306801b30a45b884b118410026023810700c20314a644003801a0024043848105f6022448f80030492056432588c507fe06cc2d281210ad200ac02880a32aba062a006c00909020bec1ff802500060564462808908e60e0432595a3245a02746d340039a8a0024124815900064fc40354009890233e4aa080090c9611ccad18bad00c50026001864f0c8619443b7815b257a0c32001c47d1a8a0024001800d049205646038be70e6e120451c807508e6253c5f88491037d003623e8c0717ce1cdc2408075199211cc0104003801235142408003147a003410f809b141d003624080091a8a000c51e86310522061c00683a3052900360ac88b30a0a002a001c0091a8a000c240864b0c6201d4239800d02b20924462800b129e055c282852d116600c4136922d23bd00360048d45000611f403a800d2a922fec1de8293062e0df4576400d8012351403a94b7077a003400d824527ca4a4200dca9517d651145eb400d97ea134c54b40098c9e058c24082fb0012003467c8e0d000655246a2889d0c96006c47f809f03fe12aa00dc1e9065207740178045009217f41a580b1059654741e7812f10060b3c08b87a90ae20c9c8918f9724ca41aa006c159010e0032004c04b003609240ac8d4508fa120403a800b129e0ef4282852d0011006e025824902b2061c6a2832903ba11f424080750016253c282852d0a4611cc00d805500130494004849080ab07a41c180548037006c15391fd02a5015645984db2b5a0c0c0df82431942230c64c404b88fa000c6a2804b023e0154240816300ae383467c8d5c80af351423e864b090201d445795a3099614b401b405589020a1c02295451b6202741ea837904d603da025c3bd0526351423e864b090201d4025824f006d012e325848105e2557402e40038096092424082fb00ca02340d98da705b60bd40018d9b00a25574005405189020bec4b6808908e6148c15b404b89020bec68a840105b60194046832903ba192c01981b9009600cc1e783d5090233e417d8d150802369c17a82db00ca023423e864b0086129c25581b1282603fa025cc29132a0d1c0c98e2680870ef41658bfa806f30a40808009140900ce03285cf0e8a00b2018c29117da03e412291fb276500865f38a39037e2fc200cc4f10a5d003646281c480130a9c8fe40018012003405480310042010c00083bd006614b424180732dee0062019c0310152003402183bd034604ac34583c50e7e015a000c033001a02a4018847f0042120401b81e9021e02bc0c0852d0a420c2c2e48001035a2a7201bc10f0062068c054812b0d1600341e2873f0086) (ReplayFast.packedGroup 5 0x166401a888d200633ac42440079efe3e142228f7a800311cc004809d0002002423e837f001a003c00380532d0d003e3258a9d152a22cc28280610a1d001e0068001001211f41bf864b000e014402588b312f614140308054800f003c004800d0756369c17189af0c9e0ca4003922d00f6002c325842707ee47bc88990d7111e237a006c47d00fa00241bf800101ea00340d7807318ae01ec0128bf10f922f9a006c009076e26bc23e864f000e00043258bfb05fe1a542cc884b01350026002800d08fa193c0078329000e48b400084290c96000c01480090022005400b80130ca2027c46b81a0802f0004006847d0016001c3278003001e0ca4043806f001210a49168011002a100c034808900da4ad400b8a5d02ad005e1ab83d1015600c2009c00b0c96004c17e40158016014c050808d124e07da008c003005211f404880750016192c019807700210026005864b001238bc05c40138552042a006c005000202d421e85690c9e001c916800c80230e1c00e400d88fa1084001802900ea002c3258011007e0b1c3ba87f3272600349738033282630a4021400d8016192c00a83870019003e00c800f003e11f43278013000e48b4000800b002a005c95a81230ca2026c0cf83711161005600a800b0805007e0008082803b015c5b280d116b900660078004802b002c0508016802700bc007cda70c5248b4007922b0bda026c386801505f2038c21d82230c9e004c00c83b306ce22c200cd22d1b4e18a4007922b0bda0be4071843b01361c3400a864b078a0c4200acd4d0771004e00580af2a660f640518094801f01a49168da7001e0ee41d887450089003e034864b001e329c27992810025003e00a83b31b4e48b400c868710021a14007801f1cd622c200cc01507661d1403483ad07e6062200acda7245a0dac1b1828f001e026c26b88b0801f4a041248096800f001c1a789ec800f00144f689e9009209ec2b0843d003a02d403784ee8003003c6a2800f000a00ac0078015001600f4325863100ea11f40018421084a0004010871f02d2389c32689950c8619441fd859f0d4e16fc0fb886905360aa47b88f5d292e001c2808037015a057c011801914ba067a003c00b0c960f4401880ab1ebe195c003402188e60e7400ac00f0056002c01e876f00d60014015800f00420f5c1ef86cf0f7605dc04480870b6600ec0188071014e0dc403f400f8056002c3258631002a193c0b4800f084204ec32680391c4e167c0138408801f00ac0058da70ca2190c239800f00820ecc1dc804f0a960f5c05783d8808300ac325800b002a11cc32784071b4e0b8c0b486510c620d440ed8cff01b2)) (q (ReplayFast.packedGroup 2 0x1a9c0fb82a910e64a3c98883d11335003e6d3842500060004177800d9a8a001a004cda70006109400086b900120bbc003c00b0c96568c07388f30d4e07dc04782a3000d00266d3800307ae137419483dd0db6190c3288473084a0004005864b00fe568c07388f3115e12b4353833f033e0dc403383f906b2) (q (ReplayFast.packedGroup 1 0x39c47980030d4e0194200802d03ee0aa44394003884a000c000800c800f02246d3842500060004005864b00120264007807700ba568c07388f3000e) (ReplayFast.packedGroup 0 0xd847d0102001432884250002002c32580072b46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34458 : (runProg 6 (evenMask 217) (s34458,get4 s34458 0) p34458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h84 h86 h88 h94 h96 h98 h100 h102 h104 h106 h108 h122
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R Z7063 u108 108),(R u1 Z3 1)⟩,⟨(R u94 Z714 94),Z4714,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5409 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,Z6416,Z2768,Z2768⟩⟩,⟨⟨(R Z165 u36 36),Z3831,Z7232,(R Z165 u36 36)⟩,⟨Z917,(R Z4929 u84 84),Z917,Z917⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5743 u96 96),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u63 Z3025 63),Z6624,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4112,(R Z7451 u98 98),(R u88 Z382 88)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5059 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2345,Z5999,Z2345,Z2345⟩,⟨(R u63 Z3234 63),(R Z6774 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4380 u96 96),(R Z7686 u122 122),(R u79 Z556 79)⟩,⟨Z1395,(R Z5233 u84 84),Z1395,Z1395⟩,⟨(R u49 Z2543 49),(R Z6166 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z6927 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3684,(R Z7113 u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z747 79),(R Z4757 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5509,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2829,Z6472,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z226 65),Z3874,Z7263,(R u65 Z226 65)⟩,⟨Z978,(R Z4950 u86 86),Z978,Z978⟩,⟨(R u106 Z2169 106),Z5834,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3086,(R Z6683 u108 108),Z3086,Z3086⟩⟩,⟨⟨Z429,Z4176,Z7575,Z429⟩,⟨Z1283,(R Z5082 u86 86),Z1283,Z1283⟩,⟨(R u106 Z2380 106),Z6032,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3259 127),(R Z6824 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z593,Z4456,(R Z7763 u98 98),Z593⟩,⟨Z1411,(R Z5286 u84 84),Z1411,Z1411⟩,⟨(R u49 Z2598 49),Z6204,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R Z6970 u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,(R Z7171 u122 122),(R u1 Z44 1)⟩,⟨(R u15 Z765 15),Z4822,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,Z5572,Z1923,Z1923⟩,⟨(R u88 Z2892 88),(R (R Z6551 u98 98) u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z284,Z3990,Z7298,Z284⟩,⟨Z1049,Z4987,Z1049,Z1049⟩,⟨Z2235,Z5870,Z2235,Z2235⟩,⟨(R u63 Z3125 63),(R Z6712 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4250 u84 84),Z7621,(R Z482 u42 42)⟩,⟨(R Z1311 u30 30),(R Z5146 u96 96),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6087,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6880 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4540 u96 96),Z7813,(R u15 Z621 15)⟩,⟨(R u94 Z1478 94),(R Z5311 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2670 u36 36),(R Z6254 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3525,(R Z6999 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R Z7197 u108 108),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4901,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1999 u40 40),Z5645,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6583 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4052,(R Z7360 u98 98),(R u79 Z335 79)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5042,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2312,Z5964,Z2312,Z2312⟩,⟨Z3194,(R Z6743 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u106 Z503 106),Z4318,Z7652,(R u106 Z503 106)⟩,⟨Z1367,(R (R Z5195 u84 84) u86 86),Z1367,Z1367⟩,⟨(R u113 Z2526 113),Z6124,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,Z6905,Z3351,Z3351⟩⟩,⟨⟨Z689,Z4676,Z689,Z689⟩,⟨Z1553,(R Z5359 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2727 113),(R Z6311 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,(R Z7029 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3645,Z7070,(R u1 Z8 1)⟩,⟨Z719,Z4732,Z719,Z719⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5414 u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2781,Z6436,Z2781,Z2781⟩⟩,⟨⟨(R u100 Z182 100),Z3847,Z7236,(R u100 Z182 100)⟩,⟨Z940,(R Z4935 u84 84),Z940,Z940⟩,⟨Z2095,(R Z5747 u96 96),Z2095,Z2095⟩,⟨(R u127 Z3050 127),(R Z6655 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4122 u84 84),(R Z7480 u108 108),(R u104 Z392 104)⟩,⟨Z1235,(R Z5067 u84 84),Z1235,Z1235⟩,⟨Z2351,Z6008,Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z6783 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z567,Z4400,(R Z7739 u98 98),Z567⟩,⟨Z1399,(R Z5244 u84 84),Z1399,Z1399⟩,⟨(R u49 Z2547 49),Z6174,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R Z6936 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3699,(R Z7117 u122 122),(R u65 Z30 65)⟩,⟨(R u79 Z751 79),(R (R Z4773 u84 84) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z5519,Z1871,Z1871⟩,⟨(R u127 Z2841 127),Z6482,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R Z7271 u122 122),(R u65 Z237 65)⟩,⟨Z985,Z4962,Z985,Z985⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),Z5857,(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,⟨Z3093,Z6692,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z441 65),Z4188,(R Z7589 u98 98),(R u65 Z441 65)⟩,⟨Z1288,(R Z5086 u86 86),Z1288,Z1288⟩,⟨(R u106 Z2387 106),Z6044,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3264,(R Z6828 u122 122),Z3264,Z3264⟩⟩,⟨⟨Z603,(R Z4472 u96 96),(R (R Z7768 u98 98) u122 122),Z603⟩,⟨Z1423,(R Z5299 u84 84),Z1423,Z1423⟩,⟨(R u113 Z2621 113),Z6222,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,Z6976,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,Z7176,(R u65 Z64 65)⟩,⟨(R u79 Z785 79),(R Z4853 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1932 38),Z5576,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u88 Z2900 88),(R Z6558 u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4006 u96 96),(R Z7322 u98 98),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1070 u86 86),Z4998,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2240 u108 108),Z5886,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),Z6716,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z486,(R Z4282 u86 86),(R Z7629 u122 122),Z486⟩,⟨(R u94 Z1319 94),Z5179,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2477,Z6092,Z2477,Z2477⟩,⟨(R u127 Z3298 127),Z6884,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4548 u96 96),(R Z7844 u108 108),(R u79 Z645 79)⟩,⟨(R u94 Z1482 94),(R (R Z5329 u86 86) u96 96),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2684,Z6264,Z2684,Z2684⟩,⟨Z3534,Z7007,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R Z7201 u122 122),(R u65 Z126 65)⟩,⟨Z875,(R Z4910 u96 96),Z875,Z875⟩,⟨(R u104 Z2006 104),(R Z5660 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),Z6596,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4064,(R (R Z7391 u108 108) u122 122),(R u79 Z344 79)⟩,⟨Z1148,Z5046,Z1148,Z1148⟩,⟨Z2319,Z5972,Z2319,Z2319⟩,⟨(R Z3201 u30 30),Z6749,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z512,(R Z4328 u96 96),(R Z7662 u108 108),Z512⟩,⟨Z1375,(R (R Z5203 u84 84) u86 86),Z1375,Z1375⟩,⟨(R u113 Z2530 113),Z6136,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,Z6911,Z3359,Z3359⟩⟩,⟨⟨(R Z696 u30 30),Z4685,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5370 u86 86) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),Z6328,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3596,(R Z7035 u122 122),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R Z7097 u98 98),(R u1 Z18 1)⟩,⟨(R u15 Z732 15),Z4737,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1787 u36 36),Z5418,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6444,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z199 1),Z3859,(R Z7251 u98 98),(R u1 Z199 1)⟩,⟨(R Z964 u84 84),(R Z4939 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2107 u42 42),(R Z5751 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3061 127),Z6664,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4130,Z7486,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1260,(R Z5071 u84 84),Z1260,Z1260⟩,⟨Z2358,Z6016,Z2358,Z2358⟩,⟨(R u127 Z3251 127),Z6790,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z580,Z4408,(R Z7744 u98 98),Z580⟩,⟨Z1403,(R Z5255 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2551 49),Z6186,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3455,Z6942,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,(R (R Z7136 u98 98) u122 122),(R u1 Z36 1)⟩,⟨(R u79 Z755 79),(R Z4782 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,(R Z5536 u96 96),Z1897,Z1897⟩,⟨Z2859,(R Z6492 u122 122),Z2859,Z2859⟩⟩,⟨⟨Z247,Z3884,(R (R Z7286 u108 108) u122 122),Z247⟩,⟨(R Z996 u24 24),Z4971,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2193,Z5861,Z2193,Z2193⟩,⟨Z3115,(R Z6700 u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z450 65),(R Z4199 u84 84),(R Z7594 u98 98),(R u65 Z450 65)⟩,⟨Z1296,Z5111,Z1296,Z1296⟩,⟨Z2401,(R Z6064 u98 98),Z2401,Z2401⟩,⟨(R u63 Z3268 63),(R Z6846 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4508,Z7794,(R Z613 u108 108)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5303 u84 84),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2632 113),(R Z6230 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,Z6980,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3758,Z7185,(R Z87 u98 98)⟩,⟨(R u79 Z791 79),Z4879,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1942 38),Z5582,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6564 u98 98),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z4028,(R Z7331 u122 122),(R u15 Z308 15)⟩,⟨Z1075,(R Z5008 u96 96),Z1075,Z1075⟩,⟨Z2252,(R Z5934 u108 108),Z2252,Z2252⟩,⟨(R u127 Z3162 127),Z6723,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4298 u86 86),(R Z7643 u98 98),(R u106 Z492 106)⟩,⟨(R u94 Z1326 94),Z5187,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2503 u108 108),(R Z6099 u122 122),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3319,(R Z6891 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z656 79),Z4630,(R Z7852 u122 122),(R u79 Z656 79)⟩,⟨(R u94 Z1533 94),(R Z5337 u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2695 u84 84),Z6280,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3560,Z7012,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,Z7221,(R u65 Z130 65)⟩,⟨Z887,Z4918,Z887,Z887⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5726 u96 96),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2978,Z6608,Z2978,Z2978⟩⟩,⟨⟨Z354,(R Z4078 u96 96),(R Z7413 u98 98),Z354⟩,⟨(R u88 Z1158 88),Z5051,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2329,Z5983,Z2329,Z2329⟩,⟨(R u94 Z3212 94),Z6756,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4350,Z7676,(R u15 Z531 15)⟩,⟨Z1382,(R (R Z5207 u84 84) u86 86),Z1382,Z1382⟩,⟨(R u113 Z2534 113),Z6148,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z6915,Z3380,Z3380⟩⟩,⟨⟨(R u94 Z705 94),Z4696,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5393 u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2745 113),(R Z6346 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,Z7041,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7105,(R u65 Z22 65)⟩,⟨(R u79 Z743 79),Z4748,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1797 100),Z5487,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2806,(R Z6448 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z211 1),Z3864,(R Z7255 u98 98),(R u1 Z211 1)⟩,⟨Z969,(R Z4946 u86 86),Z969,Z969⟩,⟨(R u106 Z2113 106),Z5828,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3071,(R Z6676 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4148 u96 96),Z7569,(R u1 Z415 1)⟩,⟨Z1267,(R Z5075 u86 86),Z1267,Z1267⟩,⟨(R u38 Z2368 38),Z6023,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3255 127),(R Z6813 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z585,(R Z4428 u96 96),(R Z7757 u98 98),Z585⟩,⟨Z1407,(R (R Z5264 u84 84) u96 96),Z1407,Z1407⟩,⟨(R (R Z2593 u98 98) u122 122),(R Z6196 u98 98),(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,⟨Z3464,(R Z6961 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,(R Z7165 u108 108),(R u1 Z40 1)⟩,⟨(R u15 Z761 15),(R Z4795 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),(R Z5540 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6539 u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z263 38),Z3978,(R Z7291 u122 122),(R u38 Z263 38)⟩,⟨Z1032,Z4976,Z1032,Z1032⟩,⟨Z2214,Z5865,Z2214,Z2214⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6706 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z460,(R Z4238 u84 84),(R Z7604 u122 122),Z460⟩,⟨Z1303,(R Z5140 u96 96),Z1303,Z1303⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6079,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6862 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4534 u96 96),(R Z7808 u108 108),(R Z617 u108 108)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5307 u84 84),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2636 113),Z6242,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R Z6995 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,Z7190,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4894,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5604 u96 96),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u49 Z2927 49),Z6570,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4036,Z7341,(R u15 Z320 15)⟩,⟨Z1095,Z5030,Z1095,Z1095⟩,⟨(R (R Z2266 u36 36) u42 42),Z5956,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3166 127),Z6729,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4310 u86 86),(R Z7648 u98 98),(R u106 Z498 106)⟩,⟨Z1341,Z5191,Z1341,Z1341⟩,⟨(R u49 Z2515 49),Z6108,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R Z6900 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z660 79),Z4640,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5346 u86 86),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u49 Z2707 49),(R Z6290 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,Z7025,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z155,Z3826,(R Z7226 u122 122),Z155⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4922 u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u104 Z2065 104),(R Z5739 u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2990 u42 42),Z6616,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4100,(R Z7429 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1181,Z5055,Z1181,Z1181⟩,⟨Z2341,(R Z5992 u98 98),Z2341,Z2341⟩,⟨(R u94 Z3219 94),(R Z6763 u122 122),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z545 79),Z4362,(R (R Z7681 u108 108) u122 122),(R u79 Z545 79)⟩,⟨Z1390,(R (R Z5224 u84 84) u96 96),Z1390,Z1390⟩,⟨(R u113 Z2538 113),Z6159,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,Z6920,Z3399,Z3399⟩⟩,⟨⟨(R u94 Z709 94),Z4708,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1659,(R Z5405 u86 86),Z1659,Z1659⟩,⟨(R u38 Z2756 38),(R Z6410 u98 98),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3620,Z7051,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7066,(R u1 Z5 1)⟩,⟨Z715,Z4716,Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5410 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2769 38),Z6420,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z172,Z3832,(R Z7233 u108 108),Z172⟩,⟨Z922,(R Z4931 u84 84),Z922,Z922⟩,⟨(R u104 Z2076 104),(R Z5744 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3037 63),(R Z6626 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4114,(R (R Z7452 u98 98) u122 122),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5060 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2347,Z6000,Z2347,Z2347⟩,⟨(R u63 Z3238 63),Z6776,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4392,(R Z7687 u122 122),(R u79 Z557 79)⟩,⟨Z1396,(R Z5234 u84 84),Z1396,Z1396⟩,⟨(R u49 Z2544 49),(R Z6168 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,Z6929,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3686,Z7114,(R u65 Z27 65)⟩,⟨(R u79 Z748 79),Z4766,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1854 100),(R Z5510 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2834 127),(R Z6474 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,Z7268,(R u65 Z227 65)⟩,⟨Z979,(R Z4951 u86 86),Z979,Z979⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),Z5853,(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122)⟩,⟨Z3087,(R Z6684 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z434 65),Z4178,Z7576,(R u65 Z434 65)⟩,⟨Z1285,(R Z5083 u86 86),Z1285,Z1285⟩,⟨(R u106 Z2381 106),Z6036,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3260 127),Z6825,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z594,Z4460,(R Z7764 u98 98),Z594⟩,⟨Z1412,(R Z5288 u84 84),Z1412,Z1412⟩,⟨(R u49 Z2606 49),Z6212,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3491,(R Z6972 u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R Z7172 u122 122),(R u1 Z45 1)⟩,⟨(R u15 Z766 15),Z4824,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1929 38),Z5573,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6552 u98 98) u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z294 u86 86),Z3992,(R Z7302 u108 108),(R Z294 u86 86)⟩,⟨Z1063,Z4989,Z1063,Z1063⟩,⟨(R Z2236 u108 108),Z5871,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),Z6713,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4256 u86 86),(R Z7622 u122 122),(R Z483 u42 42)⟩,⟨(R u94 Z1315 94),(R Z5147 u96 96),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2454,Z6088,Z2454,Z2454⟩,⟨(R u127 Z3293 127),Z6881,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4542 u96 96),Z7815,(R u15 Z622 15)⟩,⟨(R u94 Z1479 94),(R Z5312 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2671 u36 36),(R Z6255 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3528,(R (R Z7000 u98 98) u122 122),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,Z7198,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4904 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2001 u40 40),Z5647,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6584 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4058 u86 86),Z7375,(R u79 Z340 79)⟩,⟨Z1129,Z5043,Z1129,Z1129⟩,⟨Z2316,Z5966,Z2316,Z2316⟩,⟨Z3198,Z6746,Z3198,Z3198⟩⟩,⟨⟨(R u106 Z504 106),Z4320,(R Z7655 u108 108),(R u106 Z504 106)⟩,⟨Z1369,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1369,Z1369⟩,⟨(R u113 Z2527 113),(R Z6131 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R Z6907 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R Z692 u30 30),Z4678,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5365 u86 86) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2731 113),(R Z6312 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3593,Z7031,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R Z7077 u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z726 15),Z4733,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R Z5415 u86 86),Z1765,Z1765⟩,⟨Z2790,Z6438,Z2790,Z2790⟩⟩,⟨⟨(R u100 Z185 100),Z3848,(R Z7237 u122 122),(R u100 Z185 100)⟩,⟨Z941,(R Z4936 u84 84),Z941,Z941⟩,⟨Z2096,(R Z5748 u96 96),Z2096,Z2096⟩,⟨(R u127 Z3051 127),(R Z6656 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4125 u86 86),(R Z7481 u108 108),(R u88 Z393 88)⟩,⟨Z1236,(R Z5068 u84 84),Z1236,Z1236⟩,⟨Z2352,(R Z6011 u108 108),Z2352,Z2352⟩,⟨(R u127 Z3248 127),Z6785,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z569,Z4404,(R (R Z7740 u98 98) u122 122),Z569⟩,⟨Z1400,(R Z5245 u84 84),Z1400,Z1400⟩,⟨(R u49 Z2548 49),Z6176,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,Z6937,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,(R Z7129 u98 98),(R u65 Z32 65)⟩,⟨(R u79 Z752 79),(R Z4778 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1873 38),(R Z5521 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2847 127),Z6485,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,Z7281,(R u65 Z238 65)⟩,⟨Z986,Z4964,Z986,Z986⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),Z5858,(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122)⟩,⟨Z3094,Z6695,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4190 u84 84) u86 86),(R Z7591 u98 98),(R u65 Z446 65)⟩,⟨Z1290,(R Z5087 u86 86),Z1290,Z1290⟩,⟨Z2390,Z6052,Z2390,Z2390⟩,⟨(R u63 Z3265 63),(R Z6840 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z605,Z4492,Z7774,Z605⟩,⟨Z1424,(R Z5300 u84 84),Z1424,Z1424⟩,⟨(R u113 Z2622 113),Z6224,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,(R Z6977 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R Z7178 u98 98),(R u65 Z66 65)⟩,⟨(R u79 Z786 79),(R Z4855 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1933 38),Z5577,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6559 u98 98),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4008 u96 96),Z7326,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),(R Z5004 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2241,Z5890,Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z6718,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z488,(R Z4284 u86 86),Z7630,Z488⟩,⟨(R u94 Z1320 94),Z5182,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2478 u40 40),Z6095,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3316 u96 96),Z6885,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4550 u96 96),(R Z7846 u108 108),(R u79 Z646 79)⟩,⟨(R u94 Z1483 94),(R Z5332 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u100 Z2685 100),Z6272,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3536,(R Z7008 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,Z7215,(R u65 Z127 65)⟩,⟨Z877,Z4915,Z877,Z877⟩,⟨(R u104 Z2007 104),(R Z5661 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2961 u122 122),(R Z6598 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z346 79),Z4066,Z7395,(R u79 Z346 79)⟩,⟨(R Z1153 u24 24),Z5047,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2326,Z5978,Z2326,Z2326⟩,⟨(R Z3202 u30 30),Z6751,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z518 15),Z4340,Z7663,(R u15 Z518 15)⟩,⟨Z1376,(R (R Z5204 u84 84) u86 86),Z1376,Z1376⟩,⟨(R u113 Z2531 113),Z6139,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R Z6912 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z697 u30 30),Z4686,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5371 u86 86) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),(R Z6332 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3613,(R Z7036 u122 122),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R Z7102 u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R Z4740 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1788 u36 36),Z5429,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6445 u122 122),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R (R Z7252 u98 98) u108 108),(R u1 Z200 1)⟩,⟨(R Z965 u84 84),(R Z4940 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2108 u42 42),(R Z5752 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3062 127),Z6667,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4136,(R Z7487 u122 122),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1262,(R Z5072 u84 84),Z1262,Z1262⟩,⟨(R u38 Z2362 38),Z6019,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3252 127),Z6791,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z581,Z4414,(R Z7745 u98 98),Z581⟩,⟨Z1404,(R (R Z5260 u84 84) u96 96),Z1404,Z1404⟩,⟨(R u113 Z2568 113),Z6188,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3456,Z6943,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R Z7144 u122 122),(R u1 Z37 1)⟩,⟨(R u79 Z757 79),(R Z4783 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,(R Z5537 u96 96),Z1911,Z1911⟩,⟨Z2860,(R Z6534 u98 98),Z2860,Z2860⟩⟩,⟨⟨(R u38 Z256 38),Z3885,Z7288,(R u38 Z256 38)⟩,⟨Z1023,Z4973,Z1023,Z1023⟩,⟨Z2198,Z5862,Z2198,Z2198⟩,⟨(R (R Z3118 u108 108) u122 122),Z6702,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4210 u84 84) u96 96),(R Z7595 u98 98),(R u65 Z452 65)⟩,⟨Z1297,Z5113,Z1297,Z1297⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6067,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),Z6854,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4522 u96 96),(R Z7796 u122 122),(R Z614 u108 108)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5304 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2633 113),(R Z6232 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3506,(R Z6981 u122 122),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z7186,Z88⟩,⟨(R u79 Z793 79),Z4889,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1943 38),Z5583,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2912,(R (R Z6566 u98 98) u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z4030,(R Z7333 u98 98),(R u15 Z309 15)⟩,⟨Z1082,(R Z5009 u96 96),Z1082,Z1082⟩,⟨Z2261,Z5942,Z2261,Z2261⟩,⟨(R u127 Z3163 127),(R Z6726 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4300 u86 86),(R Z7644 u98 98),(R u106 Z495 106)⟩,⟨Z1328,Z5188,Z1328,Z1328⟩,⟨(R u49 Z2509 49),(R Z6100 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,Z6893,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z657 79),Z4634,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1536 94),(R Z5338 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2700,Z6282,Z2700,Z2700⟩,⟨Z3564,Z7013,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z139,Z3810,(R Z7222 u108 108),Z139⟩,⟨Z888,Z4919,Z888,Z888⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5728 u96 96),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2986 u42 42),(R Z6611 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z364,(R Z4080 u96 96),Z7417,Z364⟩,⟨(R u88 Z1159 88),Z5052,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2330,Z5984,Z2330,Z2330⟩,⟨(R u94 Z3213 94),(R Z6759 u108 108),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z539 79),Z4352,(R Z7678 u108 108),(R u79 Z539 79)⟩,⟨Z1387,(R Z5218 u84 84),Z1387,Z1387⟩,⟨(R u113 Z2535 113),(R Z6151 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,(R Z6916 u122 122),Z3392,Z3392⟩⟩,⟨⟨Z706,Z4698,Z706,Z706⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5394 u86 86),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2750,(R Z6348 u122 122),Z2750,Z2750⟩,⟨Z3617,(R Z7043 u98 98),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R Z7106 u122 122),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),Z4749,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1799 100),Z5495,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2814 63),(R Z6456 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R (R Z7256 u98 98) u122 122),(R u1 Z213 1)⟩,⟨Z972,(R Z4947 u86 86),Z972,Z972⟩,⟨(R u106 Z2115 106),Z5831,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3080,(R Z6678 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z421 1),Z4160,Z7570,(R u1 Z421 1)⟩,⟨Z1273,(R Z5076 u86 86),Z1273,Z1273⟩,⟨(R u106 Z2375 106),Z6024,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3256 127),Z6816,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z586,Z4448,(R (R Z7758 u98 98) u122 122),Z586⟩,⟨Z1408,(R (R Z5265 u84 84) u96 96),Z1408,Z1408⟩,⟨Z2594,Z6198,Z2594,Z2594⟩,⟨Z3465,Z6962,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R (R Z7166 u108 108) u122 122),(R u1 Z41 1)⟩,⟨(R u15 Z762 15),(R Z4796 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),(R Z5541 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6540 u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z267 38),Z3980,(R Z7292 u122 122),(R u38 Z267 38)⟩,⟨Z1044,Z4977,Z1044,Z1044⟩,⟨Z2229,Z5866,Z2229,Z2229⟩,⟨(R Z3122 u108 108),(R Z6708 u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z465,(R Z4242 u84 84),Z7606,Z465⟩,⟨Z1304,(R Z5142 u96 96),Z1304,Z1304⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6080,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),(R Z6875 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,(R Z4536 u96 96),(R Z7809 u108 108),Z618⟩,⟨Z1447,(R Z5308 u84 84),Z1447,Z1447⟩,⟨Z2647,Z6244,Z2647,Z2647⟩,⟨Z3519,(R (R Z6996 u98 98) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R Z7192 u98 98),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4898,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5605 u96 96),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u49 Z2929 49),Z6571,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4038,(R Z7354 u98 98),(R u79 Z328 79)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5031,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R Z2268 u36 36) u42 42),Z5959,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3177,Z6731,Z3177,Z3177⟩⟩,⟨⟨Z499,(R Z4312 u86 86),(R Z7649 u98 98),Z499⟩,⟨Z1343,Z5192,Z1343,Z1343⟩,⟨(R u49 Z2518 49),Z6112,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z6901,Z3326,Z3326⟩⟩,⟨⟨Z669,Z4644,Z669,Z669⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5348 u86 86),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u49 Z2713 49),(R Z6292 u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3577,(R Z7026 u122 122),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z158,Z3827,(R Z7228 u98 98),Z158⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4923 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u104 Z2066 104),(R Z5740 u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2991 u42 42),Z6619,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4104,Z7431,(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1218 88),Z5056,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2342,Z5994,Z2342,Z2342⟩,⟨(R u94 Z3223 94),Z6764,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4364,Z7682,(R u79 Z550 79)⟩,⟨Z1392,(R Z5229 u84 84),Z1392,Z1392⟩,⟨(R u113 Z2540 113),Z6160,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3405,(R Z6922 u98 98),Z3405,Z3405⟩⟩,⟨⟨(R u94 Z711 94),Z4710,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5406 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2761 38),(R Z6411 u98 98),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3632,(R Z7052 u122 122),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R Z7067 u122 122),(R u1 Z6 1)⟩,⟨(R u94 Z716 94),Z4724,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5412 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2773 38),Z6428,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u100 Z174 100),Z3842,Z7234,(R u100 Z174 100)⟩,⟨Z926,(R Z4933 u84 84),Z926,Z926⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5745 u96 96),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3045 127),(R Z6627 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z390,Z4116,Z7459,Z390⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5062 u84 84) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2348,Z6006,Z2348,Z2348⟩,⟨(R u63 Z3240 63),Z6777,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z562,Z4398,(R Z7733 u98 98),Z562⟩,⟨Z1397,(R (R Z5236 u84 84) u96 96),Z1397,Z1397⟩,⟨(R u49 Z2545 49),Z6170,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,Z6930,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3688,Z7115,(R u65 Z28 65)⟩,⟨(R u79 Z749 79),(R (R Z4768 u84 84) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5515,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u127 Z2837 127),(R Z6476 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,Z7269,(R u65 Z232 65)⟩,⟨Z980,(R Z4955 u96 96),Z980,Z980⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z5854,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨Z3088,(R (R Z6686 u108 108) u122 122),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z437 65),Z4180,(R Z7577 u122 122),(R u65 Z437 65)⟩,⟨Z1286,(R Z5084 u86 86),Z1286,Z1286⟩,⟨Z2384,Z6038,Z2384,Z2384⟩,⟨(R u127 Z3261 127),Z6826,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z599,Z4464,(R Z7766 u98 98),Z599⟩,⟨Z1413,(R Z5290 u84 84),Z1413,Z1413⟩,⟨(R u49 Z2608 49),(R Z6216 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3493,Z6973,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z7173,(R u65 Z62 65)⟩,⟨(R u15 Z767 15),(R Z4827 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1930 38),Z5574,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u104 Z2897 104),(R Z6555 u98 98),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z295 u102 102),Z3996,Z7304,(R Z295 u102 102)⟩,⟨Z1064,Z4990,Z1064,Z1064⟩,⟨(R Z2237 u108 108),Z5872,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),Z6714,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4270 u86 86) u96 96),(R Z7625 u108 108),(R Z484 u42 42)⟩,⟨Z1316,Z5168,Z1316,Z1316⟩,⟨(R Z2475 u40 40),Z6090,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3295 127),(R Z6882 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4544 u96 96),(R Z7817 u122 122),(R u15 Z630 15)⟩,⟨(R u94 Z1480 94),(R Z5323 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2678,(R Z6256 u98 98),Z2678,Z2678⟩,⟨Z3531,Z7001,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,Z7199,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4905 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2002 u40 40),Z5648,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6594,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4060 u86 86),(R Z7389 u108 108),(R u79 Z341 79)⟩,⟨Z1141,Z5044,Z1141,Z1141⟩,⟨Z2317,Z5968,Z2317,Z2317⟩,⟨(R Z3199 u30 30),(R Z6747 u122 122),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u106 Z505 106),Z4322,Z7658,(R u106 Z505 106)⟩,⟨Z1370,(R (R Z5200 u84 84) u86 86),Z1370,Z1370⟩,⟨(R u113 Z2528 113),(R Z6132 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,Z6908,Z3353,Z3353⟩⟩,⟨⟨(R Z694 u30 30),Z4680,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5367 u86 86) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2732 113),Z6314,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3594,Z7032,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,Z7080,(R u1 Z12 1)⟩,⟨(R u15 Z728 15),(R Z4734 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1782,(R Z5416 u86 86),Z1782,Z1782⟩,⟨(R Z2800 u102 102),Z6440,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z188 u84 84),Z3849,(R Z7248 u98 98),(R Z188 u84 84)⟩,⟨Z960,(R Z4937 u86 86),Z960,Z960⟩,⟨(R Z2104 u42 42),(R Z5749 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3056 127),Z6660,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4126 u86 86),Z7484,(R u104 Z394 104)⟩,⟨Z1238,(R Z5069 u84 84),Z1238,Z1238⟩,⟨(R u38 Z2356 38),(R Z6012 u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3249 127),(R Z6788 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z574,Z4406,(R Z7742 u98 98),Z574⟩,⟨Z1401,(R Z5246 u84 84),Z1401,Z1401⟩,⟨(R u49 Z2549 49),Z6182,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,Z6938,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R (R Z7132 u98 98) u108 108),(R u65 Z34 65)⟩,⟨(R u79 Z753 79),(R Z4780 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,Z5530,Z1885,Z1885⟩,⟨(R u127 Z2852 127),Z6488,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R Z7284 u108 108),(R u65 Z239 65)⟩,⟨Z990,Z4966,Z990,Z990⟩,⟨Z2189,Z5859,Z2189,Z2189⟩,⟨Z3096,Z6696,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4191 u84 84) u86 86),(R (R Z7592 u98 98) u108 108),(R u65 Z447 65)⟩,⟨Z1291,(R Z5104 u96 96),Z1291,Z1291⟩,⟨(R u106 Z2393 106),Z6056,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3266 63),(R (R Z6843 u98 98) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z608,Z4500,(R Z7775 u122 122),Z608⟩,⟨Z1430,(R Z5301 u84 84),Z1430,Z1430⟩,⟨(R u113 Z2623 113),Z6226,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3500,Z6978,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,Z7180,(R u65 Z67 65)⟩,⟨(R u79 Z788 79),(R Z4857 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1934 38),Z5579,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u88 Z2903 88),(R Z6560 u98 98),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4018,(R Z7327 u108 108),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),(R Z5006 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2248,Z5902,Z2248,Z2248⟩,⟨(R u127 Z3153 127),Z6719,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4290 u86 86),(R Z7631 u122 122),(R u106 Z489 106)⟩,⟨Z1322,Z5183,Z1322,Z1322⟩,⟨(R Z2479 u40 40),Z6096,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3317,Z6886,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),(R Z4552 u96 96),(R (R Z7848 u108 108) u122 122),(R u79 Z647 79)⟩,⟨Z1499,(R Z5334 u86 86),Z1499,Z1499⟩,⟨(R u100 Z2687 100),(R Z6276 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3542,Z7010,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,(R Z7217 u98 98),(R u65 Z128 65)⟩,⟨Z878,Z4916,Z878,Z878⟩,⟨(R u104 Z2009 104),Z5699,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2966,(R Z6600 u122 122),Z2966,Z2966⟩⟩,⟨⟨Z349,Z4067,(R Z7397 u122 122),Z349⟩,⟨(R Z1154 u24 24),Z5049,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2327,Z5980,Z2327,Z2327⟩,⟨(R Z3203 u30 30),Z6752,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z519 15),Z4346,Z7664,(R u15 Z519 15)⟩,⟨Z1377,(R (R Z5205 u84 84) u86 86),Z1377,Z1377⟩,⟨(R u113 Z2532 113),Z6140,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,Z6913,Z3375,Z3375⟩⟩,⟨⟨Z702,Z4688,Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5372 u86 86) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),Z6336,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,Z7037,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,Z7103,(R u65 Z20 65)⟩,⟨(R u15 Z741 15),Z4745,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),(R Z5460 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6446 u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R Z7253 u98 98),(R u1 Z201 1)⟩,⟨(R Z966 u84 84),(R (R Z4941 u86 86) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2110 106),Z5824,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3063 127),Z6668,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,Z4140,(R Z7488 u122 122),Z406⟩,⟨Z1264,(R Z5073 u86 86),Z1264,Z1264⟩,⟨(R u38 Z2363 38),Z6020,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3253 127),Z6806,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z583,Z4416,(R Z7746 u98 98),Z583⟩,⟨Z1405,(R (R Z5262 u84 84) u96 96),Z1405,Z1405⟩,⟨(R u113 Z2571 113),(R Z6194 u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3458,(R Z6945 u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,Z7150,(R u1 Z38 1)⟩,⟨(R u15 Z759 15),(R (R Z4788 u86 86) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,(R Z5538 u96 96),Z1912,Z1912⟩,⟨(R Z2880 u40 40),(R Z6535 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z261,Z3974,(R Z7289 u122 122),Z261⟩,⟨Z1025,Z4974,Z1025,Z1025⟩,⟨Z2204,Z5863,Z2204,Z2204⟩,⟨(R Z3119 u122 122),Z6703,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z455,(R (R Z4212 u84 84) u96 96),(R (R Z7596 u98 98) u122 122),Z455⟩,⟨Z1298,(R Z5116 u96 96),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6068,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),Z6859,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4524 u96 96),Z7806,(R Z615 u108 108)⟩,⟨(R Z1443 u96 96),(R Z5305 u84 84),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2634 113),Z6234,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3510,(R Z6992 u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R Z7187 u122 122),(R u1 Z89 1)⟩,⟨(R Z810 u96 96),Z4890,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u38 Z1944 38),Z5584,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2920 49),(R (R Z6567 u98 98) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4032,(R Z7338 u108 108),(R u15 Z315 15)⟩,⟨Z1083,(R Z5010 u96 96),Z1083,Z1083⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5951 u122 122),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),Z6727,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z496,(R Z4302 u86 86),(R Z7646 u98 98),Z496⟩,⟨(R u94 Z1331 94),Z5189,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u49 Z2511 49),Z6104,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,(R Z6896 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z658 79),Z4636,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1545 94),(R Z5339 u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2701 49),Z6286,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3566,Z7014,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3820,Z7224,Z141⟩,⟨Z889,Z4920,Z889,Z889⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5730 u96 96),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2988 u42 42),(R Z6612 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z374 u24 24),Z4092,(R Z7422 u122 122),(R Z374 u24 24)⟩,⟨(R u88 Z1161 88),Z5053,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2338,(R Z5990 u98 98),Z2338,Z2338⟩,⟨Z3217,Z6761,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z543 79),Z4354,(R Z7679 u108 108),(R u79 Z543 79)⟩,⟨Z1388,(R Z5220 u84 84),Z1388,Z1388⟩,⟨(R u113 Z2536 113),(R Z6152 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,Z6917,Z3395,Z3395⟩⟩,⟨⟨(R u94 Z707 94),Z4700,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1629 u30 30),(R Z5395 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2753,Z6404,Z2753,Z2753⟩,⟨Z3618,(R Z7048 u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R Z7108 u98 98),(R u65 Z24 65)⟩,⟨(R u79 Z745 79),(R Z4751 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,Z5497,Z1817,Z1817⟩,⟨(R u63 Z2815 63),Z6460,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,Z7259,(R u65 Z221 65)⟩,⟨Z973,(R Z4948 u86 86),Z973,Z973⟩,⟨(R u106 Z2116 106),Z5832,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3083,(R Z6679 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u1 Z424 1),Z4168,Z7572,(R u1 Z424 1)⟩,⟨Z1274,(R (R Z5077 u86 86) u96 96),Z1274,Z1274⟩,⟨Z2377,(R Z6028 u122 122),Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R Z6817 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z588,Z4452,(R (R Z7759 u98 98) u108 108),Z588⟩,⟨Z1409,(R (R Z5266 u84 84) u96 96),Z1409,Z1409⟩,⟨(R u49 Z2595 49),Z6200,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3467,Z6965,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R Z7169 u122 122),(R u1 Z42 1)⟩,⟨(R u15 Z763 15),(R Z4797 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),Z5562,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6547 u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z268,(R Z3986 u86 86),Z7294,Z268⟩,⟨Z1046,Z4978,Z1046,Z1046⟩,⟨Z2230,Z5867,Z2230,Z2230⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6710 u122 122),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z471,(R Z4246 u84 84),Z7610,Z471⟩,⟨Z1308,(R Z5144 u96 96),Z1308,Z1308⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6083 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R Z6876 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4537 u96 96),(R Z7810 u108 108),(R u15 Z619 15)⟩,⟨(R Z1470 u30 30),(R Z5309 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2665,Z6246,Z2665,Z2665⟩,⟨Z3521,(R Z6997 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,Z7193,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4899,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R Z5606 u96 96),Z1977,Z1977⟩,⟨(R u49 Z2930 49),Z6572,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4044,(R (R Z7357 u98 98) u108 108),(R u79 Z331 79)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5032,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2295,Z5960,Z2295,Z2295⟩,⟨Z3182,Z6735,Z3182,Z3182⟩⟩,⟨⟨(R u106 Z500 106),Z4314,(R Z7650 u98 98),(R u106 Z500 106)⟩,⟨Z1364,(R (R Z5193 u84 84) u86 86),Z1364,Z1364⟩,⟨(R u49 Z2524 49),Z6120,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z6902,Z3327,Z3327⟩⟩,⟨⟨Z671,Z4646,Z671,Z671⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5349 u86 86),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u49 Z2718 49),Z6298,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3578,(R Z7027 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3829,Z7229,(R Z163 u36 36)⟩,⟨(R Z914 u84 84),(R Z4924 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5741 u96 96),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z3018,Z6620,Z3018,Z3018⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4106,Z7432,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5057 u84 84) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2343,Z5996,Z2343,Z2343⟩,⟨(R Z3224 u122 122),Z6767,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4366,Z7683,(R u79 Z551 79)⟩,⟨Z1393,(R Z5231 u84 84),Z1393,Z1393⟩,⟨Z2541,Z6163,Z2541,Z2541⟩,⟨Z3412,Z6923,Z3412,Z3412⟩⟩,⟨⟨Z712,Z4712,Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5407 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2763 38),(R Z6412 u98 98),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3633,Z7053,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,Z7069,(R u1 Z7 1)⟩,⟨(R u94 Z717 94),Z4726,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5413 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2775,(R Z6432 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u100 Z176 100),Z3843,Z7235,(R u100 Z176 100)⟩,⟨Z939,(R Z4934 u84 84),Z939,Z939⟩,⟨Z2083,(R Z5746 u96 96),Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z6628 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4120,Z7466,(R u88 Z391 88)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5065 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u38 Z2350 38),Z6007,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3241 63),Z6781,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z565,Z4399,(R Z7735 u98 98),Z565⟩,⟨Z1398,(R Z5243 u84 84),Z1398,Z1398⟩,⟨(R u49 Z2546 49),Z6172,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,Z6934,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,Z7116,(R u65 Z29 65)⟩,⟨(R u79 Z750 79),(R Z4771 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5517,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u127 Z2840 127),Z6480,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,Z7270,(R u65 Z233 65)⟩,⟨Z984,Z4960,Z984,Z984⟩,⟨(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),Z5855,(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122)⟩,⟨Z3091,(R (R Z6688 u108 108) u122 122),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),Z4184,(R Z7588 u98 98),(R u65 Z440 65)⟩,⟨Z1287,(R Z5085 u86 86),Z1287,Z1287⟩,⟨(R u106 Z2386 106),Z6040,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3263 127),Z6827,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z602,Z4468,(R (R Z7767 u98 98) u122 122),Z602⟩,⟨Z1414,(R Z5291 u84 84),Z1414,Z1414⟩,⟨(R u49 Z2610 49),Z6220,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,Z6974,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,Z7175,(R u65 Z63 65)⟩,⟨(R u15 Z768 15),Z4836,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1931 38),Z5575,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u88 Z2898 88),(R Z6556 u98 98),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4000,Z7305,(R (R Z296 u86 86) u102 102)⟩,⟨Z1065,(R Z4991 u96 96),Z1065,Z1065⟩,⟨(R Z2238 u108 108),Z5874,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),Z6715,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4272 u86 86) u96 96),(R (R Z7626 u108 108) u122 122),(R Z485 u42 42)⟩,⟨Z1317,Z5170,Z1317,Z1317⟩,⟨(R Z2476 u40 40),Z6091,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3296 127),(R Z6883 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4546 u96 96),(R Z7842 u122 122),(R u15 Z634 15)⟩,⟨(R u94 Z1481 94),(R Z5327 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u100 Z2681 100),Z6260,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3533,Z7003,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,Z7200,(R u65 Z118 65)⟩,⟨Z864,Z4907,Z864,Z864⟩,⟨(R u104 Z2004 104),(R Z5659 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),Z6595,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4062,(R Z7390 u108 108),(R u79 Z343 79)⟩,⟨Z1142,Z5045,Z1142,Z1142⟩,⟨Z2318,Z5970,Z2318,Z2318⟩,⟨(R Z3200 u30 30),Z6748,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z506,(R Z4326 u96 96),Z7661,Z506⟩,⟨Z1371,(R (R Z5202 u84 84) u86 86),Z1371,Z1371⟩,⟨(R u113 Z2529 113),Z6135,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,Z6909,Z3357,Z3357⟩⟩,⟨⟨(R Z695 u30 30),Z4684,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5369 u86 86) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2733 113),Z6316,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,Z7034,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R Z7081 u122 122),(R u1 Z15 1)⟩,⟨(R u15 Z731 15),(R Z4735 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1786 u36 36),(R Z5417 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2801 u86 86),Z6442,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z194,Z3854,(R Z7249 u98 98),Z194⟩,⟨Z961,(R Z4938 u86 86),Z961,Z961⟩,⟨(R Z2105 u42 42),(R Z5750 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3057 127),Z6663,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4127 u86 86),(R Z7485 u122 122),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1259,(R Z5070 u84 84),Z1259,Z1259⟩,⟨(R u38 Z2357 38),Z6014,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3250 127),Z6789,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,Z4407,(R (R Z7743 u98 98) u108 108),Z579⟩,⟨Z1402,(R Z5254 u84 84),Z1402,Z1402⟩,⟨(R u49 Z2550 49),Z6184,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,(R Z6941 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3704,(R Z7135 u98 98),Z35⟩,⟨(R u79 Z754 79),(R Z4781 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1886,(R Z5534 u96 96),Z1886,Z1886⟩,⟨Z2855,(R Z6490 u122 122),Z2855,Z2855⟩⟩,⟨⟨Z244,Z3882,(R Z7285 u108 108),Z244⟩,⟨(R Z992 u24 24),(R Z4968 u96 96),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2191,Z5860,Z2191,Z2191⟩,⟨Z3106,(R Z6699 u122 122),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z449 65),(R Z4198 u84 84),(R Z7593 u98 98),(R u65 Z449 65)⟩,⟨Z1292,Z5109,Z1292,Z1292⟩,⟨(R Z2398 u102 102),(R Z6063 u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3267 63),(R Z6845 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z612,Z4502,(R Z7793 u122 122),Z612⟩,⟨Z1436,(R Z5302 u84 84),Z1436,Z1436⟩,⟨(R u113 Z2624 113),Z6228,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3501,Z6979,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R Z7183 u108 108),(R u65 Z69 65)⟩,⟨(R u79 Z789 79),Z4877,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1941 38),Z5581,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6563 u98 98),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z300,Z4020,Z7330,Z300⟩,⟨(R Z1074 u86 86),(R Z5007 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2249,Z5922,Z2249,Z2249⟩,⟨(R u127 Z3154 127),(R Z6721 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z491,(R Z4294 u86 86),(R Z7632 u122 122),Z491⟩,⟨(R u94 Z1325 94),Z5186,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u104 Z2495 104),(R Z6098 u122 122),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3318,Z6889,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z648 79),Z4628,Z7849,(R u79 Z648 79)⟩,⟨(R u94 Z1532 94),(R Z5336 u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u100 Z2690 100),Z6278,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3553,(R Z7011 u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,Z7218,(R u65 Z129 65)⟩,⟨Z886,Z4917,Z886,Z886⟩,⟨Z2029,Z5702,Z2029,Z2029⟩,⟨Z2969,Z6607,Z2969,Z2969⟩⟩,⟨⟨Z353,Z4072,Z7411,Z353⟩,⟨(R u88 Z1156 88),Z5050,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2328,Z5982,Z2328,Z2328⟩,⟨Z3211,(R Z6754 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z524 15),Z4348,Z7665,(R u15 Z524 15)⟩,⟨Z1381,(R (R Z5206 u84 84) u86 86),Z1381,Z1381⟩,⟨(R u113 Z2533 113),Z6147,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,Z6914,Z3378,Z3378⟩⟩,⟨⟨(R u94 Z703 94),Z4692,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5392 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),Z6344,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,Z7038,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7104,(R u65 Z21 65)⟩,⟨(R u79 Z742 79),Z4747,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1796 100),(R Z5462 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6447 u122 122),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z206 1),Z3863,(R Z7254 u98 98),(R u1 Z206 1)⟩,⟨(R Z967 u84 84),(R Z4944 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2112 106),Z5826,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3068,(R Z6672 u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R Z4146 u96 96),(R Z7568 u98 98),(R u1 Z414 1)⟩,⟨Z1265,(R Z5074 u86 86),Z1265,Z1265⟩,⟨Z2364,Z6022,Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R Z6808 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z584,Z4424,(R (R Z7747 u98 98) u122 122),Z584⟩,⟨Z1406,(R (R Z5263 u84 84) u96 96),Z1406,Z1406⟩,⟨(R u113 Z2574 113),(R Z6195 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3460,Z6959,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R Z7151 u122 122),(R u1 Z39 1)⟩,⟨(R u15 Z760 15),(R Z4793 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,(R Z5539 u96 96),Z1917,Z1917⟩,⟨(R Z2881 u24 24),(R Z6536 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u38 Z262 38),Z3976,Z7290,(R u38 Z262 38)⟩,⟨Z1027,Z4975,Z1027,Z1027⟩,⟨Z2212,Z5864,Z2212,Z2212⟩,⟨(R (R Z3120 u108 108) u122 122),Z6704,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z459,(R Z4232 u84 84),Z7597,Z459⟩,⟨Z1302,Z5125,Z1302,Z1302⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6072,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z6861,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4532 u96 96),(R Z7807 u122 122),(R Z616 u108 108)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5306 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2635 113),Z6236,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3512,(R Z6993 u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,Z7189,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4892,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u38 Z1947 38) u40 40),Z5586,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u49 Z2921 49),(R (R Z6568 u98 98) u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4034,Z7340,(R u15 Z318 15)⟩,⟨Z1086,(R Z5011 u96 96),Z1086,Z1086⟩,⟨(R (R Z2264 u36 36) u42 42),Z5955,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3165 127),Z6728,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z497,(R Z4304 u86 86),(R (R Z7647 u98 98) u108 108),Z497⟩,⟨(R Z1338 u122 122),Z5190,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u49 Z2514 49),Z6106,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,Z6899,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z659 79),Z4638,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R Z5341 u86 86) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u49 Z2706 49),Z6288,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3572,(R Z7015 u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z152,Z3823,Z7225,Z152⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z4921 u84 84) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u104 Z2064 104),(R Z5731 u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2989 u42 42),Z6615,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z375 u40 40),Z4098,(R Z7424 u98 98),(R Z375 u40 40)⟩,⟨(R u88 Z1162 88),Z5054,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2339,(R Z5991 u98 98),Z2339,Z2339⟩,⟨(R u94 Z3218 94),Z6762,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z544 79),Z4356,(R Z7680 u108 108),(R u79 Z544 79)⟩,⟨Z1389,(R Z5222 u84 84),Z1389,Z1389⟩,⟨(R u113 Z2537 113),Z6156,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,Z6919,Z3397,Z3397⟩⟩,⟨⟨Z708,Z4704,Z708,Z708⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5404 u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2755,(R Z6409 u98 98),Z2755,Z2755⟩,⟨Z3619,Z7050,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,Z7110,(R u65 Z25 65)⟩,⟨(R u79 Z746 79),(R Z4752 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5504,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z2826 63),Z6464,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R Z7260 u108 108),(R u65 Z225 65)⟩,⟨Z974,(R Z4949 u86 86),Z974,Z974⟩,⟨Z2135,Z5833,Z2135,Z2135⟩,⟨Z3085,(R Z6680 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z426 1),Z4172,(R Z7573 u108 108),(R u1 Z426 1)⟩,⟨Z1282,(R Z5080 u86 86),Z1282,Z1282⟩,⟨Z2378,Z6031,Z2378,Z2378⟩,⟨(R u127 Z3258 127),(R Z6819 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z590,Z4454,(R (R Z7761 u98 98) u108 108),Z590⟩,⟨Z1410,(R (R Z5267 u84 84) u96 96),Z1410,Z1410⟩,⟨(R u49 Z2597 49),Z6202,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,Z6969,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3730,Z7170,(R u1 Z43 1)⟩,⟨(R u15 Z764 15),(R Z4798 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1922 u102 102),Z5564,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6548 u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z275,(R Z3988 u86 86),Z7295,Z275⟩,⟨Z1048,(R Z4980 u96 96),Z1048,Z1048⟩,⟨Z2231,Z5869,Z2231,Z2231⟩,⟨Z3124,(R Z6711 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R Z481 u42 42),(R Z4247 u84 84),(R Z7611 u122 122),(R Z481 u42 42)⟩,⟨(R Z1309 u30 30),(R Z5145 u96 96),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z6877 u108 108) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4538 u96 96),Z7812,(R u15 Z620 15)⟩,⟨(R Z1471 u30 30),(R Z5310 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2668 u36 36),Z6248,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3524,(R Z6998 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,Z7196,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4900,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1990,(R Z5607 u96 96),Z1990,Z1990⟩,⟨(R u49 Z2932 49),Z6580,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4046,(R Z7359 u98 98),(R u79 Z334 79)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5034,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2300,Z5962,Z2300,Z2300⟩,⟨Z3188,Z6736,Z3188,Z3188⟩⟩,⟨⟨(R u106 Z501 106),Z4316,(R (R Z7651 u98 98) u122 122),(R u106 Z501 106)⟩,⟨Z1366,(R (R Z5194 u84 84) u86 86),Z1366,Z1366⟩,⟨(R u113 Z2525 113),Z6123,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,Z6904,Z3328,Z3328⟩⟩,⟨⟨Z682,Z4648,Z682,Z682⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z5350 u86 86),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u49 Z2719 49),Z6304,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,(R Z7028 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3830,Z7230,(R Z164 u36 36)⟩,⟨(R Z915 u86 86),(R (R Z4926 u84 84) u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5742 u96 96),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u63 Z3024 63),Z6623,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4108,(R Z7433 u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5058 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2344,Z5998,Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R Z6769 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4378 u96 96),Z7685,(R u79 Z555 79)⟩,⟨Z1394,(R Z5232 u84 84),Z1394,Z1394⟩,⟨(R u49 Z2542 49),Z6164,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3413,Z6924,Z3413,Z3413⟩⟩,⟨⟨(R u94 Z713 94),Z4713,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5408 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2767 38),Z6414,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3637,Z7056,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34458 ok34458)
