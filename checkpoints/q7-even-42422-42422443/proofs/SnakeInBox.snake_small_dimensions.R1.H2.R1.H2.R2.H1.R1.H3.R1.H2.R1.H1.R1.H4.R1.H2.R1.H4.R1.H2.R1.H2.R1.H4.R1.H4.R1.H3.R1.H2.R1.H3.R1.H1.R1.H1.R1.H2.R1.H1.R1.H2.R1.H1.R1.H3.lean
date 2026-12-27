import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s35563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 7305676342096147333132) (lf 57349)) (node (lf 1826977) (lf 117657408552976) (lf 990907372917112900) (lf 1826977)) (node (lf 8486466154191170060422) (lf 138554572243056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 122605479165972) (lf 15906726059) (lf 15906726059))) (node (node (lf 9739988966106397196292) (lf 3244397) (lf 972858889278619668) (lf 9739988966106397196292)) (node (lf 32438747488267) (lf 136347495268376) (lf 32438747488267) (lf 32438747488267)) (node (lf 7718232147) (lf 6863008549512073887796) (lf 7718232147) (lf 7718232147)) (node (lf 1990835) (lf 1062972118746890278) (lf 1990835) (lf 1990835))) (node (node (lf 13892706439) (lf 109962102800412) (lf 8117459195324550135844) (lf 13892706439)) (node (lf 8929043885775664726162) (lf 136349911810076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794139) (lf 113263389507662) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 122608834707526) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48932092846101) (lf 981891933365026870) (lf 8117540263416377835562) (lf 48932092846101)) (node (lf 12416630964) (lf 13691682868) (lf 12416630964) (lf 12416630964)) (node (lf 1013431976714764448) (lf 118760074371160) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162371) (lf 7748371176069194350600) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3227973) (lf 76971183210508) (lf 1204359)) (node (lf 4362346521) (lf 819734301314039824) (lf 1062968266563715152) (lf 4362346521)) (node (lf 129206509478091) (lf 1008906378532012076) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429788193594314358828) (lf 1062972117538930708) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 2885787659) (lf 3219847) (lf 990873288862040084) (lf 2885787659)) (node (lf 59926403915789) (lf 1116992771199516696) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241804309) (lf 981896881033134132) (lf 6241804309) (lf 6241804309)) (node (lf 136355684057268) (lf 105015306387506) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 1204243) (lf 524323) (lf 972867686445547556) (lf 1204243)) (node (lf 12148170901) (lf 112160655540252) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956382669815962) (lf 1008926176720978010) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105597) (lf 122609640030288) (lf 2105597) (lf 2105597))) (node (node (lf 14698127515) (lf 119860190535770) (lf 8117513246216660074546) (lf 14698127515)) (node (lf 138001260044443) (lf 13423296570) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 891817738707189768) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 8117369107938839773192) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 8117540246923703418892) (lf 4630618117)) (node (lf 1466531) (lf 819740897712504856) (lf 1466531) (lf 1466531)) (node (lf 130306960629901) (lf 131954818023468) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 90166329475108) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957921293) (lf 13087408144) (lf 765702101975515172) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 136352864600088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415303) (lf 927853685638807606) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 101161445752888) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 16107462768) (lf 7969822193439333613606) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1008918477186793500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733389981) (lf 1008923977966157910) (lf 121510733389981) (lf 121510733389981)) (node (lf 115457138689183988937637950) (lf 118754235899992) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164980977407000588) (lf 138552156905596) (lf 7969885253729721565240) (lf 10478164980977407000588)) (node (lf 516143) (lf 13826064462) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 860280996711710732) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 972852293282758664) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 747678907372978196) (lf 2617368583)) (node (lf 56628540137479) (lf 13825064984) (lf 56628540137479) (lf 56628540137479)) (node (lf 131405532684431) (lf 1080983764853276716) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084186217) (lf 1004403883113906214) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 918820095354028164) (lf 13423370264) (lf 7748461263454904713252) (lf 918820095354028164)) (node (lf 63225878437907) (lf 1135026961187029016) (lf 63225878437907) (lf 63225878437907)) (node (lf 66526963769431) (lf 117661435084864) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615731) (lf 6375997508) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 878301994572759086) (lf 7305739408983605051434) (lf 1237015)) (node (lf 1515577) (lf 12482723884) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 8265123242996786741326) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 7305541231908302716936) (lf 8658067577) (lf 8658067577))) (node (node (lf 14832345229) (lf 1135030262339436640) (lf 972878681561825336) (lf 14832345229)) (node (lf 1459221259480481796) (lf 123159127523406) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642343) (lf 105012756545548) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211559) (lf 7748371178268217606156) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548869) (lf 3359035) (lf 8117333081340843999244) (lf 548869)) (node (lf 1826971) (lf 138548129792016) (lf 1062968266563715140) (lf 1826971)) (node (lf 118760746303624) (lf 837765192095219756) (lf 118760746303624) (lf 118760746303624)) (node (lf 16846250155) (lf 81370236452884) (lf 16846250155) (lf 16846250155))) (node (node (lf 1188963496839159812) (lf 3375473) (lf 7748524305053594992660) (lf 1188963496839159812)) (node (lf 90068884532267569981440010) (lf 927840484519739416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 133605361377491) (lf 8855256909476329340980) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 105014769516586) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 963877533110681628) (lf 909817291662245924) (lf 9346855575561)) (node (lf 31339638579237) (lf 112160655376412) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357895706) (lf 131955087179888) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1711438235534573660) (lf 108864469794886) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 84628054144109948558278664) (lf 963877535123947578) (lf 828760192534904882) (lf 84628054144109948558278664)) (node (lf 1531963) (lf 136351522422836) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 860277697908342792) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 6789149491433807593480) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3211591) (lf 891789697402585100) (lf 1335435)) (node (lf 6510092321) (lf 112159850233872) (lf 8707836095766389784658) (lf 6510092321)) (node (lf 129206375243915) (lf 13690732588) (lf 129206375243915) (lf 129206375243915)) (node (lf 139104396091621) (lf 1004396186398179364) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033517067) (lf 3506557) (lf 6789149506826970382372) (lf 5033517067)) (node (lf 1433647) (lf 117653516058648) (lf 1433647) (lf 1433647)) (node (lf 5973254165) (lf 8265105214304626065460) (lf 5973254165) (lf 5973254165)) (node (lf 8121147479) (lf 97862910869554) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 1638563) (lf 1062939679261524004) (lf 3422773267)) (node (lf 101716973625493) (lf 1116978477548437532) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555816989) (lf 1080987069293920352) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980484317) (lf 122610311200848) (lf 16980484317) (lf 16980484317))) (node (node (lf 14698111115) (lf 131954818441328) (lf 8707836078174203740210) (lf 14698111115)) (node (lf 16980074653) (lf 131953878499386) (lf 16980074653) (lf 16980074653)) (node (lf 1990891) (lf 945860934235734024) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 7969822176946659196936) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 1062926485121990668) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 927827290380009496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1062970472097464460) (lf 119860458373164) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194347) (lf 972882533879054372) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652997285959254020) (lf 878301992559493136) (lf 8707628904894762926116) (lf 9887652997285959254020)) (node (lf 16107552912) (lf 123158993305624) (lf 16107552912) (lf 16107552912)) (node (lf 118211661586583) (lf 927851486883987514) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 972882535221231672) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1946361877) (lf 16912769148) (lf 91264834371622) (lf 1946361877)) (node (lf 101717107859607) (lf 9150512887853136592924) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218653) (lf 1008926176989413466) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 120959097700444) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230805) (lf 1135020368882270286) (lf 7969903268128231079992) (lf 121506572230805)) (node (lf 1441187619047669792) (lf 16107765872) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1892455) (lf 105012756250636) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 6272559594774731063308) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 801722102901522452) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 16107044888) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998018190) (lf 1135030259721961516) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242064) (lf 1004411579695415334) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301739535) (lf 117658683621400) (lf 8707691955289546227748) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 1135043453861691416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510288921) (lf 138552156323904) (lf 6510288921) (lf 6510288921)) (node (lf 8255332411) (lf 118760074313796) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838921751) (lf 963877534318641198) (lf 828755796904312874) (lf 5838921751)) (node (lf 35737953558553) (lf 13825065004) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 8265123247394833252438) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 8707493781512778776584) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 9663873040) (lf 1062950674377801784) (lf 270351)) (node (lf 12027736546106338197510) (lf 123159664394326) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621357445551800420) (lf 1062972117002059788) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195179) (lf 8707601870102859120652) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 828739301813977100) (lf 155659)) (node (lf 1564815) (lf 112159850070032) (lf 1062958370958999622) (lf 1564815)) (node (lf 14497161352) (lf 109963242799148) (lf 14497161352) (lf 14497161352)) (node (lf 62129722712109) (lf 1004421474092253204) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 900799099506311300) (lf 3539313) (lf 81370840432660) (lf 900799099506311300)) (node (lf 837765199679471754) (lf 1116991671687872536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981902380672499858) (lf 1008905279020466228) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980533429) (lf 122606955659306) (lf 16980533429) (lf 16980533429))) (node (node (lf 10035389081661512728584) (lf 1335340) (lf 990882084149657636) (lf 10035389081661512728584)) (node (lf 1387139475112869908) (lf 6715398554930970476572) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 138003542139083) (lf 981897981886939214) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599021) (lf 1004418179181199434) (lf 16980599021) (lf 16980599021))) (node (node (lf 84628054252200188107194376) (lf 13691805760) (lf 828760194950823986) (lf 84628054252200188107194376)) (node (lf 11585104751532957843482) (lf 13423263798) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942187) (lf 860280996443275272) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 765686708007419912) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 8117477196528920117260) (lf 7158066364012550996100)) (node (lf 123156108116112) (lf 112163608985616) (lf 1062968266563846232) (lf 123156108116112)) (node (lf 8634058124478226456770) (lf 131948912050220) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9298240007368016167116) (lf 105014366863396) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624254603) (lf 3408255) (lf 7748380198661611896868) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 136347495432216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 981884780365217846) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 1004423675128807474) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 13825761358) (lf 765703201487142950) (lf 12013707411)) (node (lf 1482917) (lf 981894680399265820) (lf 1482917) (lf 1482917)) (node (lf 8389402717) (lf 1135039060915486832) (lf 8389402717) (lf 8389402717)) (node (lf 1056891) (lf 972892981051457618) (lf 1056891) (lf 1056891))) (node (node (lf 15944730714125) (lf 113263389466702) (lf 101160439021624) (lf 15944730714125)) (node (lf 138550948823196) (lf 13825065024) (lf 138550948823196) (lf 138550948823196)) (node (lf 1990819) (lf 105012488110088) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 74772159954952) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 7305649324896429572116) (lf 11074117765)) (node (lf 125356406513826) (lf 1134992876326060056) (lf 125356406513826) (lf 125356406513826)) (node (lf 44535523139655) (lf 138552156323884) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 105014367158308) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093899) (lf 927848735286345744) (lf 7748434241857140441124) (lf 112710479093899)) (node (lf 1466419) (lf 963883575726948376) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 113263120072768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130745) (lf 1062972119954849848) (lf 16712130745) (lf 16712130745))) (node (node (lf 99516339626131) (lf 13423108140) (lf 8707755006783841157158) (lf 99516339626131)) (node (lf 135801968418983) (lf 9298140883638609985564) (lf 135801968418983) (lf 135801968418983)) (node (lf 9298167940976811278492) (lf 1117015866581385312) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056383) (lf 1062972122370768988) (lf 2056383) (lf 2056383))) (node (node (lf 88521223348365) (lf 1080981571400237142) (lf 990893079265935416) (lf 88521223348365)) (node (lf 1597507) (lf 14362968150) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 909832137485139980) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 7969660049559096819724) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 828743700665794580) (lf 13355835527)) (node (lf 819750800901554310) (lf 100059182366744) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843434513) (lf 6863008546213539004462) (lf 62127843434513) (lf 62127843434513)) (node (lf 17248952557) (lf 1004418176765280294) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 123158389325848) (lf 945846087204765732) (lf 5301985295)) (node (lf 133602945179827) (lf 10469507100) (lf 133602945179827) (lf 133602945179827)) (node (lf 136904298930391) (lf 1135020364117164096) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599019) (lf 122610311200836) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 878304193998700596) (lf 972870983906525226) (lf 14429642887)) (node (lf 66524816023605) (lf 16107044908) (lf 66524816023605) (lf 66524816023605)) (node (lf 106389051217826615441096736) (lf 9150593984532266614870) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8657969217) (lf 8707529810309797806088) (lf 8657969217) (lf 8657969217))) (node (node (lf 778267) (lf 1008885487810838544) (lf 111056043720772) (lf 778267)) (node (lf 113812943986823) (lf 123159932829786) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925227) (lf 1004393986301149204) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 7305658327697637818380) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 7969822179145682452492) (lf 1204357)) (node (lf 2214830097) (lf 810727102059282448) (lf 1062960569982451786) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 1135006070465789996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 110016824881924623630630956) (lf 81370840555540) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 109960827576452) (lf 3449251) (lf 8707809040083765051412) (lf 109960827576452)) (node (lf 8633913991695749628042) (lf 963870381587218456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241853523) (lf 981894682009878580) (lf 6241853523) (lf 6241853523)) (node (lf 16980418741) (lf 1004423674591936554) (lf 16980418741) (lf 16980418741))) (node (node (lf 9731940489) (lf 13087703092) (lf 8117513238520078680100) (lf 9731940489)) (node (lf 12148170917) (lf 819740898383806492) (lf 12148170917) (lf 12148170917)) (node (lf 9224371956933029675210) (lf 981902379933450326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599021) (lf 111063493050442) (lf 16980599021) (lf 16980599021))) (node (node (lf 6107389979) (lf 13691846851) (lf 891810588123512882) (lf 6107389979)) (node (lf 12550758555) (lf 131953610063926) (lf 12550758555) (lf 12550758555)) (node (lf 1925349) (lf 860288693024784392) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 765686710423339016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3440975) (lf 972854491232206860) (lf 2483101701)) (node (lf 417827) (lf 1117004867438575632) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 113263120072748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135037413930598604) (lf 909832139095752740) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624369291) (lf 119859854393379) (lf 6789167521225479897124) (lf 13624369291)) (node (lf 11745419407) (lf 117661166649368) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215052822) (lf 1135007169977516086) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 891817741928415288) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 14631067738) (lf 828753595465138214) (lf 12013756563)) (node (lf 31339772796967) (lf 1135017067730141212) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977997) (lf 1080977173957705806) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007735) (lf 122609640210514) (lf 1007735) (lf 1007735))) (node (node (lf 10477894764999764770828) (lf 123158994116704) (lf 101162049634360) (lf 10477894764999764770828)) (node (lf 1564735) (lf 16107044928) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 860277698176778252) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 8707773004689676255240) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 8117306064141126238228) (lf 1006706695)) (node (lf 1368103) (lf 12482723864) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 1008923970718318636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 860280998456541222) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479093893) (lf 1135014318145765392) (lf 828752495953510436) (lf 112710479093893)) (node (lf 32439150206995) (lf 1008923970718318616) (lf 32439150206995) (lf 32439150206995)) (node (lf 1777753) (lf 131954818023488) (lf 1777753) (lf 1777753)) (node (lf 16711884985) (lf 111057050353732) (lf 16711884985) (lf 16711884985))) (node (node (lf 98966516703378) (lf 113262784528428) (lf 1062940778772955174) (lf 98966516703378)) (node (lf 9076653869361651925158) (lf 9298275991627431346204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 8265105228598277226574) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 6124949611188743929864) (lf 1958111) (lf 1958111))) (node (node (lf 14832378013) (lf 1080983770423492698) (lf 8117513249515194957880) (lf 14832378013)) (node (lf 680003) (lf 16644669560) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 972882532268441612) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 6789140486433576091660) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 828743702276407316) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 113254932512792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271052884099088) (lf 8264961095818015064110) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7718199347) (lf 1004423674323501094) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 10940022812) (lf 1062939679261229092) (lf 13892722831)) (node (lf 133603213631667) (lf 117658213859356) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354476007638) (lf 1117015860944044096) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846315707) (lf 129755190755396) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759301641) (lf 1135014320561684532) (lf 8707755008982864412714) (lf 31337759301641)) (node (lf 11511308769138242404404) (lf 13691633710) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 141302345474265) (lf 9298167939321234718810) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249050849) (lf 738665110243147784) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319067) (lf 100065222246416) (lf 118753162035268) (lf 1319067)) (node (lf 118211393151111) (lf 131956428636256) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 1004400583371014164) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 747674510937079820) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 765688907835981836) (lf 90117)) (node (lf 1269911) (lf 119856431841296) (lf 115455700910148) (lf 1269911)) (node (lf 8486466157489704943750) (lf 138555109113976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 891817739512496148) (lf 16040943819) (lf 16040943819))) (node (node (lf 1188959098322862084) (lf 3309933) (lf 990873288056537108) (lf 1188959098322862084)) (node (lf 90068884532267570048622626) (lf 819754091852234776) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7718264915) (lf 819754092523339828) (lf 7718264915) (lf 7718264915)) (node (lf 16577880275) (lf 860285396771553322) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 109964250284060) (lf 891802893152731172) (lf 13892968591)) (node (lf 8929061900174174208146) (lf 138548935098396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398278219) (lf 117661436018774) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 1004418178912763974) (lf 2072701) (lf 2072701))) (node (node (lf 31338296188937) (lf 1008913531129298998) (lf 8707836073776157229098) (lf 31338296188937)) (node (lf 136351858475188) (lf 113261777895476) (lf 136351858475188) (lf 136351858475188)) (node (lf 9445746397716005191840) (lf 860264503768612872) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3187075) (lf 7969732104954111623176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3293509) (lf 945832893065232396) (lf 1335431)) (node (lf 6509830169) (lf 918834389205827600) (lf 1062970465587003472) (lf 6509830169)) (node (lf 113813212455051) (lf 1080963973643681836) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091627) (lf 860278799299035172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033271307) (lf 3375485) (lf 8707854076080038838292) (lf 5033271307)) (node (lf 1351139264859291684) (lf 13422297112) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 5570600981) (lf 1008918478797406260) (lf 5570600981) (lf 5570600981)) (node (lf 138554707312820) (lf 122607492431922) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 3422724115) (lf 1335360) (lf 8707836070477622345764) (lf 3422724115)) (node (lf 12416622757) (lf 927827290380304412) (lf 12416622757) (lf 12416622757)) (node (lf 1810525) (lf 1080983770759037018) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 118753631862864) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627475) (lf 119860190797914) (lf 945853785262669874) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 113262180548666) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1004411577682149384) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 828737102790721544) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3293521) (lf 972854492306014220) (lf 2483200005)) (node (lf 1351717) (lf 85766202163224) (lf 1351717) (lf 1351717)) (node (lf 129757137707210) (lf 136352864600108) (lf 129757137707210) (lf 129757137707210)) (node (lf 7584210991) (lf 122606553006116) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887580933094851559428) (lf 107212047745040) (lf 7969759141945038684196) (lf 9887580933094851559428)) (node (lf 16174669969) (lf 138551887888408) (lf 16174669969) (lf 16174669969)) (node (lf 119311441649815) (lf 1008918478931623990) (lf 119311441649815) (lf 119311441649815)) (node (lf 9150697582724241866934) (lf 122607895183416) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29138736029715) (lf 16107724912) (lf 8117396146029278461990) (lf 29138736029715)) (node (lf 101717107957927) (lf 1135019266753396764) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 1080981572004216918) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 1062968272133914712) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875768844) (lf 963883583041880142) (lf 891813888269008952) (lf 10478164982626875768844)) (node (lf 1564859) (lf 14362935382) (lf 1564859) (lf 1564859)) (node (lf 1941733) (lf 1004396184787566604) (lf 1941733) (lf 1941733)) (node (lf 3490077) (lf 8707836055084459556872) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3440993) (lf 6789167512429386874900) (lf 2617434119)) (node (lf 10846928735012479320070) (lf 14362001432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1071978770998051014) (lf 1135026961187029036) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695761) (lf 105014501081126) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918820095555379332) (lf 13691543576) (lf 7969822192339821985828) (lf 918820095555379332)) (node (lf 92484965266054652776169490) (lf 1080987063388209176) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53332287348761) (lf 123158993305664) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615707) (lf 14965932100) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 109964250431534) (lf 7453313361573549899818) (lf 3691192343)) (node (lf 35737953558581) (lf 524332) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827035) (lf 8855419053356566134862) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 630578719991365640) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117288054694580748428) (lf 1135030264486920288) (lf 8707836081472738623544) (lf 8117288054694580748428)) (node (lf 1630279) (lf 136353267253326) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 122604942589964) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 7969732107153134878732) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 90119) (lf 3391803) (lf 765688909446594572) (lf 90119)) (node (lf 1237135) (lf 810727101253910544) (lf 120953259130948) (lf 1237135)) (node (lf 13490503816) (lf 819754091852234796) (lf 13490503816) (lf 13490503816)) (node (lf 15772246187) (lf 122605479264276) (lf 15772246187) (lf 15772246187))) (node (node (lf 110510650499207) (lf 3457393) (lf 7748542319452104507412) (lf 110510650499207)) (node (lf 102816082649227) (lf 963869282075574296) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953375891) (lf 9150404814656219037748) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 122606955561002) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 981891931620196380) (lf 8707773020082839044132) (lf 44531361882121)) (node (lf 31339638579221) (lf 981870486713892892) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825607806998102042) (lf 136353133691000) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020102025499227553884) (lf 1062958376529264710) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 84628054252200188107210772) (lf 981891933633462330) (lf 828760193340211250) (lf 84628054252200188107210772)) (node (lf 32439015923739) (lf 138550545711156) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 1004392885984198664) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 7969741112153366380552) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3227975) (lf 8117459182130410602508) (lf 1597579)) (node (lf 10805813393) (lf 1008885487811166224) (lf 990907373722501202) (lf 10805813393)) (node (lf 129207314800843) (lf 113254932676652) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057823949) (lf 860285396368900132) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9597722763) (lf 3539325) (lf 747687702660694052) (lf 9597722763)) (node (lf 25841409253391) (lf 119852807749656) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241689621) (lf 918836590779252790) (lf 6241689621) (lf 6241689621)) (node (lf 8121147447) (lf 972882534818578482) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 1638595) (lf 6789167522324991524902) (lf 5570453523)) (node (lf 12416622757) (lf 112163609083932) (lf 12416622757) (lf 12416622757)) (node (lf 8389369947) (lf 1117015866312949856) (lf 8389369947) (lf 8389369947)) (node (lf 2072813) (lf 12818645072) (lf 2072813) (lf 2072813))) (node (node (lf 14698373275) (lf 131954818703472) (lf 990889781536456754) (lf 14698373275)) (node (lf 16980025501) (lf 136351925076026) (lf 16980025501) (lf 16980025501)) (node (lf 1925315) (lf 1004418174752014344) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 8117396129536604045320) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 6272631656766815633428) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 981870486713761816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1062970472097464460) (lf 123158993305644) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194343) (lf 1004421475165995044) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652997286160605188) (lf 109962102702096) (lf 6789203550022498926628) (lf 9887652997286160605188)) (node (lf 16107552912) (lf 131955086458904) (lf 16107552912) (lf 16107552912)) (node (lf 135804116164759) (lf 1008916280176803898) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259417144) (lf 1004421476508172344) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3556974613) (lf 16913031292) (lf 972868784883269670) (lf 3556974613)) (node (lf 135802102669479) (lf 8043744272225569259548) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053652125) (lf 1117012568046501978) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105535) (lf 122610311299164) (lf 2105535) (lf 2105535))) (node (node (lf 10537361549) (lf 981902379597906006) (lf 909828286778523704) (lf 10537361549)) (node (lf 1441222253865320504) (lf 16644636792) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7449944167) (lf 122604942295052) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 6789068428839538032652) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 828743699860488212) (lf 11208302727)) (node (lf 100617059360903) (lf 16643981336) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 1117024657037197356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323209296) (lf 1004413778718703654) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301723147) (lf 117660831105048) (lf 891802890871013412) (lf 5301723147)) (node (lf 92487031319406406267060242) (lf 10469343260) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8120901657) (lf 963883575726948416) (lf 8120901657) (lf 8120901657)) (node (lf 8255266875) (lf 118753631862852) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282159251) (lf 981891932828155950) (lf 8707691958588081111082) (lf 12282159251)) (node (lf 66524816023607) (lf 14362001452) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555800657) (lf 9150566962934502342742) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034785) (lf 6051198663690790535176) (lf 8658034785) (lf 8658034785))) (node (node (lf 778273) (lf 810727101253746704) (lf 108857020432452) (lf 778273)) (node (lf 12027736550504384708614) (lf 131955757547606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361843598311524) (lf 860277698713649172) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309867) (lf 6272640659568023879692) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 7305739392490930634764) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 1008885487811002384) (lf 8707854103567829532742) (lf 1826959)) (node (lf 1663051) (lf 112162266054700) (lf 1663051) (lf 1663051)) (node (lf 62129722662957) (lf 990896931314827284) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 900799099506311300) (lf 3252619) (lf 1062930883168305172) (lf 900799099506311300)) (node (lf 1053944579064422562) (lf 1135006070465789976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089988771729391762) (lf 1080962874132135988) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980582629) (lf 1004418177033715754) (lf 16980582629) (lf 16980582629))) (node (node (lf 9731956877) (lf 11678277678) (lf 90166933454884) (lf 9731956877)) (node (lf 12416622771) (lf 918829991964557340) (lf 12416622771) (lf 12416622771)) (node (lf 121510733373595) (lf 1008919579651211342) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599005) (lf 972888583004946506) (lf 16980599005) (lf 16980599005))) (node (node (lf 1269787) (lf 117658683621440) (lf 8707691962986127622194) (lf 1269787)) (node (lf 12550824107) (lf 13691699254) (lf 12550824107) (lf 12550824107)) (node (lf 942147) (lf 1004396184519131144) (lf 942147) (lf 942147)) (node (lf 3449251) (lf 7305676339897124077576) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3195211) (lf 909804097522712588) (lf 1089541)) (node (lf 303139) (lf 981894679593959440) (lf 303139) (lf 303139)) (node (lf 8043708269824413548682) (lf 136347495432236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135039063399416036) (lf 122606552907812) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476787339) (lf 3473791) (lf 7969741127546529169444) (lf 11476787339)) (node (lf 11745452199) (lf 138546787123224) (lf 11745452199) (lf 11745452199)) (node (lf 65426781003847) (lf 1008906378532094006) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 1062954527366152242) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 13826023502) (lf 765703203097755686) (lf 14161191059)) (node (lf 1482901) (lf 1008916278163537948) (lf 1482901) (lf 1482901)) (node (lf 6510321693) (lf 1135043458961997944) (lf 6510321693) (lf 6510321693)) (node (lf 1056887) (lf 1004421478253002834) (lf 1056887) (lf 1056887))) (node (node (lf 51129237069837) (lf 117661435977814) (lf 945857082321043512) (lf 51129237069837)) (node (lf 16912957596) (lf 14362001472) (lf 16912957596) (lf 16912957596)) (node (lf 8929278100447367282850) (lf 1062954524547579912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 972852292208853000) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3539287) (lf 738671708118220820) (lf 11074183301)) (node (lf 125355399856260) (lf 360472) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535523106831) (lf 1008919572671741996) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943791) (lf 90166933577764) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 963877532305375248) (lf 7969795170742057713700) (lf 86321394720901)) (node (lf 32439284441139) (lf 981897974504865816) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061571222) (lf 117661166649408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775325369) (lf 108864469516356) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99516339626117) (lf 13423370284) (lf 945847186716491814) (lf 99516339626117)) (node (lf 135801968418967) (lf 8855446047466539712540) (lf 135801968418967) (lf 135801968418967)) (node (lf 1135028616763637916) (lf 1135030265090900064) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023663) (lf 129755190755432) (lf 2023663) (lf 2023663))) (node (node (lf 10805813397) (lf 1117010366271782998) (lf 101162049732664) (lf 10805813397)) (node (lf 565315) (lf 14631403610) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 76972189941772) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 8707529812508821061644) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 7748461254658811691028) (lf 11208417415)) (node (lf 1035927981531652258) (lf 4295327768) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62128917192721) (lf 819750793988456494) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541484) (lf 972882534013272102) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956875) (lf 136350381572120) (lf 972867685371641892) (lf 9731956875)) (node (lf 102816485367955) (lf 13423050780) (lf 102816485367955) (lf 102816485367955)) (node (lf 136903762043081) (lf 981902372551442496) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599003) (lf 12818645060) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 927848737702264884) (lf 93465468239914) (lf 14429905047)) (node (lf 66524279119897) (lf 16643981356) (lf 66524279119897) (lf 66524279119897)) (node (lf 106390194929471084095537184) (lf 9298167937122211463254) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657838145) (lf 6125057697579801018376) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 1116971880478343184) (lf 111057654333508) (lf 188431)) (node (lf 127008023060679) (lf 131956025983066) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 860280997248581652) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 7453232280287582666764) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 828739304229896204) (lf 1335429)) (node (lf 4362346525) (lf 900818891184701456) (lf 972892974139195472) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 837769590141796396) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429734148749317144620) (lf 122605479460884) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1138699) (lf 3506553) (lf 8117540251321749930004) (lf 1138699)) (node (lf 24741897609229) (lf 981884780365135896) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973368901) (lf 1008916279774150708) (lf 5973368901) (lf 5973368901)) (node (lf 138555110080740) (lf 105014769811498) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 10805715085) (lf 12215148598) (lf 945846088681275428) (lf 10805715085)) (node (lf 12148170901) (lf 918834390011133980) (lf 12148170901) (lf 12148170901)) (node (lf 8191345281055680184474) (lf 1008923977697722454) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599005) (lf 111057654505546) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537361555) (lf 113263120769102) (lf 8117459203021131530290) (lf 10537361555)) (node (lf 16845856939) (lf 136351656640566) (lf 16845856939) (lf 16845856939)) (node (lf 1990885) (lf 1004403881100640264) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 8707628889501600137224) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 990868890010124300) (lf 4630585349)) (node (lf 1351843) (lf 1135019265948090384) (lf 1351843) (lf 1351843)) (node (lf 130306960629963) (lf 117661166649388) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399366860) (lf 909817291058266148) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13624500363) (lf 107212047581200) (lf 765702101170208804) (lf 13624500363)) (node (lf 16040452263) (lf 119860189937688) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748167) (lf 112163609296950) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 1004411580903374904) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 14631329882) (lf 7305739406784581795878) (lf 14161240211)) (node (lf 31339772796951) (lf 927853683893977116) (lf 31339772796951) (lf 31339772796951)) (node (lf 139103322218715) (lf 1117005970976735310) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007727) (lf 1062964968028889170) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 131955086876784) (lf 1062950674377506872) (lf 85837127537679366701088780)) (node (lf 532543) (lf 16643981376) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 1004392886252634124) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 972852292208951304) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 738671709728833556) (lf 1543577607)) (node (lf 30239724199943) (lf 524312) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405532717255) (lf 1080981565829988396) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 860285396503117862) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 1335320) (lf 7305739405685070168100) (lf 702640716170477700)) (node (lf 63225878454323) (lf 1080981565829988376) (lf 63225878454323) (lf 63225878454323)) (node (lf 6510288983) (lf 136352864600128) (lf 6510288983) (lf 6510288983)) (node (lf 141303956054201) (lf 122609103093828) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 98966046916740) (lf 123156241842220) (lf 8707836071577133973542) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 11677319212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 8855401038958056620110) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 6272523563778688778248) (lf 1958079) (lf 1958079))) (node (node (lf 10537312397) (lf 1080987068958376032) (lf 945857083797553208) (lf 10537312397)) (node (lf 1630403) (lf 16913105020) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1004421473555382284) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 738667309266403340) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3342697) (lf 8707691946493453205524) (lf 1122313)) (node (lf 1400875) (lf 117653515894808) (lf 1400875) (lf 1400875)) (node (lf 1513271053890756624) (lf 9297978763947629002798) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2023667) (lf 105014501376038) (lf 2023667) (lf 2023667))) (node (node (lf 11745222795) (lf 13087506460) (lf 7453376408669798318116) (lf 11745222795)) (node (lf 133603213598867) (lf 119857237147676) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354006221000) (lf 1135030259721961536) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846250203) (lf 129749620613188) (lf 16846250203) (lf 16846250203))) (node (node (lf 31338296188949) (lf 878304194132918326) (lf 909820590197129258) (lf 31338296188949)) (node (lf 11511308765289750364184) (lf 100067638165556) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 123709890961569) (lf 9298276029010826690656) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249018097) (lf 7305649318299359805448) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319063) (lf 9664200720) (lf 120952453726276) (lf 1319063)) (node (lf 8486466157489772093634) (lf 136354475212896) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040960235) (lf 828743699524943892) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 8707610877302113878028) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 7748398199865981878284) (lf 155653)) (node (lf 1269903) (lf 123154966773776) (lf 1062964968028782660) (lf 1269903)) (node (lf 119310502125705) (lf 810743593928343596) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 1004411578487455764) (lf 16040943787) (lf 16040943787))) (node (node (lf 1188963496369373188) (lf 3342701) (lf 81370840334356) (lf 1188963496369373188)) (node (lf 90068884478223274941366282) (lf 98960341893144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63228026216531) (lf 7896026217641687826484) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 860288695306485802) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 112163273539612) (lf 8707755005684329529380) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 810733698323677212) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104575551798932480008470554) (lf 119860459274330) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020102025499227553884) (lf 1004421477447696454) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 48932092846089) (lf 1080971125167358006) (lf 8707854088174666743850) (lf 48932092846089)) (node (lf 16644513974) (lf 123157382692916) (lf 16644513974) (lf 16644513974)) (node (lf 1153045214564941984) (lf 860268901815189512) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 738665112659066888) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3342661) (lf 76972793823244) (lf 1597575)) (node (lf 4362346513) (lf 9150404794865009737744) (lf 129749620686928) (lf 4362346513)) (node (lf 129207314784459) (lf 1116992771199516716) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507057873101) (lf 1004393987374891044) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2885804043) (lf 3391869) (lf 1062930883168501780) (lf 2885804043)) (node (lf 1351139264859291660) (lf 13690732568) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 6241853509) (lf 8043708256622689763380) (lf 6241853509) (lf 6241853509)) (node (lf 138555109966004) (lf 1004411580500721714) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 5570207763) (lf 548928) (lf 990882084955062308) (lf 5570207763)) (node (lf 12416622741) (lf 981870486714056732) (lf 12416622741) (lf 12416622741)) (node (lf 6510321755) (lf 1117012567778066522) (lf 6510321755) (lf 6510321755)) (node (lf 17249050861) (lf 122610042732624) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698111123) (lf 123158725419104) (lf 8117540267814424346674) (lf 14698111123)) (node (lf 12550840477) (lf 119859250413626) (lf 12550840477) (lf 12550840477)) (node (lf 1892547) (lf 909832137216704520) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 7305739390291907379208) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3342673) (lf 8707836057283482812428) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 109961631989784) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120960038027404) (lf 113263388508204) (lf 120960038027404) (lf 120960038027404)) (node (lf 7449960495) (lf 945860936114782244) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887652990688889487364) (lf 878297594512916496) (lf 8117333094534983532580) (lf 9887652990688889487364)) (node (lf 1425552) (lf 113263388508184) (lf 1425552) (lf 1425552)) (node (lf 135804250415255) (lf 1117004869988712502) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 945860937456959544) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 16644333688) (lf 828753597881057318) (lf 29139004465171)) (node (lf 101717107957911) (lf 7896134290838605381660) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218701) (lf 1117010369023246422) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105591) (lf 1062968266563772504) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 981897981551394894) (lf 8707755016679445807160) (lf 86322065875085)) (node (lf 1564855) (lf 14631370842) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 860285394758287372) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 1062924286098735112) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 765693305882492948) (lf 4765048839)) (node (lf 10847144912193109418018) (lf 14630469656) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 999912930287337614) (lf 1080987063388209196) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242088) (lf 122606687125542) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 13691805720) (lf 8117396144929766834212) (lf 1171471)) (node (lf 92487031319406406334308386) (lf 1117015860944044056) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526426882073) (lf 131955086458944) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615675) (lf 115461539381316) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 112163273687086) (lf 828755795293700138) (lf 5838675991)) (node (lf 31339772813337) (lf 1638444) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 9150566958536455831630) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 7969624018563054534664) (lf 8658067553) (lf 8658067553))) (node (node (lf 270363) (lf 1117024662070427760) (lf 990893080071340088) (lf 270363)) (node (lf 56630687948871) (lf 138552290541646) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044900) (lf 1062954524816015372) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326247) (lf 8117306059743079727116) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 801717704049704972) (lf 155655)) (node (lf 1564823) (lf 79169132527632) (lf 129749620686916) (lf 1564823)) (node (lf 118760746303624) (lf 837768490630152236) (lf 118760746303624) (lf 118760746303624)) (node (lf 9224444023324234301610) (lf 1004418175557320724) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110510650499205) (lf 3482023) (lf 945837291111841812) (lf 110510650499205)) (node (lf 129205167055019) (lf 1008905279020367896) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092909203) (lf 112162266153012) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980582643) (lf 891817740988891178) (lf 16980582643) (lf 16980582643))) (node (node (lf 44532435656717) (lf 1008895937198424092) (lf 945846087204864036) (lf 44532435656717)) (node (lf 29140480991253) (lf 1008892084880769052) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 138552156946556) (lf 121510733439179) (lf 121510733439179)) (node (lf 1711436586065690716) (lf 1062972120894373958) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 84628054252196339615170568) (lf 1008913531397734458) (lf 7969822200036403380274) (lf 84628054252196339615170568)) (node (lf 67623924949035) (lf 102266795671606) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 860278797419986952) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 8707610875103090622472) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3293511) (lf 891789699013197836) (lf 1335443)) (node (lf 15100813469) (lf 1116971880478670864) (lf 1062964968028962898) (lf 15100813469)) (node (lf 120410416439435) (lf 117653516058668) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091597) (lf 860288694903832612) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10403029131) (lf 3359103) (lf 7305658340891777351716) (lf 10403029131)) (node (lf 61026049810471) (lf 123151745286168) (lf 61026049810471) (lf 61026049810471)) (node (lf 1531274456747098132) (lf 112162400370742) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 7986896983) (lf 1004421476105519154) (lf 7986896983) (lf 7986896983))) (node (node (lf 10134659219) (lf 1671331) (lf 765703200681836582) (lf 10134659219)) (node (lf 12416622741) (lf 927851484870721564) (lf 12416622741) (lf 12416622741)) (node (lf 6241869853) (lf 1135030264822464608) (lf 6241869853) (lf 6241869853)) (node (lf 2072797) (lf 6980100176) (lf 2072797) (lf 2072797))) (node (node (lf 8043618171440365453450) (lf 136352865214584) (lf 891813885987291192) (lf 8043618171440365453450)) (node (lf 12483723420) (lf 1638464) (lf 12483723420) (lf 12483723420)) (node (lf 1925283) (lf 1004421473286946824) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 828737105206640648) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 6789140490831622602772) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 1008892084880637976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 129757137707148) (lf 131955086458924) (lf 129757137707148) (lf 129757137707148)) (node (lf 16175194319) (lf 990896932388569124) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 109964250185744) (lf 7305712384087305895972) (lf 86321394720907)) (node (lf 16107552912) (lf 136353133035544) (lf 16107552912) (lf 16107552912)) (node (lf 135804116066455) (lf 8265123232001670463546) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259286072) (lf 990896933730746424) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3557007381) (lf 98960543219756) (lf 91266444984358) (lf 3557007381)) (node (lf 135802102669463) (lf 8265105201110486532124) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135030266232520908) (lf 1135026966556016730) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056439) (lf 1062970471157170268) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 1008923975214694486) (lf 8707773031077955321912) (lf 121506572230797)) (node (lf 11806492703664705568800) (lf 16913072252) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 891817738975625228) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 666609715228344332) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 7305739396888977145876) (lf 13355786375)) (node (lf 127005875364007) (lf 16912449560) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192783) (lf 1135039055815114796) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132188991568) (lf 122606687223846) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3154239495) (lf 119859854393368) (lf 909817289648930852) (lf 3154239495)) (node (lf 102816619602099) (lf 98966515908636) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769369) (lf 981897974504865856) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255135803) (lf 122610042732612) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 1008913530592428078) (lf 891806189405896746) (lf 14429642899)) (node (lf 66524279136281) (lf 14630469676) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555735073) (lf 9298140915524447191126) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658034753) (lf 6789068426640514777096) (lf 8658034753) (lf 8658034753))) (node (node (lf 221207) (lf 819734300642705424) (lf 108858631045188) (lf 221207)) (node (lf 118211393167559) (lf 136353804124246) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361844068098150) (lf 1004392886789505044) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3391789) (lf 6789149493632830849036) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 7453313345080875483148) (lf 1106053)) (node (lf 8191210140627507527822) (lf 1116971880478507024) (lf 1062958370959196230) (lf 8191210140627507527822)) (node (lf 12175328519692063694914) (lf 1008905279020367916) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930605) (lf 1004423673115541524) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 109960357789828) (lf 3408249) (lf 8117513229723985657876) (lf 109960357789828)) (node (lf 1053937981793255562) (lf 100059853537304) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970752647314) (lf 1116991671687970868) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980582581) (lf 972882534281707562) (lf 16980582581) (lf 16980582581))) (node (node (lf 9731956873) (lf 13087653934) (lf 1062939679261327396) (lf 9731956873)) (node (lf 101716973740181) (lf 810733699129049116) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855819) (lf 1117005970708299854) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072827) (lf 1004421477716131914) (lf 2072827) (lf 2072827))) (node (node (lf 3959660571) (lf 117660831105088) (lf 97861904138290) (lf 3959660571)) (node (lf 12550824091) (lf 113261912113206) (lf 12550824091) (lf 12550824091)) (node (lf 106994141370981130044981282) (lf 860285394489851912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 7453250292487068925960) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3244363) (lf 8707773006888699510796) (lf 872488965)) (node (lf 319523) (lf 1008916277358231568) (lf 319523) (lf 319523)) (node (lf 8634004080183119200394) (lf 138546787123244) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994218402152652) (lf 891817740586237988) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13624270987) (lf 3506559) (lf 747687705076613156) (lf 13624270987)) (node (lf 11745452175) (lf 13691846680) (lf 11745452175) (lf 11745452175)) (node (lf 103366625961301253300994070) (lf 1080963973643763766) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130775) (lf 105015709040696) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 14362632278) (lf 8707628905994274553894) (lf 12013723795)) (node (lf 12148056213) (lf 1080973872201596956) (lf 12148056213) (lf 12148056213)) (node (lf 68725987057693) (lf 981897982155374670) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 1004423677276291154) (lf 1056879) (lf 1056879))) (node (node (lf 18143888187405) (lf 119860459233370) (lf 972878680487919672) (lf 18143888187405)) (node (lf 138550948823196) (lf 14630469696) (lf 138550948823196) (lf 138550948823196)) (node (lf 1876069) (lf 860268902083624972) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 1062924286098440200) (lf 3326229) (lf 3326229)))) (node (node (node (lf 738671712145571973) (lf 3359067) (lf 7748371182666264117268) (lf 738671712145571973)) (node (lf 1026919682161262724) (lf 12080021528) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 43435743043599) (lf 1117005965339246636) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 1062954526426628132) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787525) (lf 981891930814890000) (lf 8117369123332002562084) (lf 112709673787525)) (node (lf 30240126951443) (lf 1117005965339246616) (lf 30240126951443) (lf 30240126951443)) (node (lf 9076798002144061472918) (lf 119860189937728) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018073) (lf 122608834625604) (lf 17249018073) (lf 17249018073))) (node (node (lf 810733704834072708) (lf 13691543596) (lf 972868784883367974) (lf 810733704834072708)) (node (lf 135801968320663) (lf 9150593952646429409308) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232406172) (lf 1117024662674407536) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2023647) (lf 5460866824533992112136) (lf 2023647) (lf 2023647))) (node (node (lf 121506840682645) (lf 1117010368419266646) (lf 1062950674377605176) (lf 121506840682645)) (node (lf 581699) (lf 15034056800) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 945860934504169484) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 6125057699778824273932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 7969822183543728963604) (lf 13355901063)) (node (lf 1035923583015338118) (lf 13422133272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513271053890756686) (lf 918834391219093550) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1990771) (lf 1004421475300212774) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 136352529055768) (lf 990882084149559332) (lf 9731956871)) (node (lf 133602810945683) (lf 13691486236) (lf 133602810945683) (lf 133602810945683)) (node (lf 136904298930377) (lf 1008923970718318656) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980598971) (lf 6980100164) (lf 16980598971) (lf 16980598971))) (node (node (lf 963870385950048390) (lf 963877534721294388) (lf 1062942977796112426) (lf 963870385950048390)) (node (lf 66524816023577) (lf 16912449580) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095471648) (lf 8855446081551400173658) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050873) (lf 6272631650169745866760) (lf 17249050873) (lf 17249050873))) (node (node (lf 778263) (lf 85771570872336) (lf 1062960569982206020) (lf 778263)) (node (lf 118210990497927) (lf 136354072559706) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742763) (lf 1004396185324437524) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 747674509326467084) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 8707691942095406694412) (lf 1597573)) (node (lf 6509830173) (lf 7896017190651223769104) (lf 1062964968028782672) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 100059853537324) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314407980) (lf 1062954525352886292) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1006739467) (lf 3539321) (lf 972858890352525332) (lf 1006739467)) (node (lf 59926403964965) (lf 1008906378532012056) (lf 59926403964965) (lf 59926403964965)) (node (lf 5973368853) (lf 1080973873812209716) (lf 5973368853) (lf 5973368853)) (node (lf 1135043461781422260) (lf 1062972119015325738) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 10805715081) (lf 13087719478) (lf 8707809048879858073636) (lf 10805715081)) (node (lf 1482931) (lf 9150404801462079504412) (lf 1482931) (lf 1482931)) (node (lf 9224371956933029675162) (lf 1080981571735781462) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050861) (lf 1062960569982378058) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537361547) (lf 113263121031246) (lf 97863514849330) (lf 10537361547)) (node (lf 16845856923) (lf 138550679928886) (lf 16845856923) (lf 16845856923)) (node (lf 1876163) (lf 105012487815176) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 7748434226463977652232) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 76972793921548) (lf 1409392645)) (node (lf 1368227) (lf 10469212184) (lf 1368227) (lf 1368227)) (node (lf 121509793849485) (lf 119860189937708) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 1004413778584485924) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 878287698908119056) (lf 7305676355290286866468) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 123158724870168) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415315) (lf 963880283634581558) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 909832140437930040) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 15033720928) (lf 7453313359374526644262) (lf 14161436819)) (node (lf 65424767508531) (lf 963882480913006620) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709890977949) (lf 1135020369486250062) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007711) (lf 1062972121699680338) (lf 1007711) (lf 1007711))) (node (node (lf 10478164982626875818004) (lf 131955087138928) (lf 7453376419664914595896) (lf 10478164982626875818004)) (node (lf 516155) (lf 16912449600) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 860278797688422412) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 74773770665992) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 8707601874500905631764) (lf 2617319431)) (node (lf 56628540203047) (lf 1638424) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813078204559) (lf 1117010363385823276) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1004400584578973734) (lf 1974385) (lf 1974385))) (node (node (lf 918813498284261508) (lf 1597464) (lf 7453313358275015016484) (lf 918813498284261508)) (node (lf 32439284424723) (lf 1117010363385823256) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120901719) (lf 138551887888448) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315055288) (lf 5369266239) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 810733704834072708) (lf 123158389325868) (lf 1062940778773151782) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 12080021548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 9150548944137946316878) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 6789032397843495747592) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 1117015863829921888) (lf 8707809059874974351416) (lf 121506572181645)) (node (lf 1663171) (lf 117661569302606) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 990896930777956364) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 7305649320498383061004) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3178861) (lf 81369229721620) (lf 13745036271623)) (node (lf 32438747504683) (lf 123151745122328) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 112163609231406) (lf 1728595) (lf 1728595)) (node (lf 2056435) (lf 122606687420454) (lf 2056435) (lf 2056435))) (node (node (lf 13892706443) (lf 878301993364799516) (lf 891802891542118436) (lf 13892706443)) (node (lf 6863008549520194945170) (lf 123155772080156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1117015867454570696) (lf 1135039055815114816) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846250171) (lf 129757338239044) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 112163273752630) (lf 93465468338218) (lf 31337759285257)) (node (lf 11511308769138242387992) (lf 12080119860) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 141302345441441) (lf 122605479125012) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249018081) (lf 7453223270889304653832) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319055) (lf 13422952464) (lf 6979977284) (lf 1319055)) (node (lf 7896134315035445444742) (lf 138553498501216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 860288693830090772) (lf 16846266603) (lf 16846266603)) (node (lf 3391797) (lf 6789167508031340363788) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 7969759128750899150860) (lf 286725)) (node (lf 1564827) (lf 136349106503696) (lf 118754235842628) (lf 1564827)) (node (lf 14497161414) (lf 819750793317302316) (lf 14497161414) (lf 14497161414)) (node (lf 16846250187) (lf 1004413777510744084) (lf 16846250187) (lf 16846250187))) (node (node (lf 1188963496839159814) (lf 3285391) (lf 1062930883168206868) (lf 1188963496839159814)) (node (lf 90068884532266470469812234) (lf 112162266054680) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222074355730) (lf 8264961099116549947444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 1004403883382341674) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 927848736091652124) (lf 7969903257133114802212) (lf 1187857)) (node (lf 1482805) (lf 819740897712635932) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 123158994157664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1711438235534573676) (lf 1004423676470984774) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 84626873552489231146975240) (lf 112163273785402) (lf 1062942977796407338) (lf 84626873552489231146975240)) (node (lf 16644513972) (lf 131953475846196) (lf 16644513972) (lf 16644513972)) (node (lf 1153045214564909216) (lf 1004384089891045384) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3219847) (lf 8707601867903835865096) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3162439) (lf 1062926485121695756) (lf 1204363)) (node (lf 6509830161) (lf 109960826978320) (lf 972892975212986450) (lf 6509830161)) (node (lf 120410282221707) (lf 13422297132) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127639757) (lf 860280998322323492) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2885902347) (lf 3416479) (lf 6567788577942053109796) (lf 2885902347)) (node (lf 1351139264859242508) (lf 113254932676632) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 6241853461) (lf 8043744285419708792884) (lf 6241853461) (lf 6241853461)) (node (lf 2023543) (lf 105015306485810) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 1597504) (lf 8707854084876131860516) (lf 3422740499)) (node (lf 1515701) (lf 1008892084880932892) (lf 1515701) (lf 1515701)) (node (lf 68725987057755) (lf 1135026966287581274) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050845) (lf 120952655151184) (lf 17249050845) (lf 17249050845))) (node (node (lf 12550627467) (lf 123158725681248) (lf 972875383026942002) (lf 12550627467)) (node (lf 16980074677) (lf 123157785346106) (lf 16980074677) (lf 16980074677)) (node (lf 1892515) (lf 105012487913480) (lf 1892515) (lf 1892515)) (node (lf 3260685) (lf 828737103596027912) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3293523) (lf 8707854071681992327180) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 112160655245336) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 129756131049612) (lf 117661435084844) (lf 129756131049612) (lf 129756131049612)) (node (lf 7449731119) (lf 1004418176631062564) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997286160605194) (lf 878300893047848976) (lf 765702103586127908) (lf 9887652997286160605194)) (node (lf 1966254) (lf 117661435084824) (lf 1966254) (lf 1966254)) (node (lf 135804116164807) (lf 1135019268498227254) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 1004418177973239864) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 29139004497941) (lf 16644595832) (lf 8707691956389057855526) (lf 29139004497941)) (node (lf 135802102669491) (lf 8043708243428550230044) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890863261) (lf 1135024767532761174) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105583) (lf 1062972122102333528) (lf 2105583) (lf 2105583))) (node (node (lf 10537361557) (lf 1008919579315667022) (lf 909828285167910968) (lf 10537361557)) (node (lf 1564847) (lf 15034024032) (lf 1564847) (lf 1564847)) (node (lf 1876133) (lf 860288693293219852) (lf 1876133) (lf 1876133)) (node (lf 3359007) (lf 6051198665889813790732) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 8707628896098669903892) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 15033171992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1071978770998050958) (lf 1117015860944044076) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577312605488510992464) (lf 891817740720455718) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3154255887) (lf 113262784528408) (lf 828752498369429540) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 1135030259721961496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120967257) (lf 136353133035584) (lf 8120967257) (lf 8120967257)) (node (lf 8255332443) (lf 122609640030276) (lf 8255332443) (lf 8255332443))) (node (node (lf 3691175955) (lf 927848737299611694) (lf 7969822195638356869162) (lf 3691175955)) (node (lf 66524279136309) (lf 1671212) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 9298140911126400680014) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 630578721601978376) (lf 8658067521) (lf 8658067521))) (node (node (lf 270359) (lf 702640708586242064) (lf 8707854095871248138296) (lf 270359)) (node (lf 12027736550504854511682) (lf 119861129461846) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 1062926485121916940) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 738667311682322444) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548871) (lf 3375425) (lf 801717704855011340) (lf 548871)) (node (lf 1826967) (lf 109960826814480) (lf 8707773038774536716358) (lf 1826967)) (node (lf 118760746303624) (lf 98960341893164) (lf 118760746303624) (lf 118760746303624)) (node (lf 1941613) (lf 972882532805312532) (lf 1941613) (lf 1941613))) (node (node (lf 79174032212100) (lf 3506545) (lf 972858889278717972) (lf 79174032212100)) (node (lf 129204361715851) (lf 1080962874132037656) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089990970954113218) (lf 963869282075672628) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712097973) (lf 1004411579963850794) (lf 16712097973) (lf 16712097973))) (node (node (lf 10035389081661512728588) (lf 1008913529384468508) (lf 972867685371740196) (lf 10035389081661512728588)) (node (lf 31339638464533) (lf 1134992876326191132) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139091) (lf 963883583377424462) (lf 138003542139091) (lf 138003542139091)) (node (lf 1711438235534458972) (lf 111057050402890) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 84628054252200188107210760) (lf 13423108160) (lf 8117396152626348228658) (lf 84628054252200188107210760)) (node (lf 11585104751532957909018) (lf 12214337590) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942183) (lf 1004393985495842824) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 6789167505832317108232) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3342663) (lf 8707754992490189996044) (lf 1597587)) (node (lf 15100813457) (lf 1134986279256588304) (lf 8707854113463434182744) (lf 15100813457)) (node (lf 129206509461643) (lf 123151745286188) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104127590605) (lf 1004403882979688484) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 3383707) (lf 747687703466000420) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 131948912050200) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 927841584031465526) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 990896933328093234) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 1671363) (lf 7305676356389798494246) (lf 10403094675)) (node (lf 12148056213) (lf 963880281889751068) (lf 12148056213) (lf 12148056213)) (node (lf 68725718605853) (lf 1117024662405972080) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980484317) (lf 129749620613200) (lf 16980484317) (lf 16980484317))) (node (node (lf 1286173) (lf 138551888207996) (lf 909828284765208632) (lf 1286173)) (node (lf 16912957620) (lf 1671232) (lf 16912957620) (lf 16912957620)) (node (lf 1990851) (lf 1004423672310235144) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 8707691939896383438856) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 738671707312914452) (lf 10000375941)) (node (lf 98967120789636) (lf 1116978477548142616) (lf 98967120789636) (lf 98967120789636)) (node (lf 1695823) (lf 136353133035564) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1004423674189283364) (lf 16175194287) (lf 16175194287))) (node (node (lf 112709673787531) (lf 112163273441296) (lf 801730898994544676) (lf 112709673787531)) (node (lf 1966224) (lf 138552156323864) (lf 1966224) (lf 1966224)) (node (lf 9076798002144061571270) (lf 13691846720) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130777) (lf 105015709335608) (lf 16712130777) (lf 16712130777))) (node (node (lf 83417800140907063963435012) (lf 102259078152236) (lf 891803991053746214) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 8265123215508996046876) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520860) (lf 1080987069562355808) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 1062970465587028060) (lf 2056431) (lf 2056431))) (node (node (lf 14832345243) (lf 1008923977362178134) (lf 972878680488017976) (lf 14832345243)) (node (lf 1441222253865320480) (lf 13826097230) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047274535) (lf 1004411577950584844) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 666609716033650700) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 7453313349478921994260) (lf 11208351879)) (node (lf 127005338427527) (lf 98959536521240) (lf 127005338427527) (lf 127005338427527)) (node (lf 53331750412305) (lf 6715425586424339398702) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194349) (lf 945860936248999974) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301723143) (lf 123156241842200) (lf 90165322743844) (lf 5301723143)) (node (lf 100617462112403) (lf 100066027552796) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709622509769) (lf 1117005965339246656) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980599027) (lf 120959097602116) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 1135014320159031342) (lf 93463857627178) (lf 12282159239)) (node (lf 35737953542169) (lf 15033172012) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471084095537232) (lf 8855446079352376918102) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657969249) (lf 666607517010395144) (lf 8657969249) (lf 8657969249))) (node (node (lf 221199) (lf 79169132363792) (lf 1062958370958917700) (lf 221199)) (node (lf 127007486189767) (lf 138552827412566) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361844068098148) (lf 860278798225293332) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3457325) (lf 747674508521160716) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 828739302619283468) (lf 1138821)) (node (lf 2214830105) (lf 1134986279256424464) (lf 8707836091368343273546) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 1080962874132037676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314408036) (lf 105013293416468) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 109960827576454) (lf 3424633) (lf 945837292588253204) (lf 109960827576454)) (node (lf 1053944578863022218) (lf 112162400288792) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 927851486481334324) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16711983285) (lf 990896932791222314) (lf 16711983285) (lf 16711983285))) (node (node (lf 88520417976457) (lf 12080930868) (lf 7969939285930133831716) (lf 88520417976457)) (node (lf 12416622771) (lf 8264952078723155656732) (lf 12416622771) (lf 12416622771)) (node (lf 138003407790235) (lf 1135020369217814606) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180253) (lf 1004423676739420234) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107144219) (lf 13691846819) (lf 7453376416366379712562) (lf 6107144219)) (node (lf 16845856947) (lf 123157516910646) (lf 16845856947) (lf 16845856947)) (node (lf 1892581) (lf 1004400582565707784) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 765686708812726280) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 945832893065330700) (lf 1409359877)) (node (lf 352291) (lf 1135017066924834832) (lf 352291) (lf 352291)) (node (lf 8634058123378647646346) (lf 13691846700) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135039063399416012) (lf 1004411579561197604) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 11476885643) (lf 3539327) (lf 8707610890496253411364) (lf 11476885643)) (node (lf 16040452267) (lf 113263120072728) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 1116992771199598646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 122607895085112) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 14362894422) (lf 801731998506172454) (lf 14161207443)) (node (lf 1499191) (lf 1117002669220626460) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 1008919579919646798) (lf 8389369885) (lf 8389369885)) (node (lf 1056863) (lf 115455701016658) (lf 1056863) (lf 1056863))) (node (node (lf 51129237020685) (lf 123158993854560) (lf 990893079265837112) (lf 51129237020685)) (node (lf 16912908444) (lf 15033172032) (lf 16912908444) (lf 16912908444)) (node (lf 7315726437) (lf 1004384090159480844) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 8707754990291166740488) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3391835) (lf 7969732111551181389844) (lf 1105927)) (node (lf 1026919682161262724) (lf 12214255640) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100949364644900102929465358) (lf 1135020364117164076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 1062972118612672548) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479126669) (lf 1008913528579162128) (lf 8707664933691781955620) (lf 112710479126669)) (node (lf 63225610018867) (lf 981902372551442456) (lf 63225610018867) (lf 63225610018867)) (node (lf 9076798001593970114710) (lf 123158724870208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018041) (lf 111063492804676) (lf 17249018041) (lf 17249018041))) (node (node (lf 85771907383428) (lf 13691805740) (lf 91266445082662) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 9298167905236374257692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1135043459230433400) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 6051162634893771505672) (lf 2023615) (lf 2023615))) (node (node (lf 10805813389) (lf 1008926176385433690) (lf 7969939296925250109496) (lf 10805813389)) (node (lf 614467) (lf 16107798640) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1004418175020449804) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 6272631652368769122316) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 8117396136133673811988) (lf 13356032135)) (node (lf 1035927981061849222) (lf 13690568728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513262256791076880) (lf 8043600166933097791534) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986896947) (lf 990896932522786854) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745239183) (lf 138551552344088) (lf 90166933356580) (lf 11745239183)) (node (lf 102816619585683) (lf 113260167282716) (lf 102816619585683) (lf 102816619585683)) (node (lf 123159866687688) (lf 1008926169741606976) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846315739) (lf 14966128708) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301653) (lf 1008913530995081268) (lf 891806191687614506) (lf 31337759301653)) (node (lf 11511056563710617616408) (lf 13423198254) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 106390194929471083827036192) (lf 9150593986731289870426) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050865) (lf 6789140484234552836104) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 900805697044971536) (lf 115454224498756) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 138553095848026) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 860285395295158292) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 7969741114352389636108) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 891789696731480076) (lf 1138823)) (node (lf 2214797329) (lf 8264952072126085890064) (lf 990910671452045392) (lf 2214797329)) (node (lf 120410416455883) (lf 112162400288812) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788191944845590572) (lf 1062930883168428052) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1812045835) (lf 3187075) (lf 8707836061681529323540) (lf 1812045835)) (node (lf 59926403964941) (lf 1080963973643681816) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241804357) (lf 963882482523619380) (lf 6241804357) (lf 6241804357)) (node (lf 138555110080692) (lf 1004403883919212594) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 720655664502898824) (lf 13087752250) (lf 8117540260117842952228) (lf 720655664502898824)) (node (lf 12148170917) (lf 109961632284700) (lf 12148170917) (lf 12148170917)) (node (lf 9224371956933029609626) (lf 1117010368754810966) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050845) (lf 115455096930384) (lf 17249050845) (lf 17249050845))) (node (node (lf 12550643867) (lf 117661167542358) (lf 1062947375842721842) (lf 12550643867)) (node (lf 138001260109995) (lf 12482773050) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 122604673859592) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 7969795155348894924808) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 1062926485121794060) (lf 2483134469)) (node (lf 1400995) (lf 85764859985944) (lf 1400995) (lf 1400995)) (node (lf 130305886871693) (lf 123158724870188) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211047) (lf 105014366961700) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 10939924496) (lf 7453250307880231714852) (lf 1155085)) (node (lf 131403384971407) (lf 131954818023448) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 981894682144096310) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 105015709139000) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 828753596270444582) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 981896879422521372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766861) (lf 981902380201885782) (lf 139103053766861) (lf 139103053766861)) (node (lf 974943) (lf 990910678095855704) (lf 974943) (lf 974943))) (node (node (lf 10478164982626875817996) (lf 136353133650040) (lf 891813886658396216) (lf 10478164982626875817996)) (node (lf 516151) (lf 1671368) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1004393985764278284) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 1062924286098538504) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 6789149498030877360148) (lf 4764803079)) (node (lf 56628003266567) (lf 1671192) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405532717199) (lf 1008926169741606956) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 860288695038050342) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918820095555379338) (lf 13423108120) (lf 828752496758816804) (lf 918820095555379338)) (node (lf 63225610002451) (lf 1008926169741606936) (lf 63225610002451) (lf 63225610002451)) (node (lf 5973401625) (lf 113263388508224) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 12818448452) (lf 2056315) (lf 2056315))) (node (node (lf 98966516703364) (lf 878300895061114926) (lf 828755794488393770) (lf 98966516703364)) (node (lf 9076653868811560468630) (lf 12214255660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 9298122896727891165262) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 630578719186059272) (lf 2105473) (lf 2105473))) (node (node (lf 14832345237) (lf 1117015865977405536) (lf 8117540271112959230008) (lf 14832345237)) (node (lf 1728707) (lf 119860592590926) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 1004423672578670604) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162407) (lf 738667310071709708) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3195245) (lf 945837291111743508) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 131948911886360) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 927851486078681134) (lf 6107619411) (lf 6107619411)) (node (lf 1990867) (lf 1062954526560845862) (lf 1990867) (lf 1990867))) (node (node (lf 11745222791) (lf 878304192388087836) (lf 7969885242734605287460) (lf 11745222791)) (node (lf 8929061901273753084066) (lf 131951865233436) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136354476007624) (lf 1135043453861691456) (lf 136354476007624) (lf 136354476007624)) (node (lf 16846119099) (lf 108858027147334) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945329673) (lf 927848737836482614) (lf 1062942977796210730) (lf 48929945329673)) (node (lf 136901614297269) (lf 13423247412) (lf 136901614297269) (lf 136901614297269)) (node (lf 1153045214564942040) (lf 12818571332) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952545) (lf 738665111048454152) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564833) (lf 13691387920) (lf 129749620490308) (lf 1564833)) (node (lf 8486430125394151096454) (lf 136355548954736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 105013293121556) (lf 15906726091) (lf 15906726091)) (node (lf 3473719) (lf 765688907030675468) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p35563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aec993533f803a1674129533d8b4a009495b533b8ab21dcc2b9533988da3152999c77309d214cc0a4932725764cca99bcbad14ba0da45c8449387be124a99ac53321e94cce10d819503794cc60d480f304294c663b5855d21e211fc42a8857115e229c42f884d26324b7a997c1950aba43c423f885510ae22bc45387bf109a06f498cc1e7096d1f1640d87c4a1eb08a498c50f183321bb423f8506a0ab4154878904f094243d22bbc5590aed4cb627584e709ba2b62995c64b0c9216ca994c863112f226444b53278ab208742998572a64b4c9452d836b14ad4c961ba836d171d4c8e46e8375124d4c86035931f8096023a98ec2b30525124e345849297372e6c5354493827a124a98dc777254e4c0c2d953198ab21dcc2b992af0d494c5e1ee860b0b654c560278098a6270134035808e97372eec1b48b9aa62304cc24a530f803a0094047530da6064c1a985c021011d4c262b2856109f14c1e0358276a60b158c2b2848ea607176c2eb875c85cf08e4173505987be04cc2495055a606415424f9058a60712ac2519118a54f1ddc953530187be124a97fc5c504a54bf62e6805f0bd64bee04292f990f21e7642e879ca5ef012c04a52f586ba05bc04a52f38c1602ec14b52f18ec21c2212bc23b0b8e0c7c12b52ef8b7217aa976c6570ca616ca7e8c23701420a1a2c3c77f0b0d32565188b2b018230da645c4e509c634aa641cc83030a05fc7e54c83a03205f47e84a958fce1e82548cf8f20c605fc8b34a83952a2a0c5488c8306ea322a548c36906da3252541ca9515222a0c1b58a84a5d71d343a186dca5d30f0c33e868107454b9e11b80a9050d208e42e88228f6721743d9424f80a2093a972c5c30e561a72971c72d0d3d1ed640687b4a5c316842d18700996f177465b426f8ea21d3c13782c0a5bf139c2b944678ac203e423352dd8a52299296dc6430782039c15752d98eca0f3e1dd8229079d4b5e3b383cca5ab15643b784730ae9095611d833504a94b4e1e985bd07c14a36050928c90734ae43ba875c8fef0f6c2b3856508051e5605482848f27227c3fb425580a6095222cc0f9023d07a62ac884b109e1e543c9885f107215d40f48458a5a304f424b433f877e0cfa967c03b07c20204966c799103d48ce1dd9232a59700ec1f052c987b601c4081840284eb08f403b82bb04e94b1e1a18cb6a58b02c421952c38aca18ec018819b04294b0640787f1915e1fc295fc1ff0422047a95ec5590aea06ec95dc8610f83229c3e052b98de21bbc2d940e38c06196a06fc0df002e038a95bc23d04e94ad60588434996f08f465b52b3832e142292ec56702064972958c0b1086d4abe40b886790d2219a956c05104a54aae027812f00614aa61e186fd254f19243ae52a58ac60f0c37f875ca5471a2c09e8300a50f1654943861ea54316ec125529f8ba601941f5529da47e4a6e04192998faa1e664508798a52f0464047529382624a4a94ac1af0a021c0c2a95293809e076c0aa529191021f5a947c18b109622bc3db528d806a042c062528b8f062072944c595250f21f444f886ca50b08cc01f82a104994a0e024811901b94a062fa829f0c3549fe06d81c503a20852440c893110149ee083865d0591045e0eb811701b549de2cf85990529496693d85c721c646d402385b5247e49dc2e390e3236a011c11985c323c616d42cf85991d923b2c150829d2032459c14a8297056a0e4c8c6824b060e0c3483a804f03b6496293bc5c721c646d402383d30b6a0f842e390e30b86478c93b91b5008e16d43c6c8230f1a49f63ed923ea4f71f6c3c688230b8e438c8da804707a616d41f052798d8205cc1ad48319062227c40e5277853a0a848b380af203149d60db80c8a4e7007c00b8092a4e320c444f87d28493010411b829b0b820922937c6c102e6134a936c21d03ee15cc3e388af10bd49ae3ec87b1910e1ec2934c831113e1e8244dc7bb10d2226a0afc6f30a3905660af801902b1026605780da812f026400a8096a4c715842c3462187ba498a30ec6210b161872933c12f02a949962f9861ea4c7182c05d8434a4c3163c2f5525f815e0acc14a525982aa009c097811b01b504be097812d04291f7e92c87dea4bb1964233524380ea00c241bc2410642490a004c009000620da3f2c56708cd1e463c887e4905b21744164827913e20c23c1c783104d001e00380010b9e099a92dc82724b3227c43a52578bea17cc85f47e7913e1f9a92ac325070d20a6414883290ef002400087fb8b9a0fa23c3c78710ed1e263c487fa90531e1c41448378be61062194c23b0652093a3f5c8370fd51f8645087e0a4a708ec12748378f1a20da3f4c7e111421fa2129c23b04a5494644f87dea49f08ec12b524d8b9e17aa925c13302b9492643287ad911a1eb231dc16d02e200c231bc63b0b3218da923c16f02d600c2922c6f30342147265bc07704ed2ac62b1841f08cd2a8640488af11451a961dd83ce8d3f1a942cd869e952b2a84558837306ce2a52558caa1196e0d945584aa186e20d8c1b78aa095bb13a427384db15b9475e8eb8499094a46ca8ebd1b5093e475a921c1310d020c02920c343070548fe1198248a47b11fc4d9523b9a0e11cc5185239809e057291bc49b094a425291ad235246e00d401c8fc6a46f48d47b5803f1ea948d601b803d00863d5a919c2290799) (ReplayFast.packedGroup 6 0x19a29f2c5eb27c71e1c3ea53e1902e219c2bb53df808203229eec75305814f6e3bf8584a7b3180414953d78ece4f5635293d38e164f464438810a79f06849d2538784524e1a9bdd37b0cd121fe3c3887e88af104c22b53cd8ef215149be53cb8fba2092924d2490aed4f261e69377031d4f1e923835ca77f086c29a93bea78b1bfc29053c38292062a9e0c6af02d212e29dfc473270d4e36352938d021d0bee37c81a305f60e8a9ded3810cd14eee3e288aaa0070a848015007a00e0a848c153b9833214229dbc06b256d4ed614a83a2a76705940c753b18ece1a929d7c5c504a14eb60d0851ea757190422b53a98bba10029d3c205023d22a640688a8a74b107c28f53a385424a149d0d2910c3d4e7e21180bca73b107c92e539b845a151c2c25399883e1ef60d586ff0a3d1cd60a481bc8cdb06243de885a8ccf19b439a8666a72f08742ba539584364e4e3b886a4a72314f42c2538f8c9e19ca9c6c7af102d4de62a49378854f1a9415387ef8fde20529c5c7730d494e26026924ea5774aec0df53878ee61a949578574a70b06540df5383816203829c0c81911214dfe3c0881ca6fb08bc2c2537b911e15da9bcc22d0b094dde3dd8816a6eb4c740495373832e4dc6371936f88fe141a9b6c575111f219c447536b8c8e0ac29b4c6e30a0d4d9e2b993658e164d8e4438860a5430594950536181ae078a9afc22d24c54d762268447083e153a9adc16503154cc6437885ea65f100c2055323816602ec3f2531d80ce01a410a531b83ee21c298cc64d08d14c3602480db25eb007c04752df8c9a19ca96bc3ed09a94b3e0269252a59714d42b952bd827a1a2c18152b3802a00840ae52a7910e1c3a950c7b9031d4a7611e931aa51b14b4997527f809e49fa936c55924d9497e3549318a1e30f1497a4b9b847a4c3245bc21d257922d61e992ce916700e494e48b18ed64b7a457c5632661229e2ad90f0914b1bc495348a1a646251a44fc23d263922669928b9a91270eec96b488d87a64b2a3cac5f90f2921a614f928c90bb156c95947fb87aa1fea42cc2332541045e0248116903708fc92f42e384720b8a122c23304890abe1e082ae850708dc1414287846e0a1a144c23705110a1611b8284883b0f5c20e45758ab215d21f3c3d507cd0fae1ea83ea86830efc1a04269846a09a2132c23504c9099e11a826684c708d413142b187820ac220cc3d70831092e119824a848f08cc123424d84660932175c23905d50ba611c82e885cb08e417243cd87760f321e5c3bb07950f261dd83c887c30f4c1f043e987aa0fa2243c3d9090d14162ad85048a13156c28444578abe115a3e5c81b0f95206640d88189007206c40147f590361fd23dec81b0f7907de43481f68f8721a43e1483b90d220ea406c86910b11ebe43487ae8f7721a43dd4013901a004a3eec80d0fb91eae40687aa8f3f20343cf478b90ba1e2a421c85d10851ea642e87a8908f2174423488b911a222a3f9c88d0fe51fbe44687ee909f22644274887914e229242bc8a710ad202e453880a8ffb229c3fe47ed914e1fb2437c8af10dd1e3e457878e90ab22bc42a484b915e212a404c8af1011201e44388069083224c4204835912620d23d2c8930f4920fe450883e900b2284402486d913e21b23c0c89f0f011d064598740915b22dc3a0487391621d02438c8b50e8121be45687408b2b21bc2ca486d90da16523e8c8730b291f3e438859483ef1f3c0fb47cd8f9a07da3e5c7d103ed1f1e3e581f68f1f1f1c0fb40138f1e004a3c5c78b00251e163c280128f031e040095359889a10da1c7c3bd071d0e461de83908a17156c28545078ab6141a25bc55d096d12d62ae84b48973157425c441787ae105a20dc3d7083510561eb84148ae715642b9456f8ab215ba2b8c5590ae148de2549236a69308fc9a453478ac64d1a99dc2292675057e2b1815e8b0f15842c35307847a4c1a98bc23f262d4c461ef9310a58f1774963424f8476093a96ac22725a94d5e3b99232a5cf17e4973426f81fe09ba962c3dd25894b4634592d0a5630f7495852858b7e4a1295ac3dd25694a7e1ea929ea48b150c922432980a60ca2160c3c70581094611d825088d7159c2354291847e0a4214ac23f05290a4e11f82928a33158c28c443987ba10e2219c3dd086510c61ee843088cb159c23244638ace118a234c56708d10d661e2835886bb0f141ae435f878a0d7a247c3df091d0e8e1e183a284ef08f413b4273847a09ca13cc23d04f10a5e11f829685fb090417e430184820c0224bc3df092d12461ef849084e308f4138440187b6100226bc56509ad13562b284d489a715942694357878a0d5a1adc3c506b50c16120830485ff090417f430384820c0a14cc23f0531100e1ed840287ff0f6c1ff43fb87b60fea1fec3db07f910d61ee8434886f0f7421b449587be1252267c565099d13462b284d08b0715842c14ab18c9a2ac2290c5630a4114762b1851c8a37158c28d451f8ac6147a2c0c5610b0115fe2b0857e8b0b15842c2534587b64d129aac5c525594c161ef9304a5e708fc97953538b8e0952937c56524dd4a8e12092a2a4f30f1493c535183be05629a7c18b269b218c3dcc8990f714d2e33190de84eb177413a47c98f9207da428c86910a14d2615a80b305294d1e0d4815ea68b01dc2ee8402a68703fc07d8030a683)) (q (ReplayFast.packedGroup 6 0x39fc3ad874b24f639543398e3f081654163318d08aa07168413c54ff8fb6208c446527b8b9a017c01c927b1df253fca80c7d30fb61f543c1879d0f0e1fec04185e908e23b7aa7fc3c310b248fc183830d1bfe0eb415081db1b9149ee4468e1d8072173402f83c7104a207c3cf87871bcb020c93d85e884930f0c42c8249060e0c346f294d31c3953f61e183c729f7182c05d8298a9f3165c13954f7a7c617a2a78c5f510d9539e1e28898a9b717e420c54d98b764f9442c54c3a53248fa4f6c9ed06d627ba423c8470fb552ae33c886ca4c31e2c3ed4e7f878a0f1c73dc5dd00ee09e273bc5a1003e09e26f7c5ff256132061e382c498df32046f7833318dd39ce03680949cdf1f4c3ed87d7104e1ea44408419018a11c430d4e678b82398e023824d1cbf1f6c72dc82307c1388e9ff81bc9b7b028c3ed87a901910f9e2e683e69903320473b84ab1cc5320664085c31cc639fc6de87db10465364711804325a5396603684009903396c6de87d50f0e3964a6c8e231cc617042518e6f0cfe1cb434d8e7b0d8a52dc73384bb2602008464094ab080217242f54d8d815217e420d4c81a9b2388c73d85c1008632046c64e5b9ce612a47314e5998de0c9c72f8e63095639dca6d837529ce53647118dbd0fa61f543c987871cf639642dd92609cb3536c6378307064e0c7472f8e5b06d20b9a6decdbd29b2388c0218c6f060e53c41264dbda9b2388c1e194c31cb20a7414d8e7f1b7a53d639794f383c20ecaa78c5bb1cf553be0f083c329db1cb41d954db96c631bca6d83331bdd536ea6c8e232986396414d8dbd078e537463783271b1a536c72f54c3a9b2388ca6494d5298553ae1e183b2a9d319fc34d54e7824a048c7378e5b29cb0f0c1e294e3827a1a2c18254e1848a533ea6780c4a9bf171c12954dd82320b12a64c3c3078e5322a6dc17d14b553661988c6e984b30cc1b48c24a9af1d6c3a583c7058e4d5433954d587860f1c9ec54d383b60eb2a68c0a10191533e3d287d6a99b1b641c1523983ba48e2a65c3c3075d53260578290a98f1b141c154c58b9a017c1f554b78b9a4bbaa57c4bb20b152b6099815aa957101497785cd1ccd31be63794ab1cb531bea078e23078a52b46374c81878e52da637c3c5078e52bc63783c31902503c7118c0b04fa396414982910c0202bca61ce7f054236f2a60c3c30c3e52fe0648703035e0ec2a5ec3c3078a0bfc17e859b2977006492754af878a0e04a5754b98e560ebaa5bc7db0faa1e743c3808924f617baa57d4af2966397aa5ac67f262152ce52a836916f952c61e28380a95f52ac72d83c5295e388ca56c309295952bea558e5b078a4d4c6f7830b295b0e0472f54ab87860f14a54c68105fd529e1e283c7294b01ac138548d89ca5232a51c3bd0dca21baa50c771271b08949c6549f891a135a9f5c68927d50bd6372870a827f0bd433f813ea93b1dfc9be549b845e161aa4cc2030a4102d605a80ab088d525e04292990495490e10a8137248552561f1840aa92706ac37f851ca89b1d94a26549181e603d401854098ef25022a47c22f24c54ff6113846f27f90d063578169068152360b286a9096d29e62368a78a917491c01882ef06b54aae057823f255552267d7817f20f5521e697846d1a292cd62368b34a90b08740cb852925774aec2b94c8b957a322c68d4c6389ce2b02587cb0b18c614a45874b0b8a4e14d458554838c2a1c3aa40c17309ad29462938a50a8ff088c0c7547da8f6347c2768ab8a8f713842718ac0a8f31aa43664137827604dc10a547784421d9c1b783cca8eb0f0c0cf8214a8170404326940aa8e70684212851ea8e314c427490f4a8370a54328941aa8df19640818468a73f067407e939ea89305a4a24546d83a604ba9c5c27d0dda06649c5839128d7202c4085469815e519aa17d42f07c11fbe3f782a4a8cf180414a42afa5820abaa32c22927154ee637693b8a8c728e46a884731aa9518634086a0a7eb21bc9fa47cd8f9a043a3e3c04901b5061e3e387b9030d5166a2c81a505f9517e2e1869ca8bb01741345459a546516417f545b8dc61c2aa2cc6890a39515e0b58356a89f14c4111944ea8ab1714319545382620bf2a28c17309a9513e274944d8ae64d8c38448ad867e200c456544b87be0f7428d54498d5e0cfaa23c41f288551160d28214a8871d0c3a3851f288308143f253bba77606faa1fc7b90f8d22a6371885d11521c2aa1ed3bb0e1150ee02780daa873065c2835437840a147aa1ac04107c20314a19c7ab104950c69bf83e0a85f17aca16c787103d505e3bb9416a85713a499d5429845a4f6aa13c12f02b55096025931d0061508e98e808ea8434d8c2b9541f8f72507640983cca837182c3f253a58de64e929f9c21d09d205249f99326a8331f040df54178c9a50563168672a827012c0ad54118b3216a4350540f8b8e094293bd25304a2005c93b540d909e218aa05c3f108d150262a28584a80f05240dd540590ae2182a01c22d0a8e4f6aa00c6a5037e4ffe3e18816a7fb03a408753798ef24de2961c0d32585066e0cd819d00614fee0b1818ea7f319fc82c53f7842a0d3c16047cd8f5a1f329fac8890cd14fce9a68190a7cf190c073885f10ca1fc43d6888b25b64f9c08753f18c3e1eac44253ef8ece4e329f6c6b90eb94fae342875ca7d3191c15753e7853e) (q (ReplayFast.packedGroup 6 0x42643b8c6f1a2636946c2810918de368443b8c7f0b7631bca8a88590fa61f6c3ea87830f3a208c3c38da707c254226d3c87718fe16ec6378e7f1b2253e47694da598de042443b8c7f0b763a9c72a830710b21f6c72d8ede9b43542c7594d918b9a017c2f4808308e20fa26c2c60f1b093626948861a9b0b1d6c3a586732a5d35fe2e68cc98cc617a216fc0c90a5e4992124c08325f217a2084cc6f05be04241248cc918de39dc43b829b1c7d092643b82df021231bc73b812918fe16ec12494f88253372414d8e8882130b7c6c4887718fe16ec1198c6f1cfe0ee46c2807b247e1f4c3ed87d50f061e74411878729f235fc7698dc92a6a0f542e695192a4e0fac04185eb043e05943c08109025204ac429c7cb10a652326c2c2df1b1221dc63f85bb18de0f0c1e283c71b0a09346d0830704e209cca538cc9003e16846ce829907c2364441288210bea02843d58881298136166c4887718fe16ec3ed882307c2542463742df9b1231bc16f8d852a1231fc6378e7f1da6173443b85bb00be540491f4d8585be362443b8c7f0b7636143c694f89b0b0b7c6c4887718fe16ec63783c31b4a0934183830d294e534c6c24da590ee31fc2dd8e5e9b4321dc63f85bb18de0934a8a8e6285bf31bca538d891c5631bc73b887718fe16ec16f8e7f07c2207441382491b42364414e8db3087e36946d380a90bf2114420c4249904a1f746378e771b1221dc63f85bb1cfe387442c8e8d2a2a0a741244e2b98de39dc43b8c7f05be39fc7698e89053a3be421f95151dae3b7c42c80a90bf21144a9b87d29b1321dc6378d13808e547a664d4a71b0531fe63794a718de39fc784887705be1d441e1875b04221d2c0ff8207078e36c401c8e2b2a4a36247a98441087e545477985850a3e11ac78c8f2b081653e42288c7f1a2233446648d13104a08a43ee938b0499362643b8c6f1b120a74a984d899b62549477994f9104222046c483c70c3619741634e2baa4a3784715887718de0a6ca98ce771d35549643b82432a0538ae7158f5310ee36c401c95252a2a0932a92c7db10463bcca7cc87700720f82715c60f29f136262fa85f31d3653f478c4877aa623622414c451001220a443b4d89aa4a38ac6c48e30aa7317342f4487f8b6e173433185e910fe186aa9bc827083154d66ce805f1da538ae71595311c6154ce4148418a9f31d6c3a583c7257e19cc1664e2b98de38aca7c8e509c5738aca98d4f918dd38ae1e38c6f078a09cc2e485b907c2207c3c3952f0cba17943628e2aaa5f0f1c163552d8cfe4c02a95c33302b53626023803b1b1154a60ed80e0aa4f02840518e8929fa3b5a16fcc6f29f20b7aa91c03b104a207c3cf8787010a0db4977550f86da0dd460e54f9878a0f1ca7c950eaa3b168431c550f878a0f1c138801504a539de1e183c5078e0a4c73b829085bf0b7ca81d5030b7616e471855039de6170472842df98de0b7ca538e7f1e1208441e283c704e209cc00f85a1058e4c6421a8f2b08163c64713c4511a010b7e6378e272a1e0b7ca8a951d18de1b141e283c704e61724a9183c718de0f1413985970d2a540aa91c04704961f543c392eeaa0731bc73f8ed30b9a540c3ea87870bd2197431b5503878a0f1c12580391b3a18e40359502aa3b31bc713950f05be5454a8e887b0fba092c0238043066637faa8ecc6f1cfe547476985cd2a4617a2a92d4a718dd548e63782df0cba1caca90c5c30d3616a4318551f80725422a8ecc6f1c4e011c16f95151b29546e0b294792957226c0c54e279c4e38c271cc40b09f538d62e187290d3538ae1e28899070a38b2713ce7f1c6a39441e283c7294e362413882732a16007c01085a10b4638ac1e183c70532389c11c805f0b9a0f4c446881d0f060fa41f5844f095e10d49808e391c8a17e4a5554b38a1a123a5bdd4b316f55436023950d0495546602f8084aa2f010c0be9496aa1f543c16f469d8b521a72a8ac3072a1d544e00a802102b5544639586a2aa1f0f0ca5c550d8faa1e1ca5b550b87860f141e3950b04e153fe0238d959cbe092a16fc3c3078a0f1c16f8d9529fe542e01083050b4609caa7fc3c5078e09c2741c05f02fa02126cac3c5078e3a847158eb304e2542c2d0804707860f1c00f806b0532365474194ff053a48faa85c3c5078e09ca72ac3c3078a0f1c655c2ff05fa168c010827885c30f0c1e294a91d410b7e1e183c5078e08e41708ef31ca23d4c1e994a71b620b7c6f0888d103a20943ee9285195609c4139801f0b42172414c886d0bea3a6a16fce7f1e12017c02383c5078e395478c827307860f1c2d085c905be3a6c05782989cab39fc3ad8211078a0f1c13985a108d24ad2701c0a101890b8670182e11caa5426a538d9c9cab3954731d4a71b65395672a80471cc6541e3c18f0b903a0f82731ce7f078a0f1c1388273294e015c00f85a11b42369421a844f0ff5395602383d31e1608e420985f31caa398c65587d124f71f7491f4f0b9cfe0f141e385c90b9a09e40358da09cab1d441e1875b078a0f1c72a85a10c1a09e400f829099570f0c1e282db05ae32aa72ac3c3078e0a741498e3fa94e3642170ce03294e362216fc5f507a608e41e183c501520f8440e886d0f020b8416f8caa9c0739fc1e18e3f1da638d4785804707c220943ee8859247e0c1c18682a11c06534c6e64e3f80f6) (ReplayFast.packedGroup 6 0x180431947a5aa3e3c4478b849f1db50b7e41a87a505bd553e70a951f1c1a127c700554d8b7654d601f824c85bf220416f4f4b8d0204c4190830285bf028c2f9887708360b7c15093531c8d0b7e05182de9b6317046d84f398d02384a77bc5610aca346c2368d1c9c373bdca8f8f390ac2158ca9a849f1c363d2ca7cc72d29f14b1621e92c4aa9701942e983e8aa934d3c2b955478b320a5aaa2c06d0fed54762cb951c8a9b15842b1872908821532aa1c5630ace550605d860b087154fe3408302aa7b1cb42a7553b8e06153a077c01f01b503ae07580ef0f0154069e8870695c315942b1950095bf0e4c1d64a4b949654ec56f853515c154ee294852f15cd54de34086a2a7d303c49f45233880a5302157c773246603c432382aeaa6b128ca8f8f38911f1dbc23992d50cd7223c3355525a7a21c226f1cde31bb65494a98c49b2a2a375aa97c407012954966f18ddb095236da926c4e51951378e9268de2aa2b15942b19514aa3f19fc982551582661242a85c6c509f1542636c84f8aa030f7c96854f983be153aa7ac5c529e70c8c12854ef809a4bfa926d4ef0b720f8440f8787249a1b149844dcf9b9e4d146df54ef808e01146dd8db704ab171412a54ed8bfe10c2a6ec5610ac61cbc2a654c180da0ff2926c5b90aca159ca5b8dcf268a49346df53d58eca1c3a9d4c7670dc64f52994c07727512cd62ac853111624ca43664a51966a2cb2525ca4b14a22932a5ec77b0db952e6a1685e8a91b04dc98053a783f24e9aa40c77d26f94fbe1c48296915b0194133464584ce09a432286ab115921de0518876a7170a6c7cd4e6f814617cc737527d8f5249f2992c7530ce54a461508ee8a5134a2430d524b8de614627e8c6010c713d4e15994669e9b17a432e86349e9316ec91f4f2b8bfe10d278cc5a1256d3bce30584369dd316dc6bf93e3247d3b4e2a685551d9b06842904eaf89fe1ad427b4e778be6186e331861a9c2f173c02e82669c270e4c1814dfd814617cc20c4df78b9a017c1f44ddd8bea0a7c7e84dd5868609da6e6c5cf28b937162e685ea9b8312bc36284fa9b731b04a404db587f6100c03684109b63011c1264da786660f0c0ef8ef29b3b1704583c04704952ac61e194f485330f0c19394b8850336e463f82811d4237246ff8043061a048c14c8ee9160e2ac43e9950304952ac60848211078e49443c982e70b1e19d433c82691dca015c02e80651b3a3b4c0248119080a12ec165848f26020ff45588db09b071e4c3e94b079dd231fc75081090672369c75a42999b9237fc1e184a71e323bba140cdb918fe042402385c1160e37146da830d02460a046e08ddd1b8e0ce412587d324a21e4c173858f0cea19e41348dd500ae01740328d831b9a0a642548dd885330f0c1e384050976100498085a1004e0a626eec4ab095237746d48dd89be70c9c34f4dd18f1e203a140c123061a170402384a3095612a46ea8ddd1bb219fc1408dc71b530c9c20ec6d925c50a06084833904961f4c9288793104e0b9c17185910b1e0994134828100ae01740328d831b9a101425d83fd091e113c280850d083a3742583c3c3160e37dc2558f191d5d2c1e6f98b071b5212ac70b4da99be62c1ca778f489837086c3b69400960f306c6d48e1303c22c1c6fe83271ced2c1e1848b069b53170402384a51c1e369c6fe83091b52092a6d3c3c51b4d306e2e08047078a0c3425584a904961f543c38b0703c23cfc60d8da7864e533260dcda71d992c1e08485c1008e092c3eb888107860f141d683b30e060c9c396872b1d9a3d3419c829d0bea186460d8c1d160e19841c58e97843650026f9d4c9078637cc2558e971e330784a764f098e563aca73bc3c31ced3bce39683b09dbf1ca476bc5c30d453b160bf80849d67170c21f85ff0c713a9e36c86a09d1b1b6434f4e7f90322272731c76d1c8b1b34715c89d10320f326f5c76d079936e67188deb1b71387619983b09bd738ac1e18e451bd612ac70e4e458786076c1d94e2b9c8a0ccc7154e55809e393609981569c8b398c72283c31caa393473bc1e1075939562558deb009e3952731c49f0e5a393272fc5991cb716a434d4e5583b6492a71fc3330d3d38ae6f584ab29de39326f7c22527dd37963c8882498ff31fc6f2831d1bdd3876a798e4c9bdf53941e183c528a6391471884a31bd5379618c94bc990349441334c7f8486540c63f8c809bc300646d8c02701b936962fa861a9a27007c06e4c7f9a2631fc70b8def1b4a31fc6f08109008e041c187824b0fb61e746f28db09bdf31fc76783c3078a1a0418b82fe9b6304646d84da59a2637246ff8c81020e0b446d2804302120b8418b8eb504961f6c3ce8de5023236726f2c05d02fa01fa689c3c50786344a6d9c59b0b5218e263fc3c3078a31fc689c31b28a531fe63f804707860f14689868105fe0c1c18b88591bfa36a63ea87871b4f04242e783c5264a4bba689cc7f1b4e539468984a31ba9344e023810910b253941e183c509461a0417f83171d8a344c6d4805d2a2d344e3ea87870212173c68985e89b4f0f0c1e28307295131fe1688c7f1b4b0c1c1704c7f85a231fc1704da1887e37ba63fcc7f10b2010c6c2c31b1bfd31fe6e48c7f1b3a0f1ca6e4d138cba0f1c08c82ca98ff1f543c387db0f3a04242e783c700ba00e46f24c6f854248fa43bc5030835)))) (q (q (ReplayFast.packedGroup 6 0x3b9c7328e2106ba3adc41b8ea30cf204ac19c82e70ff21e243f087d904d200041254e21865a4c245c48e211dd93a7602e94969c4315842b28e21249a2a32710c4e109da2a2a6facdb72a2a382c77385670aca4d147058df502ba372c2b185671b423b6c75b8ed51c4211047788ee30a0611445ef4e219daa158c6d08edb1c36537477885031c424c247764e218aca158c36484b11ad5382e70d8df98b7653fa6face1b0b7636dc0ae8de329fe158c6d0832d1db6159c2b293451daa3b8c2288b829bdb04649904db79616057470d8db71bda16ec7058e211c02011c1f088250fba37e46fa824a9c0f01ac02492969bf3386c9248b0b1bda16ec700804707c2207c3c386c50bd537d67008df508823854703867f1bf137d62dd8e01008e0f8440f8787104a1f742e192491bea19d4977824b0d8a381e18392e49beb158c6d08e0707ae16ec1199249103a207c43687870bf237d42dd92490c023d32749c5630ace02c421c4e0b961637b470d8e010b76492402383e1103e1e1c6648e0a9d2301446ba4b2f911a50b466448b782ba1d643a485610aca158c2b38d1f165e343c68c8d1b0ed6065c45b86731ded38a63c1929e9bc7378c6e54d93846e16dca784265867209926c3c1db076d2c2e9a98b0a9afb507c0c54d758646494a585c15d1b6e059e02894de82bb158c2b3816702ba2c2c2ff8439002e35d46be8d870ac6159c2ff8439003e026c00b8e1b1d260b7c41287ab1b26030c0d785630ace17fc21c8e05804e005c0ab4d93820e4bfc7024d9188de315a6c3cd87021609547214d878ace386c2b28d8704aa390c71983e1103a209440f87830f3e1e1c6c880831c6e01749a28e249aeb4bfc6f64b0b82ce386c5858d931c52550c6fa85b71c0201046ba4e299b26553a6fcc49f1c19364e585815d02ce4d4c70d8d931c9e38cca8a849f1c8d364eaa18e291c6601042db8d7587c217d414f80a100825542630d42d25dd316ea1683e09617057471093531cad05760b38e1b02ba2c2c2dd95431b2600fc91f87db104653e2585cd7502ce550c0ae8d931c3616ec11985f5161649246308e0d1c16386c3ac87490ce6316a6f8c05d116531865858d7502ce386c1ee85650ac64b446fc8e01249200fc2dd83d307c217d4119881d104a1f9c43687dd1bba0b6c9424c5b87b215942b186632512316c2428c60961735d40b3954302ba364c01f8e1b0b762c2c0d78df0961735d40b3954302ba364c01f8e1b0b762c2c6f8d4d10f521f6c6374b0b82ce05746ba85f50142550c6c9803f1c3616ec585953b2ab12c2e2fa95431b2616ec6f8861b0c3e2c2c7944df1807e16ec44287dd18dd2c2e2b085630a5e2c2c62f4d7582ce550c0ae8df52a86364c74e8e1b2aae384474c8df10eb21d243398e910cc635d430e88850fba5566942927b860e05626bac5610ac614bc29a8d749be300fc2dd85630ace37c43ed87d70f522204064809b087217c4aa1927aaaaf00fc2dd95430ac6159c0d7923f0fb61f5c3d488810192026c21c85f124f7186c7484df1807e16ec6374d9385420a6c74e415d807e386c2dd81672a86158c2b385ff0872005c04d801f24f60a6c6fa8e8b1d220f8441287ab02ba06bc06181070216023c6c9415d9c3616ecaa18e8b07c220943ee85630ace17fc21c8027002e37c40ae527b807e386c2dd927b104a0f84aab8ee2a4f700fc70d85bb24f5555e2b181670ace17fc21c80270136005c70d8e012aae1ea43ed954d060e056aaabcf11007e16ec062955729ee48faaabc5610ace11c42398c52aaab1144aa555518ac2158caa8553b8ac2158c3ed87d70f5254eaaa9c32502b1554641288210f5654ee44080c90c3e06bca9d54f987c23bf216fc5b907c1059e0b38e1105bd4c16355886e9c2315842b194f89c0b023c6c54df1860e21626c3c5bb0b724d4c7194d7d8066010497f8e328f9f180414b46458b9e17342fbce25268a38da241cb6305d708a43b983cd255e4cea0b3ce1b1c0e492405181671c0216e402083e1103a1e0c3c988271c1611441f4954b0832003402b8df10b2217c42fc8df50566227c1388389066e0bac1c98df882cf380416f8e0702ce159c2b28e05268a37c411a80a307ae386c92485b900820f8441185f71c4217cc3e78675260a120c70645f7808216e41f0881f0f0e20943d585670aca49242b085630bd617a4394854f035e030c705847308e2042c6ac8d8709ba3cf470841679c0a380470d87490eaa059c6c38f3d00da1fdc2cb85a30e5a1a6c35183270db9059e02085b90ace159470293451be208d405183d7249235f42ab805d07c2207440f951f24a2209c3c087871c1a09a420d8167025617ac2f495230bee1da432252498aca159c2e785cd1be24d1470252338ac2159427b4f3d8aca159c919411188de03a4113924902213c462b285670b9e1734782ce65268a3b52749c2551c6535262b285671cea4d147824c498096311e03580948f4b39e49a28f0685bf02fc70d954f05be1114a8f8f350f4a15942b18c4908fe311a3d2d3531c9e0a8414d8f511d32170caa942df8f4a028ca8f8f112aa216e4020849f07c2209441087ab05be3cf42e18d4901924d4c723829b1d26554e3958fd09a9315842b1852d0a663522aa8d51f0ac2158c77385031a9214c46a6872b1dfa31249a982a11c653c4605f8444906b) (ReplayFast.packedGroup 6 0x2c540a6814915092c56521814b162935c623f852d21292b7656e8ae515ba137c6b84e818ca216ca73ac539083e511c2c281f903fa147c3a787e49cc308743b994009b1f02bc14b4d7f8ac6511269cc22b01ae116268ec49d095235fa2b8c4db114e50142b848b784364e1243fc76b28f1140e2288d38881b21fc2fb83d50c8a10342dc841d02ba2c2c6db85032a2a347445b8ddb1c963d1c7998ead0466011c33c8d8f10da3c2a6c7c5f10be63a4c78a48b7883a36dc0ae840d2a6210746db951510fe17dc281840d07c6101c58585f71cc216e402383e1103e1e1ca5b86c51b6e12946c784dd03ba22da730c49b1c8d363e24d84a51e6934762fb83e310fe103420e8b0b0a0636dc59788370686545420387550e921b742dc8d1d1c963d1c0238f251b1e4b4a68ec7590e9215842b285670ce634743648d1f1a56521c2588f209a3b1d643a486730aca3b1c7688ec30962198c68e4ded862e0c026e7c46d187136fe44b86cc9aff547c773440d883a21fc77685f702ba2c2c6db8dcb1c66545477384b10b763bb42fb8b2f07c615842b28e071b3e103401c8d1b09d2139c97e487f9bda21fc77e841d0a0521fe6f68ee31bda373c71985f71b7e05746db8dcb194a3adc6bf88291db6550c7498e8b0be20a7443f4d7f8b7635fc43d87dd1dd2216414e83091d1639d47514dbf9bda373c71985bb0bee35fc43d87dd165e010c72e88591d6e0c3436c8dbf1d45370eaa1829d1b85373e6e785f69bdb39846f6841d02ba36dc708849f1bbd39d61c98f4a9ce3171c19882509cdb170c3008ea49cd72bdc2368afc9cc337b4a8f8e611bad399636c8da29cc310740ae4e5d861e092a712c5c325ca1cac2d486329bdb17dc59783e32466381c2054dbf862e49026d1c327070d363e40f87871afd2cbe2fb83d50c8a083c3aa8da31cea10740ae8b0b1b6e36fc7129515046616ec7388ded194a0d7441b8e5d0cf239946c7850304963a043e98b2f10d937b61078755194a39841ae830929b9368e732841d1b6e126c7a64d8f808a011c5858e24883b37b4a8f8d8f060e0c3c20e8ee71d6e12746528eec883b547c25484ab09463ccc79a841d1d8d363ea8f8ded0bee39ac6c78ee7093a368c7764d8faa3e010c2dd85610aca12a42518f332a12363a735d51f1bda16ec2fb85610aca39ac25484a31e66542ca864e6baa3e37b402185bb0c8a083c3aa8e651dce128424e8ef11dda329412587d50f0e3a0c3628e6d06b617a477186810cc639aa741c7d50f0e16ec32285ea9cdb01ac32285e91dc609dc33185a31cd738d477e4ded9bda17dca8f8ee71c8e16e402284a90b8e3ccc7348dd51b1f3b1c6c78daa9cd3171ca794ded8bee128c24e8e331dda373e9448da387c615842b2840b09ed0cae2e3832b1d4d363e984817d0d8a4bf26a4c82d0fb51fde01b8e828bef1fdc2fb8d49161517de2b285670bed2cbe2f885f31d2639aa3fbcd490b761fdc6c786450aca159c6d193451daa140c7868b2f1e01368e3fb8d8f0c8a39942818e81165e39b26a4c5650ace547c78184a31e09305e53384db14c51fde6a48f010fee37b46e747f79a9239a49448e371e221d643a4815d27de368c78686730542305c186830f0fee493475d4da3a7de368c2d185972a214fbe0ae803d1a924a2471b85bb1e2219141839297a9ee092a944c331259d37b66a48dec9e2335246d185a10b2e19743318f0d1d4b1cac3194d498ace15949a28e651e7a352475284a91b6d3a962b38565268a399479e8d492a2a126c7814df983b650ea6eac04d04a5368eaa28dd50fee2b847818da31c6e2c2c2518ed49b4737543fb95451cd237e41838da302ba36dc9498dce9bf355146fc8ed49bab5514734806b041e1d541688dd506b609da11cc793047221b417485f127dd3756aa28e69260e4edc6ea8e371d1f0cac9674093809204640494dd59baa010c18685bb055239a46f68dcf05663a3c14d80a1049a1f4c3f38793050a1644a4b4ded809239a403592969bab39a40ae8db71bda373a6d1c30d061e1fdc6ea8eba8c8b3c4432247f78aca159c94446458b9a173c6a48ca50b9a173c6d1820f0aca1d542b38ebb0fee2c2c6db864506123a949a2835d29bb20dc72e4ea59b460c1c2e685cf02ba2c2c6db8dcf0c8a0c249498ea4a92f0cdc1a18ea502460b9a6eac06b1ba94c8641088810c2d4bfe19692d183ba0562788c5cd0b9e547c781849b1e214a2675293451cb93c0e2b285671ce24d1478152498b8e0c7c9c44da3a51249243fbc7f70b9a547c78184a31e211fde2e785c90aca158c2b393450fee008478884a3092239c26c7c5650ace368c9a28d8ea513050458586452512011c78852898b12092c3ed88231e2216241f0524d86860e0275dc5650ace3aec9a28e609e9b54547384ef7809e076c04c4dcf8aca159c6e74e21a4a21e5a322c5650ace1912281cdb716160574a8a85031c8e36ec2a68e33093e393a705c0af052937d6300881a9ac3170ca884ca58db24c22281c5031b6e05746f183070ff3076c0ac47e18f3e20ba281cdb702ba386c3f08e0b1b961b14a8a85631b42153476d8ee71de2140c3fc85631b423b6c78885bb1dc6114476a85eb10f61f7412580391b3e3cf424c8eec8ff315842b18567194a358434a85311acd1f8670d85bb29fe37d46db8e1b0b76545410787551e22)) (q (ReplayFast.packedGroup 6 0xa4ab1dc1490a5a06f2b1cc7612c7157e627595f8ac73085c27581492c354f0e10b93c2ac6f11b455b563586da13b43b5963310264d5ab19c6ab1b7d580e2999602ac63194c32b875307be2574976823d06bd58be6da8406ac5b0bc4b0a562b92a625442d9560f8eca583a91cc131247158a610d83ccac4f089c2378576ac4b14c417550998436224c73f9098ac47065c3c75621828e06f610b81bd0799587e0fd85849afb08843b681631af958760a482210a6e224c0dec813102e1ee43e181bcac37058c35594aaac330dbc5c4561783f6134ab0ac35b06b205bc95b56138eca051c29a9602ac1b58341af55efabde2a042748c66ac2313d4a47560f844613a40a585312a91583610183a2966b088c59a560b829252aab04c5fb0c65581e11e824106b158163028e0aac07085c2b9886310c21ee43e081bd837a062a978d2f10ae55806a5186e511461c22740c6551d0157fe0be9052a1331d843665087a132126c84355fd803a00ac07055fb8a8e4df2afbc36f044257daafcc14b295557de0a38d7cabeb013c0ab55f389a6133c0b883feaa1f0f7c1ed84ce984b543c612495d84820f7c34585b292b7256c4ae85b2a69f0bc41ad4b0589d2088c0a4934f264d28fe5828a6f029a28faaf8c63b09a957be27584e714f957b62988c50a5e3218c4308897110e1b3439c92f09d77135475d84ceabd302cc14a52a78ec2088495395e8abd705949e455e986ea224aa4ac07b2929574e44b88872ba555b61ba956cabcf579c1ba837114dd579e5398373181d57961118b350e72513aaf1c1490381150e2a193aca95752ac36655e187260a4a2c3c4ef0b0d577e1769278abbb05cc1af542b8ad250aaa10d3b72b1a102a9ead42127a9576e0b484b6abb30524a8b528d8d5605249464b058292052c58255d78446087c50255d58ed62ffa3f0c05f298a1f8404155d38e0e1ce436655d1905a22b2ae7c7650a6215ca697c4eb1a5d57361158e929d7705b424a4799804e067475d47858f321e12ae5c51f0a3206949804e83a6ee3a0aae4c6a90971571e29d851eab8b102c2799344ab8711b49f055c180be559ca9c55bf825e05d2a1fd43f031556f609c8214ab7703e4add52a7a54e2042addc0ad01623a4cac28464ab7300e4a7b805f2535226e0c7889b0d9956de023803f204d56d60b9835cab6713c436e4c8199021f4aad8c039007e3da2ad7c0470f1947d6a5b91f4915b174c45655ad83f6498aabbd57718b9427684e830d234d560e09c95828f1b1e34a5b53bb88da2dba93ec03f24fa380a938c1972776516a0f3d271083507060e081e503850646021923e831b06440f3818c837b07b40de55abab1a01dc32c8f02ab532ad466783751a15569e0f083b6ab4b1db49e455a3976211b45db55a180e609daacfca6917720da45cc4e13863a384aacec4af02e94f2611093c8aaeb02b4aba559ba57a0d7aaccc06909ad565e5bf8a5d028e2bcaacaca6909d22fe2ac9c6151a19564629a82eaab1f06ac1d1558d80ee4ada966d2cd0111562e30a8bdaab130174ab155878b9e385c3ef85e8ab0b01d42618400ab070e541814c6389d2318aac0c4ed18c955fe14a957d802e007c04a557b8ed6088c276857681df0054077557986de2d8a53dca7d09c229eaabbc4ed09ca316262eca8118ce138c62e55758396036a0aac04f02a91fa63f48266905b1f8c416929ea7c308a49f05573815a072c0704c4398860dd46134a7186d629c2ab8c399052d55b6110956caadf052c0c5556d89da4f82947d28f097155ae5af8b7306da294aab4c1e101bd4f863b993e126ad559e97c8082a6631bb4998415583b60554ab2c02701b5032e5b78a5309c62daa063c0cb0006031aab1c03b01065586966888caabf10f495a555d985e11b4615555b904650eaaacc0af01b9555e09a8300aaa300ec02e8e171c433884041554f80920372a9dc06d07fd001e2e785e910ea21e49288823000e0f82a98d2f3088d546ea5c83e0a85f16e4a17548daa3e5232a8bc4e52a35544630193588ae314942b85291807e4a42664c5b71991543602083e0966b1d8459a461b8b6e186aa85c5b92a1954261879516a9071d8ca41544f8eca513a92fc4e124bd2e6ea538b9a91d708744754adda65a2b72a7cc1190f8d31be01f8c6e9cbb010c72e4ea58b863a92a58c32d296149962de92649cef16dc73b53738a5a4dca458c559116152de2e094b6a8030a7ca0054f780723d22a4fc6b9293d4e461169390a8e71504a3954f184364ec29d2c53f27494f3e2a093ce8f2b08dc3ca54dd82822c2a922c0f9263139f62b19244965f2cbc73e54b7808e0f82a4bc5cd0b9e453aa43c3af28a30edca22c19f074550ee2dc888ca8572f3c2378bd4a80302842fa8284a7df143421b53858a4a50aa926c42301fa1192919c06d080a4bda583c5b9160d42563609450966b139c59a433f8d560cfa7a6c53d285128ce6908a3308de34427a3c1a10a393c56116858089131bdc2444f1180ea0ff2786c20303f6078a244c1a10912150428e4f0b8c0610e2782c54109293c0e2ea83fe9d8701c410a4ebb82b6078a756c22b01ea0852753d3eb06053a4e2b380f904293a0e110818a93cf08f41ed85dd257123ae294857291d323a447585b293bb086c112822113cd21fe270887e93a7274c27189dc962b13a4299909a950b) (q (ReplayFast.packedGroup 6 0x297c0b28bd0974b065c0ca8ba497472f7c5d188a717b9175e2eb82728ccb1994b3b4adb89b62b6a9b6c76f26da19a2b7ccbad17960dac5c856f7975a2f2c1ba8a5cadb30f7c1ed96d92cf15bce26f8be8a307460c5eb50c1a1ea2fea6e7cc411b9e30fa801d0c1053a400a860cfdf053e4302b78c5bb00be4a6ab74ca5f175e0da45c94869866221a2b6bc14903795aee5ec96a7175d430e5b18a5306ea2dca434d6f12dd2347c08387532d760b1cb7a83a7055203dc08f822f04565b5c18390c310d23d5a861cb6316de294c575933316c121a686196f3217221a47ec55519f5e451c8dd955123d15bc619896f12deb0adc16356f1add25aec163865901ee5bd468f811f045e1cacb788b7127764752b7ad6e91a3e1cacb5d96f12d6f5adc87456f18ea6347cb6bc6952dad5ade80e829b22d5430e15096b69eaf5bc47ab5007a00e430c14f8fe2ade75bcc14f82a121815bceb5b8fdeade30a7c1508f74a7774eec5b4518397aa11b45e74a95a306411414d912290d321a454a9400a6f71a5416386590c1e18f49bd56e98d2a5ba29c0cbc1178e11b45e44665a70219929bdcc6326f55bbe07b811eadaf5a4cb6b54dba9b64e4ab76cbff17720dd453456a996c64f845b75637ac6e2afab52cd072d523422a6dd3812d494d1e05494da9e574d1c7954afb8a4a2bea710c05d1c415bae7f6829b22555ba668f96bb2d261d4c1c296e786260d7ab61c3db0815374626d8bd09a3f5b0c68f811302363742a10ca5f17b20dd45d74dd18ea61d6c3ac864f0c9a192c208942108160f6c34a96cd00460904b398587098608541af81931132236c49189311226246c49e822107764d5c2af80f11ba1347e39696c31a3e035c39593cd0d32110c348869507ba180c20585d52d9616cab72c5bd0b7244a2afec5bb0b7e17049064d1f8d321a441d595fd1a3e4bb416356e38bae4adab70c5d705764adab6fc5cf29b15b762648520adb7451c14e912aadb3135c27c56d786ba2262b60c8310831237eb6089a509d2237ab6ac35f07095b4e2748aa2ada31a5427f56cf91324962b66c6992d994a763ad874f0eb21d4c99e929cad9b1a4499556cb927a2514273893d12464cd447c56c996de43d45b156c79a0a342c5958ccf156a1db4b1d56c5870a0c4caee52b18ca24ac4b3655c3975a2f245e095c3178d4dee5e58bad17922f045e3876d04524deab61c695177e035c9e68c63175a2f1c99a8af2ad8326944c7933512015afe9e684fead7b342c2738d06ad770aec1634f579eb60a747ab56b99fce198c7ef56b7ad660a747f5538b8536461a7b4cf6927163e1ab5ac05d253559263029648a00f0a7480352078b6e16f490356b380ba5aca15ec2bd2cb15ace2df929aad63415c0be90e2a53700e494d824aa59b223401d92ccacfb0104899562985424e82345c68b2cf95386050829b29c14fc62e0927ca26717d414f80a127e2031285ad0b5053a44ca84ecf8f053a3dda612d15f053a4362281c6630a052936526909c94e330945388a80995b47a415090e69643339c5908aa519ca32b43b48149042e293e1b6961a94832904527509da13a58a2b57c137092129061ba8a409a3f006c01480e095732ae427584df1a3d35f60a48d7cad5b2ccc45b8cca9887310c53a56a38442086c5224cd999ae5a8c66c56ab8b7649f2631cc631a562af2ad7c5c12b5d5aa62368d00ad4f0dac1ba8a96ad4b1dc433456a388da33429bdc46d26f55a863b7937a962b052458a42a58fda0a92a03c217280d5a7e11487730aee4abca32569d8882047a332c7710cc95a6e20f8464ad334e049c95697819e0354923527d853649f2b4ac29b223d5a4e0fd820b023d5a460a48a74acf30f6c2044a4da13a088410d8a4c963b1d3c0d196790745293e58e8369149d5a3e110821b149d5a1626c9684a0eb41d4871830d23195a362a2844cad1711bc6684dd182c63742b44d2bd1b715a1e03282688e6b14dc39a52cb8ec213b496553ad8a7a4eb2b3dc76d2cf51ffe3f987fead0b57c464541c3828e070aa3cce7f28f15a0e2938b24ad0308a42bb4705910e1c12b3fc1d7046159f609e849494332864b3e8a2d06e627bab3ec36f06e227ca50ccb8914320dd44f54a258a9e110a4f6ca2513da0dd41b68a20944b28b44f98369144959a60fc8584a987530c0424d2b89d634aa7ddcfbb2cd2473a520ca4306d62902b3dc76119f558deb1b8abcacf31d6c3ac81352b7959de3b883ccaceb12ec20556738baa100ab38c3ed09f159be3408300acdb03e4232566b81ea01e284ec229043a088c5214ac1a13a4482541ca8324b12ae655c84dd158159a60be908eaccf425464556658baa0fea2c1c22f0b0551f607a816f00f11ff63fe8810991751f46454cbd82ca058c65e55f1aa1e57c2b14caad042e2c9a90dd1f92436127c90f41c3ac524ffc0e156638b7a558ab30c6030869597e05680ab042950aea1589feacbb04e41ca82fcacb701c41ff56598c0a0a52b2bc0b70429595618c83a2aca7071407056518b621252b27ca4d029a2a32b26c015003e0382695c4e91a5525760b9895d06bd592e3249649874e0a4ab1cc36d2c71591e2a4949cac8b1db4b21c3752c7559061ba9640ac47588c3db564189d65872b1fc01f07fd4cc62ac933111d533363718ccca5e31dac978526d8a52065c936563d8c0a) (ReplayFast.packedGroup 6 0x55a23ac66308e95d961598d4eaec717f42ff8518aec317fc2d9575f908220aa20bc041082e20c41f0575dae3a0f82badc66f0eb95d663bc948eaeaf02841424e73809a39ca23ac55f0ab2105423a9755907e20caba9c64d2ea31dec339574f8042055ab98c55f0ab25cc2b2dc45d2cb55d362778f14ae97198c77a5749802e023a5d2c04f17495d1e21f80b101b95d162af85590cc611d220bc55f0ab6105aba1c0b100615d0605580b10fc95cfe2af855d177e2f3c1f68bd0882b157c2ad85f308290f9e2af855d07cd5cf632e973b820e0b3a20bc0a3082d5ce60268094ae6f04cc01857358f065312b99c77f0afd5cc66848d011a0e5cbe3bf92de974b076c5d2571f8abe1564b8f572d8cf20b9ab95c5f30835548e01a8082a8bb173c02e881d2a464944a2e53238c9a4c8ca334a319462341c2378d00ae531a343498e80ae4f0f1435b875c9de702ec779572580ee17741ff57238d7a1352b90c6870d061d72b8fd4b72e3a11d2550caa107215c764208820ae3719f433d875cae330894b825479a8f20f32b8bc5c70d455c5637a83a2a6d705440a993429d9703c49b54ec99d963b2410a57138d661ac42d957118e761c1ab87c6011b1d5c3632084710cd15c2e32c92f308cd5c2635a970787da4b5c1058468ae0b1aa473155c982ca1394ae456f5a6ee59da2bbc76f0aed38ae3b583711c5621fab72c3ed28dd15de11384730aed5ae639781e2acfb00a421b567b89b21042b25c02d260102263bb8672810f132403a8400800302240008086abe7165c2cd95f31d76125401083feac9317fc21c56318bb21d72b16d3f91cf9584619383aeab8f08f416053dda7ba0d7aadac07107f949ae11286a4a417010c125926b029d480e90584a1240504fe2d785b1027e00c272dc5c31cb618caad2c67f091d254e9a182ca92a325444a98030ab37165c2d08632a94311c4a50559987f6100403887e4ab1b17f431955778e9e1d0c339553582e642549378d4f2b3510362068e1aa93f1df493153bd8ee24ef41e55261a4c2091267ec76f0eca33f2592c5330a4a2c92a39cbf117fa14bc57e4afb8a662bea92fc52524bd4fde2e096e49cab077472a537b8ed659ea9a7c6f32b8d490e35d934ea26700e442c4c6f8b7e31ba803c77d2c21150e37985429c531b04ada4d4f8bba5632621c16d293d2f7637d947297470f6c9214a7b878e4fda4dfc06d2b311a465d18691188626fc53d957d089a111c29f8c5d1e1529ee53d8747291e1a44621832714f61a544df81072842318c5ee4c5d8cb219341634bdd8e06473c8f09019236a478c2db8663008244cc8b38d09056e592a53dca7b0e8e2e8c9be853b0d224f341d5811d022a55f44e98695074e13ec26c875b0eb206b410a817317b929ee34896d0937f1d1c4df948f0d2219bc9bd49bf8d221a543a3900709fd255e62e957714f51a461938ba30d2a255c44c88a10d22022c3a98699137e56d493c926f02e65b8c1789630937f1d4cb0384070d3217546da86592c5a3a024abcba3011a38a44ab49919a9e35524abc72b064e310c3818307020e56944ab82b72c91255e4c885b7137e198c4ab861d0c2e5bf42fa93bb2171255e441888510461f744ab8c25202254d486c55a5a1d24eec8dd469197460c9c34a808b0ea65b8434888991142581c1ac82f10d325c1499582c6932346e42de89908d230cc43484e298d32094a60fc81d22c238a489549bfa02e4594b3e91b09323406c8b4967d2371255614f91648d232e8c08c872b0d221cb422646918d221cac5d1869901160464b7084d9064e1a5403d89550756193cb25865d13221c0c60f96b7184a16f44ab88211102185c2fa8ffd13770a8485c495787c252dc0208fd892ab0b1cb7a89bb137e255c4aa92ec9afb1dac2b949918c9619243a98990937f26fc8bf4c1f989e2c2453b8c291afa307a4dfd6b70cc65ae24c8d60706b20d7417881610b6623944df95a51321401e1179006ae0b1d4c44c88a12c0e0d6417892eca9c300fca704d4f9a9e13b45655703a02e459414d90de93a700640108094939b440c14e917691e727344e988f2939b5c0c47784e513995c0e27684e111d15c069a6947ea2ff400c8bf903f053644529c1c43d27055bfe56e8a94adfb5bf4150829f21755bf67ff829d1fb55b666228c4b08da3132b66c60308615ae6b5c829f0542431ab5cd6b9053a402a4ddc9bd13764bb29c5d129271641224aec95d24dd5b2e00d8023012926a623689a8ad8f01b47815647831e4ddc1e455ab8baa116ca9d54ff80d65b8a9ddc5c129fd4a369dd8b70a00f1cbc2c24d1f93720bac4c84c4382322e8a5d2c0b1087e03825d1cba31a3e21a4b49832729361d4c34a866f0c9e192c3248307020e2e94621835d11320cc4631914123c6438cb598fa898871d4c34a823d2b56175c99e9095074e4d3cb0a8c8b2c7a16cc18c925918862a568038a94974b10445d1cd1f10d2193c3a98ba3064e1a545d2822f2c8e4f34a4e853b023e5a4c07a96e306ba13645eec8992d8d2e96b688ba3875621a43a98d1f064e1a54b4984d90c9e1934b65822f279a52742c3853b023e0e9c29180e501ea5b8c1ae8af511322e8c5c78bbb14b62e7c5d9928d17692e8e5d283bb04360f2440b880d1746157c5ee81f6ad971a543a996d92d965b328bfd00322fd5bee117845897bb))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc4c989950de610ac28e964b0b6526562ad855d19e60dd456b49938ab607d439b855d0d32264c73a8ca719e657dc56b499383ea1cdc2ae8c9f19c257dc563451995b21b2c20a83b50e7e07ac39b855d0a32264c73a8b4b19c1264e56c8699082a0ed439f855b03d607d439b855d194e57e456b451995b21b2c1da855b0aae157465d8cf3132a264c29d96690a3210ac2c2867b0b6607f42ec846899771cfc20a8737076a1b2c56c8c990d9a227440c81eb079932662ad855d09b213ac2bf853b15ad2d2e3968deb0afe204c26c8dbe95f30dac84c4ad98d960ed42ad855d15b24e6c9c88d3e95b30ed42ae8af90d962b6473a83b50aba351c39e81f103d61cdc2ae8e1914c52b661da873d0ab607c40f587370aba35b470c8ad6959333846a39641158d27862ad855d169639d459e490d8cfa19fc7a348ef9c322b6223ac475115722ac37dc8190d49105620a86cb876a15742ac8be888eb1c2438385230c1e350420f8442882b0ed42ad855d082a11d42bf935f0d965ddc6b685451a7d070e1b781c28d970ed42ae8e750a761b2c56383b50e7a07c40f587370aba386459e46cb8aba351a23ac55b0aba13d46b58e751a8910561da847508291466379853b0eba131e0ff858488eb39d4bb844159a320ed61da977508ea07f493184ef076a156c5e243b588ea07f439e81f103d61cdc1da841524c64e4427785850a76387a22fcd0d19762ad459596391a1510561da84750422155c22f971b0ab21054263846307ba146425e86cb134a34a4b9146cb88ea117c1da84150a3212f426384068a370f3473f86ca8a33117c23a83b5082a131c35a86c10e9a08442ab971b01f20814bbd851d09b238d4230873f03d607d439b85590ce6102ca31807b1986394c56444c78e9a131cbbe44158422082c2ab875d082a0fb4230c5591a0d105626b851508c50ed622f841f08c60fb423a8205274a39d410885572e360ed4631869b09fe171c2e18eeb082a3d121dac45f083e118c1fb83ed07b611d410293a51cea08442ab971b04161cf40f881eb0e6e156435a92a50eba1bec1da84d30a1e110c2e1977e876b0fdc1ed8e75083e12ec28c854111de0ed42d9445f88ea082c102873d03e207ac39b85590ea61d3c23084d508be13cc2788d07157a4f3c9d28b331c3234b222fc75308ea082c23084d7091619fc1ef845f0a36135408080fd040a38d44868e75274a3b640188447009226de20584fe921b1d4c23a820b08c2135422f82050e7a07c40f58737121a4e44277934f1c3d24362ac8bd488eb156464c8de708ea0fb4232841f17a911d66f38c990ab211d477a87e488eb11d46f384ff19321d3c23a8de71df612ec22d85191d9a0f6c2ac89b70a7e3c6a477c9e111de38644864f1b8ab21cdc0f581f10e7a34b455e8e1916650ed634b83b4936f26dcb9485549df715642328ef5883e341a76cc59f0b621a6a729c36d113538ee18e92789c3f34345958ab51c3314dca1e87349bcf379c64c8e7508ea13bc278939109b21cfc0f581f50e6e56a4595960b1569379e23a8c991cea13bc2788d0a993311d42ad85591c3e11d426c855b1c76394c6928abb1c32379c1b9831d193138662ad8d250e7e07ac0fa87371c31395632a83f708d1394e23a84ff1c77156c2ac84f117e1387e2778bf09c3352ac0a48b31273634126f3c36106da49e465f44758ab6156423a8de70ea6386433f977b09a60fb40fd92631a4138663a9950f1d760fb422d864d0ab6387c74085c70b8634bc20a974b1a45379e23a855b0aae15643f284690dee0fb41fb8de70c1e19cc690857f26be34142a2855b157633545988d231a4e052433196411c32349498896169c3f156c4d04de787ba5da42bf8d2f0b8617fc21d967c9a5f3bec7a284a90936387c9888f3a932f0f742e197608def5c6c33f8de688eb11d43f2841f08d20fb4694846907ee0fb43f2842b083e0f742ab85591a5e265c2d986f71bcf19ec10684d29a5f0f7433f850d0b6615fc4db4d298ab2170c3398de71c763bac77a86631a5215fc2868abf2c2e34ba71dc5c31bce1564b988d070cc615fc7a0850d09363cda6f3cefb1e8a126c2528f3b0a1a3d3a23ac5592932379c23a841f0a1a116c2bf84071a0d379ea4c867f0ea6543c328865525ae16ca23ac5c71bce105476c84751de9105672984151e3638ec331971e9ca7209c40e8833107e5d14a5b8e529bcf170c2da8f1d1df63d1425484a5082e387c7a78e551bcd52663a994992ef54b5e3a7855925ae080c0fd9263136e107cb6e8464a5af1d4c2ac92d7132e39d44d246f78dee1d743f286b9085616cab83c7470e8a5c1abc0c1f103d615746708b3d158e53c49ff8734834b069401857239d02118c234842b04165c8c2d954998e9e116ca4c84d2aeff26942d9577d840a1174290577b89a2133c105875308d15de61158458ac2f527c35a9616a7a74f4c1e6567dacfa16cabbbc55d0ab633cc9af8b4b2eee1f0440894f0aeef156c2ae8ad703e207ac39a57758ab2156c5f8577388c611943a994418416135aa1bc6f30a41146e23184650e9e50da28cc5190a361d3ca2053c583564f12bb8c55d1a0559a63bc853b2cd24d3a37bc6f70df616cabb7c64d0fc935662ae85590abe356427a8d0eaedb03e42344d198ab6157468c576b8fba31babb4c55b0ab23482bb3c01b005a) (ReplayFast.packedGroup 6 0x13d46758d5d15a20dd42bc86cd168a22747a688192cee356a0f8c55f076a334423a81a90a7a13c428d85390aae07c41168f4d26f24e440d0890d1db21d0c3a5944b0a3a1a6c24584bf0b86085422680d901ae254a0f8c3b50abe16040f88b2c8b030ed42af8ab683e311d40d4853d09e20ed439f855f03d607d439b81f11a2914f61da855f0aba343a28dc51b0a7a11d41da8581045a4de49c881a1121a1a7c3a1851f0d36166495a833303c5160629e83b50e7e157c0f581f50e6e1602365c33302b1160659d8ac519be07c469d453d835211d41da84f11ab1146e23a855f076a14f457b84750a76264a0f8c3750af106a623a83b50e7a157c2ad81f103d61cdc0d4851b0b02359c3658547168e386456946cb876a157c2ad8d348b0311d41da855f0ab6151469a451b8abe0ed42ad847519da1cf40f587370afe2b4c3be877f0ef235946b1851b1acd06a623a83b50e7a157c0f881eb0e6e22540d4859d0b3e170c4f0858103f207ec4c9857f0d961d143a1877d0a3e265424588ef09aa11345248d1719a23454b208ab6949310441fa857c932711d41da873d0abe07c40f587370a7223ba2c0c475076a157c2c08539132634024f0c475152e0ed42af89e1153616024f0c3b50abe11d454b8b2d082201ec591855d168a1cfc0f581f50e6e07e452489e124de585c5208b4909d6226a4f0c55d08ea2a5c1da855f168a122c4f08a9b8a722cea4f0c1a9076a157c23a8a97165a101c208806d0b86167c2ce857f0e862cec28f857d0899265623a8895076a1cf42af81f103d61cdc2ae8994835311d454b8895076a1cf42af81f103d61cdc2ae81a913c226545a24a978a7a3c524f0c67b0cfe19f423a8895076a1cf42af81f103d61cdc26982030a3a14f429c88ef167506a623a81a9112b1de429d857e83531cdc0f581f10abe1cf41da847503521a6c3be857f0a7223bc44a49959abe386456848ef9a7a3864562489588ea08b41da855f16751b2e28e87430afd18c629d815e8353498c2c0949f0e3e1a6a0d2c1a9034915f602497428af3052427594aa88eb0ed42af855917c111863958638885722ac38343b588c20ed42bc9707085615646838461076a15e4b83842b08ea1d0c2ac9447279e1c7c6968559085611841da85792e0e2ccc55e873d03e207ac39b8e188af310ac23a83b50e861cf40f881eb0e6e15742ac8579288e4f3c38f8b4d11de35ca2bcc55d085615646a04461885611d41da87470e861b542bc841f08c6118425d84f88af315642158bd48a3313fc27c83ed0a3110ae31883b50e861d2c21584750efa1de42bc857d288610b436584ef09b239d439f81eb0e6e342c66795a91c891b2e73a855d1a8a1b2c4f081a11e8e4fe4980948d03c6006407c80dc8d971574564463188ea39d41da87790efe157431886cb1a86338444a8d4693275cfc20348958e7a07ac39b855d158e146e1ba851b2a0237aa365c63108ea39d41da877d0aba3512318c3b50ef211d473a97070e7a07c40f587370c623c5470f46318e7a07c40f587370a7a387a23ac3b52eea1de4318836108ea1b142ad869f132a38ec44a46318ab615645f8855d0ab62f9c1da877f0ab618c469184ef2e0d18c623a873f0ab61cdc31884d909de1b3444e881919aa07ac39b83cc8c630ed423a842b0ab65c1c66a86310b8634bc28dc73f03d61cdc331851a8c630ed43bc84750d8a10ac34d4475876a18c41da84750e8e156c2ac8d770daa5c2469046318ab61df45fa44758ab615742ac8d690efa35aa22fc22f0b0110ae1da855b0856117c3be8bf508be11d41da868108561df426c86cb0ab618c41b09279112b22541ba836b15352256555836d196118c61da845f0efa11d421584d90d961d143a3867f0a320fb42ad863119a91b2e39f855b03d61cdc2ae8cf31ad626547224475876a117c3be842b08ea1b2a382c70927a237aa365c55d0ab635ac6798ad7132a13ac318c73f03d61cdc7224475876a117c3bc877f0efa10ac33f87470e8a14641f684d324de07ec2c085230e7e1cf42ad87371a4a348c6938cbf15760db427586cd1e822254331870488bf10ac33f83b50e8e1d142ad855d0ab235a428c83ed1a4110ae22f83b50e861d1c33f8461083e10ac28e8203040a11a43a2855d0ab2350426983ed0daa13fa22fc3b50e861d1c33f8461083e10ac7a3851d03f20814234877d0efe1de42c0845f07da2cac26c845f0d0211d493c836117b618c4566961d19cd18c626c873f03d61cdc366889d103218c45659677154918c626c873f03d607d439b960a88eb13640f58737164211d45678d57198e05241ba961a88eb1cf40f881eb0e6e11d43188e19159918c626c873f15f111d66629641152d117e2ae8d4515922cf2215c3b50e3e1cf40f587370aba1564215845f1ae611d467a446188c65df43f2445f9cea0ed438f842b0a7a1574bc08d4688570ed438f867f0e8e1d0c3a2851907da5df43f2841f085649bc230877d0a7a117a215c6d50af210aa28cd44108d110ae1f684fe882b170c31843b5876a1b2c56c937913c20ed420a86cb15b23264215874f0a3216140fc8b4b2896147433f9301005a264c7404b4b8e7e156c0f581f50e6e15744ca960b15ad14663968ad888572b643968519076a10543658ad919321b142ab857f0b0a07e40fe81ff0fca11a4b8d84fb07ba)) (q (ReplayFast.packedGroup 6 0x2b3e2b293ec959b0ae495b44cd899a100a565c22f0162119c3a3875b0caa56eca47440987da1022564c04b2e6d2b1e1598f1910352b163b381970a5e3a5a558c0e9294114262ba94050a1122462cb85a30d45200e401889081670a4405996568cd7190c3b7857708e619aa54dc76f0aee11cc9f34a978a1e123a472d07b094646ea471c8e511c600c2538ca712c322b32538c37106ea2a1a524c18d0442507a4f8c12b2e5927860958d832e59264e2ff8436929f0884b82494dab7e0852453c5ad0b3e18e230cc04107c250cc06144cf888a59242264491952e3c542a3822d24c61d1426784910e961d7c291949b293e4de42b08569129a18640b9811902c201ec08381af0c6e264c4a78ce719d23394552861509d6448c822922124121704453494f929e35546a58acd1aae08844cac6152751253eb5383cb1022221c4a78acb29062b3a4c9cc29189e29dc538894f89d64f224a6c4cf29bd1866a8784d309aa01b430c813b2ca2066a43fc5c10b7646e2248cf150a8e526c9bc86371e2a151c54b8107035e15a443f8491244248c490485b9129a229e02083e1104a207c3d5883f018611dc04d80a3089e10cc90b449189223c542a3822d293e133c453887f2842022c0838569240e04644a791cf236a478480c866312a70104bae847a929f08b49318745293e0e1c1c2894f041603dc6a796e6929f08b4a4f8385070e0e94116856124c61d2c1ed87472936527c9bc82c70a06066c10a834905825c2c6da88ef8b2e23ba4a6c119208921fe1168f150a8e527c43f48a7880e124243fc87f1a8a137c566487f89ba13ac5634619822a0852248d49b1e2a151c9bc822d24c61d2c54b85610c32124408a81368c33077c31b8c371a12343430a87e88a0708fcae344cf845a498c3a38f150a8e526c54b949f26f2005400b801901a60234025804d10fe03dc31b84cf1572124430c946f08662534453910f220e4484891850321fd253681c90432a0a4112453c637186e0a843f444cf845a498c3a28a97114e133c33f8eba914f08b493187470e8a3c542a38a97293e4de4453925d2be654ec477c5a30d35229e21b8ef30b520b0424a889da4de32da43fd49b058d18661fe840108ce168421b45d1a12a353c71442e1878a05acade82dd8d6e0d6a155c2ef06ad0916b7e917521f20a6c8134127807e09143e987e728020aac2fa85bf0fae22043c992510fba08d493e8da504321d8c0938269001e018c44e87d0824f163c2e882e710e2049c0fb42d383ee205c438825b19724e4c30c425b8ece1d841bc41299ce238c44538129129e21fca93803f05a637fc1708109078a0c34477825b18150b4e7388e3110fe00fca938129129e229c08483c3078a514c75088ef04b6302c18494b11d69096e11a82dd05a6096c4a6926091df0f141e38c0505a6301a43fc129129e39c41e18dc929a60a02094c8a71ce238c43a8874b03fe081c1e283c70252372414081db299223bc744829d04fa3be4588887f15623bbc28f858518ee14a463c494f878a2d7c4a78ea102120ce41938eb4929f36141e2830716be0f141e194e31dca0f647388e31021231fc01f9527024a08d41e382450fa61e0412d8b5a914f39c47188109046a0f0c1e283c7114e254c6ff82810086549c0948c09129e096c4c98307048a1f4c3c08123024a3a84a718ee4932739c44a98281025237fc71883c3181a0c341704953914e0f0c5b088ef82120f0c0948dc918fe076c75083ad06720c9475a41299ce238c405f82a10252535477c48a7878a0f0c5c6489d8cee4c6a44ac5cf0bd121fe6e48ba50501213609794128fd31fa484f9209094648a23f4d08709521274902461f844208944f843359026225c1ba887e82ab17d430f41438286393c0aa8daf259e0cd477841559c363bc4a1d881f0f0e16e40aa86452ac65cf42f447cd846e02843c043358286393c19a951f1c2a128c79a41439de2170402381430f191e9600f974882ab15942b3805d00be1e920a1c2331de20f4c02385c1112a36bc3f48f170286377c0ae80a30f9a22340aa937e828722546d7884d02aa1fa4221814282ab017420641439de221347a893bb060e22546d781432cc6041c0aa8de11c2a0c3479c8eb0909b050ca3482a9112a36bc77885c1056639e4446881d24a2385c70d41438fd23c5c44a8daf1de2170402383d3046615942b38e99053602a42fc8ddf1e5221344468451103a2094783879f268a39e402e93bb2ac602143c08307020e050c0aa8e148fd3550c74c829d05361fa47a88eb31bbd225644a8f071c363ca4aa285c90b463bc42e0804727760b7ca178307103e1b143c385e90cc64b947a848959de2011c70d840d00ca227474c829d05361fa47a88ddf1d66225244ec40d00ca386c77880472a86225678b8f2908a20b7c94587fa909b5b04a5b47e9853a1cac7a847cd824a048c7588ae11e691cfe3b386152e224ef239ec76706e2224c40995d310211cde3b293d48af315e42c585890fd20a122bcd23f0af21f4c2c687e7050916062dd94f727c637122bccc81247d155e2bb92af2ced14f62929385280a229a28dc52d2871141e07387cc88eb1ccc398847f096e141c42b884c876b588c0c541f5878e195c3ae41f1843a4aea0d4c55f03520ed42ad8bde835306a426c8475076a1cfc2af81eb03ea1cdc2ae81f109de) (q (ReplayFast.packedGroup 6 0x26ae466846f08e6267466889aa99030f6c1ee8c809b4f1dac4754d7da69a35f2473c8bb19d6239a54dc2271535361614d9018935b0f741ef886f29461b8c4d64d838eca49ac9579626996b0f6c1ef86a90d5632d24e5c55d0ab6272a6c0c3db07be25fc6dc89c2994f0f6c1ef8ca69aef0f6c1ef89611b7225a26b9c3db07be24dc6dc891c9303272c6dc89809adf149c4da4d67893a480224cc49920fd35961ed83dd08da59b44ce4d5f8ee61d9c4f14c8181f211aa4eac3bb124d26b64eb93c5131923d63208643138e31ec4b648e991d2359c47488f509be238247ac4dd11ea13646b648e991d213646408d5f13aa34bc4d384ed135927561ed840711c123a66b289cf09b216bc2ce85ab0b4a23a427589d5133e35b68038c989acb16bc2ce85ab0b4a35926b5c90f0a9626e26b4c5af0b3a16ac2d2895a91eb137c47a4d6789b6137c4784d6589d223a26b1ce2324d5357e26c950f0e8a0f6c1ef84d1ab5a1342384c6e30ece1c226aec0c11d2d356e15090189ab300ac2d582951aaf4cfc6948a9502324c3a6aac3611a8a22826a5cd29004a00741ed952e9a8f0ccc1db4d458d6e0d626a1d2511a1d3506228950d106237f269fc1252415121e2ae855b090d34d618386a292a300ac0178025003a2544697c3db080d320e0858c829a5359e44954d258b7a2232691c6430c82259463d89b09a3355840424d0f8ba65a1a45ec5230a6a149c45e4cf399da00ac2a580d7099d33b629f8c9299d70f6c1ee966c99cb0f741ef943699c314d410e876509b64dcca02857299a30f6c1ee8c74998f11b49b64cc58a76324a65fc4f71d5e135a65dc3dd01ae152c2254cb987b60f7c0b18165196b260c6dc89ce9963185417a4ca7919236e44694c9faaf622ea64cd30f2cf127962998525117b22f463b88d493bf32644ef876f13c932663b4876b13b5324e1ee83df249532262798c818d6a543a63fc6b509e2543a63dc65907b60f74081846a98f348ac25190a098ef0684a254c758c9a118a639c2ed05b930266048bd4968314dc5a04afb86fe577a391c5c30c69145657d947284ab1d7428a82548e2f1c8c38b875c98e310ec3f24c61ae3a11e2606d0792372128c8ed4c0bab222bca604caf52b222f6a603c2ed070d301629f843897cf1dd427b86dc97c3176435a8e58974b1934b634b8d845e527a5bec36f06ca2e3a5a6c5fb0bfa1d725a5d59113e92d261b98b7c92bb1b044ae4b478a621cda5a2c7750db91436286854e967b294c5b78b6315d62dcc5ba84ed2b211a762cc869c967710dc09e926e96472084440861c95c31df49af4a9f953e2b841b4836519252c862748d6e963719fc24a4b138ea61d1c36e442f81fa10ba588d5fd27ee43e42db90f695f31a3434985b295ef560453f4ae1951e0d8c5574ad997aa297c2768bd8953f322454f836f19692b5e33f83310e5a5c5a569c0bb088d2b462ec86b50805227635b835e91171ad4269487d808a0f82246c3db07e605b424640078b72001a246c4d3091a16ca3d7c0410f4316e42e7951a885f10bc3f2458b8082028406287a10f561f9c41282850b160f823d3d007011d1d4632696728dcf03e4bb746478efa13c4a4744378d8257721dccc6128750b6e286868a85b31bf41d14261913a4d1212fd2f90bd509763038511086d096e05d860b05290956b908494842319fc2868494836f14bc938417bad1249e2093c5990b521a8a064c36927f5018609480c9066205ec09380bf00c23d0c1e181ff040e0eb4b5c83ae82f701847a182550191049e0308f4301924d546ec40c9824e376414083330191049e0308f430e56049c18394ca824f39240308f4329aa3a5414d8e6681930f0ca6940618786018475594e51e963cc42518e0e80c3032403094d71c91018606480bf04860a040ed80611d2a0a742de8047024e09343eb8881019202fc121828102aa1c0c1e18e1c824f032405f82430502083410881ff040e0c24a588ec88193018474a85f50b7a0f4c0848dd900820a7c050817b1c9203240d794d10f421ea43f387db1bba500412d824c8193018474a8dd902f63924050829f008217d42de83d31b02042410683c304220ee40ff8207036e1f9c6ee940107160e34156825b250a4e8c3ed87030f520ec406483271d920ce4093425b846a0b6c16c886d04be1e020dbc3c30fa621f41268155060e1c0c1d8417b9bb201040308e950b7a05ec0d783c306620eb20bdc29f078653443d588850662055438183ae80c30f1c1e194fb0ea2383c03094eb0e5a12ac79f4061878e0f0ca7d8f13021253246ec87511c1e06dc6c0820d04220ee40ff8207035e078c39682611d920ce412e806105420ebc1988e4880c30c2c19c8123014601042f985bd07a608d406487a10f4e1eac3c9882710da1e043d88807110a0b8c20d8dfd0dce19dc0318061029e49940cc864702f6096c98d42618e5a0f0cb0841b7878e0f0ca7d87511c1e048ca648dd90c1e04240db872d29d61ebc130825f04b91ebe1e383c329f63c4c05180410b7a0f4c08482352861097629183c3078a0f1c63a8c7118f631cc2a386e518f208a4a2641b79c1e376408481ff040e0f141e3844b03c63cfc0db8b1304ba2c6a3a8c751040e369c28f8f3f296a127c7984457902e20ec238864101d2115c0748471102e20543d7888b021e5c3405f860f0891) (ReplayFast.packedGroup 6 0x1bac22a892a8dd7249c6a580e703e223a41ee892b05865b0c27a933d00f61ba40b0820302321bac47889b90442063c223862d0f72357ca0e46eb81ce23a41ee82eb0a46512c2228525136914f629189e48a3742747d745098d6e52f222ac3db261e102a0f9c7290c71039e46e81f101ce07cc284851b1a520f6c1ef84551b7213da28dc025003a0254284c0e703e2401c493836f127e246434a9471129512d6397844481cf4c3c073446b991207c2073cd29125607c427a84f301ce23a4493891f126e24fc999853d11f624ec63b852321e91156493836912390b2e7ab8f68857b20143ea41e98ef60b2a073c92706d22474493836f123207a4073892703e20d846398161074e0f7c1dd83dd278a23a449d88c112961d9c15e893f24da0e9447d42bd83e207ce803892a83d307c4493836f020e07a448c83a7261e252c69481f3127e13d449541f391d2360a0f4c92706de0e240f486fb123107a663d893281cf249c1b7822106d2039c63d81e901d224ca0f4c92706d22474493836904420dbc0738c7b057a0e9c499894b11821d9c16183db07be36e449b83dd278a24ec1d3894b128624ac32086e303e607bc0f888e9200e24fc293846d0a1211fc22a81e909690af6493836f1231039e1ee836107b61bac07382bd074e257c46380f12cda25ca073c0e503e200ac2d583db07ba039c074895f12ce31cc176846a857b1bac1b082bd0dd603941b081f1005616ac1ed83dd0e821f2c46288c718e60bb428d846b840611ac3a793b48f9707c4675851b12da401c4b1451b8ece07bc1ef83dd278a03c44e28d810a5611fc28d9368857b07c4015896f12f223640788c7305da272410182bd1a891d063a087ca857b32043a782bd07451f2e47488bd21e91d060f783df07ba4f14474874112d635dc293933b10be21549b8474181e20f7c1ee93c511d233ac4e2852721e91bae1ed83dd12c2039c07888c92cda25fa374c6b706b9178e3c787bf03710f3e3b2857283e30f3c47d81f107521ba20f8c3cf11ba1bac11189470dd207c4474898711fe178c676898b0a4a22c443187b91142062c0a583ab12e1178e46e81f102c605942f143cf928e23744938375128e1bac3b588dd079e0f6c9f9807b136e34a21dac55b07691bae1e786e9137233b44eb88dd03e226344a388e90752243cb22892689a300ec68c43cf87b60f7c37586e90ef20f3c27784d0876b05241da43cf8dd20f3c4cc46eb8dd20f3c9bc87410dd626c4482802f004a00ac00e88e302ae05246e446eb8dd20f3c3759379120a065c3a089b3198a272c4a3802f004a00ac00e83db07ba31ecb36846512ca233c07283c10432238c0b288528e8348f437546fba67a247c1768d548dd707c41ee83df130e4f144da46e98b5e167434d456f8d5615ba366c6ab06d61b32335c6a1074e1a6a2f1c3db07be26246dc897a8aef0bd49b1933a8ae30794550456f86da2cd20f8c5af0b3a1a6c0f88ced125d0f46110967683e30f440f89379079e15bc49345598eda15622b7c9470eda23a4017802500560074482964311c515661ba96d68a371bec42d43d183e226d41e7c3dd0a8a36bc22241f1928e0f3c1e889d70ed623a41ee89b50c5a33444e2851b11aa111c65d8443017e242c291819503e1146e474962710d6249c40c926a87a30f4428d89270a4a251c47483db07be497c4d98db9111e25f228dc9b907a30f3c4a383d10c5a06641ee8443088e148c6b580bf1836249a1e8c62d07ba0f442a5844287a314944a3925f11d20f6c1ef83d1121236e447e888f124d0f464748e0e879f251c1ed83df079e276c4ec925f0a4a27446dc8985124e23a444743cf937a277c38183bd128e23a41e8851b1172275c4c08559079e271463d8ceb12d62354321822708e615dc54d866b10be5a842f085e310de1ba43759286879f11b449388e92d0221ac40c83ce8a37277c1de894707b60f7c2ad86ed0ade32d447a886f10e21d04444880d0fe615c43e589831b72273c23f851a8f97156c4ef88f5128e32d443788890f6e23a43e588f106da058c9e1451b8a361f2e6b5890f138e0f74679844311ae183cb8645a588fe576a2b8c5af0b3a16ac2d28c7b19d625b446b92db04fa256a2b7c9df128e23a42b887cb19d615bc320925f0a4a249c6c0888f86d60baa2b7c9df0ae21f2c447846d0dda156c1de894711d2497c292856f10be21bc3558d72911f33ac1de894711d2497c6c086ab266233cc48347cb8dda156c1de894707b60f741ef925f11a6329c35587cb10de217c64f846d2ee623423e5c6410c86234463d88c48ae3066437683bd044e11cc2b8894711d215dc42f855b0a4a1f2c44786ab10de190432189c318f625a2447c8e90aee217c1138dff10de223c3638557124d1f2e474857710d6217c11383db07be348c6ff886f0d4e135c0b087cb01ce03a46f34dff8c82190c6f3cd8118f635da691c8e9044e249c1b58556937b277c1de894707b60f7c6ff89b9137a348c4da88cf24be156429286ed25aa379c4d94e0fa66a249a4c0c3db07be1aa435589809bff33ac4d8855f13be0ef44a383db07be249c4dc89bd1a4626d492f82290a4a1bb44d988b11bcf36e442f930512f9377e92d8dc49bb31d9499d936328b537261ed83dd07be422c8468451211136fe30a93d69b6b183c9eb4daf805600749bc93cd01b5)))) (q (q (ReplayFast.packedGroup 6 0x1a4444449198a5e4ea248ac2212c8d244e1ab961504061d341d1490f907e11e2485d6db215122fe45f8446921310dc1c2490782122cbc10a49058d6a13cca5e4903add642a22bbc7670aed2276120823d1139103e27c840e920316f46a048ff81f231c237bc5650ded16960d185a491fb0dfc63948fb86664d42266c5d909991a1e3438a9691ef16ec72e461f8452187a155c16b055523d6220956891e71dcc67e442f8ca210ba478c1a91c1123b60d48ee091d306a479648e783523c9a471c1a91d8123860d48e4091bb06a46e948d983523cba46bc1a91e1d23560d48f1e91a706a477f48d183523c8a467c01d0552039c9a148cd86ce58ca465c64f25392326958976c8e6b085c39a41c38442070a463c36f2c41231633f948c9187085c96548c18c5a5a3245fc44d117b150421c48bb81f21f9245cc241047a058c0b2891b086e24d2434c1a91d510ac6a3292c1056115c6294885c85eb1b943b382f50ae24f5a42dc0e705520b12402c4e905d51fd63fa885a8e83086c9eb45b1886e13e22d6c5b10482167c2d6823d0b4e10dc3a0837f11e51d06120823d086e16c42cf85ad0b4e351447940e792261d040738805117211bc45f48058e1a0b0c498846d1281039e3a08913047608fc45d88bf058603dc28189111246250431e874f0452039ca6d90030c2a24b408c80d7129221a41d640e781ce201449c88f90a524e1a45dc92312261d04b9e88b901d225043b9823b047e24449c3938d017e24b48bf862d0a62252245cc70d12611d063a0893c9163139cae748a1805216b42238c050899223eb8a83ac91131ddca0a4853a19e437c1859052909714c49c34805848208fca2247f38452331a3e5c69107591d06489892d0e821f2c9e680f70a061d1c9be939b0a4614e447c8941124624444a48939043626523e5c913125a1d0416747b78a7210e23a0c70d0b62167c2d6823d0b4e08fc161864f0efe500c16081fd2812161429c87410f6e58ac46589011342263c4d780c115891ede01185a70b0e4cba3a0c0230036023a387c77d0b091c3608186590a051c2e0a48d708df708a4a6d46eb8ec6185438346af8ec632c2073c1ab01cd194e32982c08b5f1c3c398870c8b5713b497845a585ee0e8a2cec6592cc1157e2e096b48aaf0acc163453d951e185454944b58d9e1b543ae44b38b1a4c82235cd2d166614bc69044558956128c8ec43df8b9e16ec2f543db8d66177a1dac7672a4a0f2a0f8c52d0a6e14cc6bc40e7848208fc37f83a2812314d4385402fae0e4b7a015c9dd0791007649580e7005623a449384550452155c00e88c319d602444ac402b803a25440f884f51ad1007600e87cb0055007600e83b5124d00ae493802f003a088c22a80e711d220149ab83b50aae11b4409846b2542212a00ec02f0056007422a80e703e224ac27a89770fe60f6c1bf892713060884b7a855e87b71fcc01581f1125613d423589cf0aba115447a801d12ee2754017865d01ce23a42ce85ab07b60f7c34a863313c61d8c30a91dd238a46ec25984a3135a1edc0c643dda1b6437422890de805f00ac0f8802f11e213d4470402f88aa00bc473846d100a249a017c107044e00bc49343b588aa1abc402402f88aa039c47482eb0aae14f2015c4550cba0b3c2ce84550cba16ac0178635005634a41ee8119096900be0f88d2908aa19741ee802f18f6249c167811d0232527c22389b91362024623688048057115432e859d005616ac1ee83df0c66024414b93c50b3a16ac22a865d0c6623a469480e703e20f74167811d0232527c22389b9138235bc68f409191d2355a017c8e91ab1009687191e3053a459a00ec01d004a23c447480e7076a4f84493401d81220ed4183802f003a056c4444091804a0ed422a80e711d234a403d88dd124e1dc43a093c8804b07c401284f51ad90096012801d005e0c1c0ad83b511122382012c1f1004a00746948b8d01210ed60f88025003a0ed469485a5171a326404845a58b4a0ed469745a588aa1abc4d343b588aa039c0f888e907b60f742d785a50efa31fc27a899f13aa2384466816508e2087c4ce89991cea11949cd89a301ca0ed448145a58dd616bc22a865d0df616944e38c7b05911bae2d784550d5e11cc235853d0dd51bee22a88bb08e623c22d7c4550df616bc23685a511e116be37d83db07ba59b44ce89c708d61bac29185250b5e27122d2c30701ce07c4017801d07b6056c0a585a508a21b6483646fb87b60f74b36830703e200bc00e877d18fe13d49be899f11c226740ad885302961bec4d148898296039c0f886d920e1214e27b853913311bae22a846d08e6239c375884b938633ac46946eb88aa1dbc07388e9044605940a595488d5f35944d545af99260c1c2d7859d0d45169607381f107ba1b64837455f81ce23a49fd445592561bac3f98943123a11541df80e703e223a41ed9245058624cc48a855f01e224ac2359007126e237449f81650d5e51fc11187b70f72212c3c788630b4a064cae7893b19ca252a402c0e711d24f823f9c07b2d8624aa3e5c07b2d851bee23f8dc88dd724ac0f886eb124e0dfc1ed83df1b72039c4748d2f09ea1bec478962505d623dc2918525192623b237dc3db0df6102a3a0c0e711d24f8465c46fb8442039c474807b0df6204c3dc818d031e05940a589748df7039c1e446eb9286) (q (ReplayFast.packedGroup 6 0x17ac92d955482bb05741048eed0ac2159456e8e1b0c8a080418587490eaa1b1436e847f1d1e38ca104c21302ba00f41044213814602844e14209aa3e3b9c09282011e7a3b542068065194a3adc70d823504b20f643c0878b0fa61f8c47b8d0f1c660ce418f8ea28403080410482131b59082622581431c22276a100c2090402097c70d89cb0bee3b8a12fc20104be05044e5815d1b95276e104830b2612386c6db86c50c8a11fa12fc20906164eec10482011c0205f44ed420984be362c10089cb1c65080610482010db24c2410447b18896050c2b18567258917de2dd86450616112c0a185610ace367c2fb91330faa1e1c66485e91dfa11cc23884411a6d17de12f830b1b3e38cc2fb929a84130824776825f1c960c2c9dd432d8faa1e1ca9c42098412084e4ee825f1b160c2c3628e1b0c8a53640238d9e841f19e4174420984022774104825f041e547c1968e47093a36da107c209065a36dc0bf89da84131b1412f830b1c361914a8f82091c8e1274509420980725362100c25f1c5e366c109820f0ac2159410082090f363b243d884f893bf00e474e49db8616386c20689db22651ec636280390616386c32294d88f371d242b085650eaa136436e8adc8eb311bc5d8425f9c361d6458594dd04be3adc3ac94dd1616097c4ef951f1dce1e6c585431f863e27923cdc12502fa17dc01b830b0896050c2b08563010a1e6c3d8814f035e54f24efc759161653746cf825faa3e097c2518daa84bf16e402286450ac215942fb825f13c613e436292ef10f21e74042817d09463b1a4e8c323076d1d6674894f50eb2084c3a482010ce6047c16747858b461a82185d51f12f21e144ef8e6906151e164e8840d1c362a3c4bc80430466112c0a18e11061636a4a8f85630ace2a5c4a18de31526367c7738eed1db605fc2fb83d9024a028c3c28a708d3b1a747524a97952e2a842548dda95431fa415095ae952f367c6e58eed1dfa05fc63789dba53229c24e8c40d151e0c2c22581431b52547c5498dcb1dce3bb44ed85970b86551477e8ed518de35244e849db9526276c75186810896050c3968d34952725e42258143061636a4a8f89e31a3a25e2547c44b0286158c396856103c2153a4bcc44b028638446db425f9c3617dc32285610aca36dc4bc932d04bd29c601c805d01090c2e18589db1d3e0c1c2258143041e1d54340840d04b20d7417f8a711c5e1cb41c98e872a6e170c75b8ed1053a56ba538c30b13b63a7c34083070eaa083c206825906ba0c0400c92529427112c0a18b0b1b6e05749688dba93b7276c5098e1b06160c34717844b0286171c18392e30d8a4e24322830b1b360ee475b4a1385a20c1c1078755081a09641af838093c7128c79949db9b6e112c0a181df24f5107600a92b68617276c70d8b0b083a276c585830b060e171c70d825906c2278c36289e50c8a493c0268ea30772365a4f2c5c70eaa083c1ae868129760c024f1c44b25c6050a4edc9db2a3e36dc18789df9c8e128c71949dd8ac2159456e49db889638440a149d986364a4a0aac29d02a9275e1b28cb293ab29741b78bac93a312c494f49cfaed620ba4e1cedb2a863a2a365c5f11b1d112e4e184a108961b2c6db49c3aa3e112c77384ab1385272e70d840d13935174a1d49c38d9638324e0c5250a5614b45ab862d16a5112e225951f094212ac773444b889636da23fc04329b1112e23f94dd03b605040ae8dbb1386148c4e0844b1b8637a24e3c017004e056a23fc47f139614ac4e389c30a461d642b082010412159c0f180bf01ae284c6298c69185e2ac44448c6488ff271c0a081db2a2a11fc4e449cb938e15842b18c5e939305746eb49c78a4a158c5b6447f8ac215942b18c5908fe317a4e1c9c30ac22f524e2ca7119ce2a941b98c8c9387158c2928bd29383080410481e31bc605040ae49bd8a6214946a649b993722d0c2938b3e937314a429a8d4c8bef017402f85f6936f005468949b59b6a19ca29dc53b26f926ce1938e3a936319c4bad49af8c4a18ac2d949ad8092508a4d5c6970d1e16ca4d4c9a909ce13a453549a994ce13ac5fd49a792ba353c84a49a59a2a13b455b49a383ae02624d0cddf2989267e18e8300932b53dc3e987d524a21e1c6e683371329267627295ea93371df49cd4999a13648dc8414995a98e17aa2f6c16302ca17b24c3c5410342261a4c7c0751d8526363b793969317256c0f149898336078a4c3c22b26c1261687a8bb29307040401849819a9e4974b92497f815a594a0bdc17b2e4a38a24bec23324c125ee0a5836f09be059474183c8905b136cb4f45ef819e047a2f6c82d1a1d16262f785890bd925e601b8ec492ef1754b18401d803a2be24bac01d159115f600e857c834b00740d24973803a4b0a0cdc01d033525c600e971292df00749b5496d803a4f1a4b5c01d2e5125a600e969692cf00747404965803a52424b1c01d2915258600e92aa92bf0074976495b803a50924acc01d265520e600e883892a3007495c494b803a491a31dc01d0c7500c600e80308b6700742d94947a7a216ba4a1c43b29d900b6016801b02b524fe27289149277107c45d493796265d42499c241047a0dfc6a249318e8a523a497c99b13522692495c5bd1169249e2948e608b5b1364a4d85ac9227039c1548241047a169c11f8912923f44d414d8ffa923b) (ReplayFast.packedGroup 6 0x39265d386e517f9390e72183b69c8f0d6444c4d6587461be46b2497f809e25fa722c17d2125390e17683b2963b1f2cb028b1c9c830f0c2b18d6f8aca35ba711c74d1c45347668e80b29a3f519c68f94d501e6085271ec313074538ee29a96829c6f111c2aa4e338e56170c718ca130c6538be5f0846892e703344b94e0f8c12383a711c60d0d75387e37f958e9c3b111c22684250a9d386e02495751359131626684c5080d0bce06780d700620ecc0d182f29c2b270ca2f4d37803e34da709c215069b0d342b14e118286100a707c39b052538364e5930099cf0e8c1d94aa588461f922d5caa519ce088c2d54e09898213e2700c9870e0137fe95685972c2937de0a184009bd301cc1384de78456078a393c74d072e0d7a38dc71b0e4d378eae5848e9bbf193c15480e7078e376e31187771bb318a438c8dd78d76158a6e9c74d072e0d6a6e5c3af05f251423e5c7cb0765372652f8af5028e2e026e1c0d319d536b66d6840a9b770d741af8313070d36de2d193009817322c5d68bcd18162f1a6a4c3a51a9136d65d693e1178d36be58989ab0701352e8748d4b20f536b620884f32ce536ae3ba896093f327a41b489f89b3f0da45ce4d9b89b2599a6cbc64504ed362e2b186450d7609da1a5c34b0ac5360643f93bb1f4646e4ac391389af332dc4d9934493af32444eb8aac85e70bcc1d14d778b8635ce2fe8d6f8df216ca567cacf0d7a16ca6b6c5271bb135ae1f985de99bf11bc66f45618ac213a426f8cf49ad3088c4f74d658dfa16ca6afc2fb07461bfc2474ced99da3dc40c08fc29ab3272ca4647278e4e158a118c1d90af608c25acc1e1013114362aa850d088d2d565ac853116a9355e4bb83fe8d771afc35d85b29aab3e6414e8f849aa313049a246078c0e158a6a6c327076d352e18691929a9316646c74175842a2b3c0ba4d418da21b5c2b14d3b8c0216ca69bc02702e90636275814b031934d687990570956447a697c5630746250c3614d298552039c1e382970c763472691c83903a6071c65c4d1f873202dc3e74d1d8732085268cc7190e4a158a36dc6d30db6158a68ac6912c11344e01d85b92b811bbe31c86ef0b651c5e50987170c7133f620584c3082133ce05680da99db06140be909e86a30964084894306a2284c2d94ceb84ee066c4a5821499cb16f4630888c840311e441e8783104e08044364cd1a0b23f82663c451198b37dc65dd75f08f132e60ba821483e7170c0f9490f903e11444874cb58b9a327a658c9710acd32a638e89c2994f011c2dd953910f221ec3ce87dd2a32052c8994ca589860ff264fc5b92a3532662dc94b92a19092602e85cf0491325e4ed80dc992752f4647c5c312e132260cd8214990b046c089821498ff08ac0cf81e2987310a405e4a0f9872283a28ec1a50a3930e663f8c3899030e540d64c7f88de30fa63dcc8f15160da46424209854208220f3c5f303cd306e60d8c7b205e0a6c8bc4c7b853a0a848004c778c0e10e228bc517087131ce4fe846f1781289eb458a2698e3069421380bc98cb3194187830920d13196838830d2315317e186830f2319306e7ee9105053e42f260bd0c51fca0a7c8934c05993a325c2368c9a97bf11ac5d1c5350a4e2cc25cdc1a7034600c25b6c7870b112d4e8d8818120f92d364b2811e967f08ac3d84b3b89d2052c1b787732c052cd698b8601088d2cbe29b85ae919f233c1604b0b8566096a039c07300de08523a4c0690116019c3a44af9823a0852564c1c504292ac60819318954330dcac98d08952f170c76b81270cf619f44d8863295271ad427986dc951f1b040b99535167600c44b281a7042929c65388a7b94f606140bf904c94f73ddc0c08f6a94e35ac47c142478b7e091a4c7cbdf0a4e2f920a1c143131d28e60a19422935b050c4d64977828625da4c5c143131526c60a189b0896b050c25a4a1382862d3212ac14304a91c5e0a18716929b050c4a649e58286509a059c143016507d60a181f4909b050c42642e182860b824f1c1432d5d27760a18ea693b7050cb2f49cb82865c824e1c1432e3525e60a1937492c3050cb93495b82863ab24a1c14327d522960a18ba29073050ca3647b1828651d23cdc14312c104de0a181368f17050c4ad475d828629ea3aac14326391d260a1927e8d5b050c452464582864c0a2fbc1431735159e0a188388acb050c954412f828604ba2b1c1430eb908560a182148ac32ab426d8aa88a9b305c27496f288ff1cac6a3444ba1a60ce4859440d8286071493343e9a4ba506a185c143131e0ffa16fc03f007a41320a1c14312f108062c8858f0832002c1f4415d8cc64a020a1c15d008a050c16f8e1a828717dc362881f0f0e20743c1830b08fe0574100844b028615842b285630ace386c32285b90bd2198c3568e57081a250c71e95551c6e3cf42a646ada51208022fbc81f0f0e057470d864525dd153656e8e4a86170c2c9dd815c896f1a04709447f8a9a3c9423f93090d8a080470d8f3d1e020574185950b1c86128c5854485890a1ab425b454d82ba126c23fd51f1e410f662748ca8863f34ec51c846f1aa1097ea67954c8427012408c92f501b90826942803f299d05761048ca51dda112c0a1815d1b964bfc68e8e00841305746e587b11db6080422581430f363bb42a693091e7a3bf43628ed51c3610342db86451dc6))) (q (ReplayFast.packedGroup 6 0x3ddc7a0d6f91e7a321479fc35b03960e541d94f3d92d2508279bc29d1e6d3cee01c95c09e7309ec79bc40b1e5d3cd601c82489e5f2f045bb8bad178e3cbc5e64f33a43232ec8ae492b92563efa798c5bb2b625702775c31b02b53b0e18d8ce69c9f0e4c72780b293a30a844e890da9d8329845f18ea986ea2ec2623c77b0e8a24a44228c471dd53a8e5cd83b29a17311c87849d1854237f486e4295858649143a287770ef61dfc32e89b9052a0cbcb49840b13a23a8c7618d0b23893a8e2059693020e3a8c685c329117a111c6858ccf1a0e343411492d9102e219c4584ea388163b04b7c8faf203a47a48dd91d50b72543440e881f0f0620fca62847b095e51ec27e91e29d1f3a8420e49d1820e43e489491051a263e1a197c9d11baa165c2da93b71d52096c7518f31259e3a3c1ea901d2376451c8b580412a1a019418c832f103a1f348c9812320f53aa6083844728423aa4798ce8f23893aa67478d47a3aa473465d914693a326e40838b1121f244a47f49115220a0104a8685cd104a207c3d58787107e179423c84512216096c86480a1018606bc1db83b313a20c9c87449d186c2226436495df10510a5616192450e8a1ddc3bd865d052a5a4c2058d4704b63aa463f8ec31e6227448094f31853e27448b04c7f9a8e096c2059693020e31fc76189d11aeb269c80d8d13202131fe12d840b2d26041c7618f3113a30ca445ec3231aea53cc4e883af002e166463f88bd08693cc614f8f8f22d200d42db95c09d870d84b7c8ec186ba0d6c18c841d84a2494c2cb841c9d530b0c3bd877f052a351c12d840b2d26211427f8ec09a8f102c76642958cba0b0c92287770ef61dfc4dc8107052a4a242a8cb1118363b1c7ee90eb04b60104a86844721f62074412881f104217cc05188270f5620fc440972b018611ec30b85010a4e06bc2a89100852b197416192450eee1dec3bf874513723aa414a92891a8d3a8e96783611d4622626a3cec30ef6351c6d18fd89a8f3b0c161825b1fce091432e87770ef6508422685cd193e01147e381df1a8d3b0e9448ec29e53387c1d94ec38cba0b0c14f825b21763ca4863482989f22a5214ac115023a1d1408384471d8616dc79892cf1baa165c2cc93b7052a20a4a108323202920a64148cbb1e410a569678745020e0a546fe8e8f063246bcb0a96ba852b0a7c9db92cf020e0104a86890118c2207440f8783107e11ec63e808b28420a547479162852b1d2c3a28295004e02dc10a8323227a0c6494f96152b393cc6a108da31d6d31f663e8ccf1a1a3cbe9f492c125b13b0e7618dd50b2e4edc7978ff9197640ca797d3b71e5e240465d914c9e5f4b3c74783192c2a5aec8e54ec39fce442448090f69d533aa412d917f259e375474783190b2e585444c8ec29d53111c7544eed983638de12d8ecc93733c94adb95fd0486041c7968eed183640bc8f7825b2a1a111c9078825103e028c3d5883f018611ec0d783b31c6e484c3de89b89ddb3cb4adb95fd0486041c48785cd1dda096c64f82449ddb041c79684471e5e409c77690349e5f0a6c791490fa7164124906825b2a1a243c90c4f2da07e48448ff92251e53173464c4f2585420a741218f2504b6306c1228f1f20153c9e21c851308993c96223829d1e4750841574f219fde3fcc2288c609e3f173478ec047193d3c6e816829f22ed3c66b6283869df3041c7bf8f7b1efa32ec77c4c6198c24b4a78bcf9508a23e4a789c30727750a9e11482a69e1f1704ac44f0788a211e4baa934692573e347db8cbb1f71002649580089e032514273893c85e759ac1794eff816210f428984329dfb252c1c24efb862616c277cc1191ee532eeaaa845119753bbe2fc8eee9deb0edc1d98ef18626387a777c0a908a254ccaaa4eed88a23184a5b4eebaafa252c6dd4ee782323e6a772c05d2cc53b8e44087030c2d3b867cb829d1efd3b6e7c8829d1ef13b567bd829d1f25340e6838d0309c62ad2768c36912353b362238bbe9d8f43f415090289d8b46ec808829f22bd3b0e8b29017053e47524d3cf8f1f5e0a7c7ae45658d82269c2b295349d832a546458d9b0d82353c6dd4c8d878a16cc35d89432c29211644c83851375020665182eb1919002687690eb08a211e441e8845104e1e7c004808096f31b0427c42af975e2f545e782af16f137f62288dfd2eaa11e275dca5b14ce4cd451e4eb79fb2436c86e90d9120243a275ac2a123753ace86f901705424752758cbad122a2972757cbad2d3e2f1a756cfe7053e431a74dcbc714ba138c5e14e519ca20a6c74d4eab97fa5a7c5de4ca58286329410a4e13a2ce478c14f901887432a542e88c8a85270a4c1e28e0f0732384a1a6c3c502e61b0410a83a10ac50a4e1e28293016618241a64a5594aa296c1b88a6a93775adc755829f13753aae7ec829d1ff9356e8f18d5b21c53a7674e839906153aa652f8bd517b255b45d74ea79d223a8e18c96149d430c64191835a9d3f09ac0184e9d85260a442d0963e9d3354e43ef8d0e92a3188c31489511bad3a5638c85fd0c713a2e5268a4b15464ea45614e89999e4f846834e879c0a37e2741c6bb06b53a061d99655076d39fe2fe87009cf302dcab84e57889a14e4aa04e5387260bfc2d48d8e9c7b0edc71e83b29c9f08ac1d948c3816e0a5a048c8c30ed64d8c0484e4b8456072c069895b19d5) (q (ReplayFast.packedGroup 6 0x598c87b42a79dca45ca092ce71054e0cbc14a8673058619740838125242a40bc7db9105183600d42dd96590492007cb719150824b0a9c19793a72d260a5433986490eb61d3c161865d020e04942eb96e3003e256cb2c82cb27163cc47f480350f960e8c17682f9076e232c2da95c0824b0f5420e82d50596017c7988fe9216e432401a95230fc21e5c25792510f9a3734090952d066e4474095812521ae20dc82e42d5883a096cb2c892b01363cc417982d4883b48949c5825b1e650cbe15382950ce6192c324924505861974b498753020e102c1978481083a3c6c2a88e8f0bad15462db8551203e3fc47a28f608aa316dc14f8f93105244ba20ec40b065e24a43a98551083a26ac3488c7e8aa3120408385cb0aa216dc4118329107a210c03288a10bea3b3445e82492cc600dc7e648bd9eaa3d7c45e804507c21c0c99048a19eb63d147ff4843820e3fbc7ac8feb00760f842fa8f2110423b8c45e483da042344c7b14823ad261d4c083835d266e35d22a8c1071ece154481245cbad26041c14f85cb0b6e173441e832324a600cc1c386c50bca21e4411950d1f220924896483d8ea6041c1ae9337134e44ac414c0350491172e0838f9922e6154602f9662890309ec12d95e924ee111c08f8691045e2282197c40b1dda041c19782cb18fa344cb7e432f881638da179d0b71976442a16ac3d5207e44549129159046616ec01f95e100ca54e48cf887510f649443c087dd1a1e0b5442c42a7854e0b0c14a867329fe19741799215205e45443d791ee85e74a24153865d16220bcc9c582450b9a0cbc36285e510f2208ca8694b71fd10cbe179917f054e4e2c1228b1105860a5433994ff0ea6491432e810709020cbc2b489531ff654e443a92511a1e0cdc4224481a9fe1a441c385cd048a26ec44c833719323a647fd42f396220a9c161865d020e096c796890f0b9a0bcc36285e510f2208c421847908a247d488542f3820e197416182950ce60a9c5888f2d121e096c22394ff0ea64914a108d47070e1a44197856908f6210c43c9538854f4a2417982c3052a19cca7f865d16220a9c36284811fba440c85690eb0a93173c68044818542407c8168ff105cb011c3d042a785860a5433982f318365964013825b088e58f476392450cba041ca1082a70ad211ec41e8793104e1204172838713a2404a172c115052a19cc3ad811d0586596405b82150c9255fc2c38d37066e5274b1e83890136096c22382f3060e152417683a50cea154c17285012e56465a240c4470d220ea4a0985ca854f306c12d81071e4a15441538691070d0bce14a86730c920b0c32e882905e6401cabf86c529fe1202179d28905e51526a4e811d0ce61924161825b2cb258f4abf8447004e161c98093c5074a154a179c2f3105215a432e810719a245fcb7e847b107e207ca5b854899a30b0c14a86730ea61d6c32488292936045408e864b2cb255fc05b8587042a578469b8e652c2920a641486c505860a5433994ff0cba3724240d28907aa2c44b7e8c7d0b9a179443a88790f06208ca8694b725a63f547eb8045253e364c7e384af090219d46684dc985860a54339864910520bcca7f8115023a1d6c922827b04b6596422380b71142085420384f31a6e57846a28361055d34062f2942d2a1931f675689b9853a0a848054829a51220a2450cd0718fa3402414c65d0586491417989b90a93368c16182950ce6192c3a982a704b626ec44c9615063a1a7a179c2950ce6045408e875b248a1a44179949d279a152429d884d2d9a172c8038ecc8b974b3c1c39421054e0a846e48fca85e70b0c14a86730c92192c922865d05e60074450892c85e71a4496794ff070e3c94153825b137622647148add10510a9e22394211d6e3aca14ad245058619743af87450e861d2c3bb877b0efe0a5408c82f31bfe02fc2e5840b054d172e7db9215020e00e42dd8249242a102c8f78f1d17822ddc5d68bc70b9603c41584dff9e723a9c6ff42a7975a0a9c5e34d87aa124a6c85283071b0d3a9e083840b1e9e102c02f8f41049e4ab42cb85b51e863a9cb7c8d1323753d0eab1920c9e832c447a091291a2643e27a0c05f1e7647a494d8bcb1e5f0dc45d64dff9f8a173479c840b1f6a24a47a18fc51f5e5be478e8f87049e0c646ff4e918b763cea179c29502321dfc3bd87770e961d0c3a29245058619741798f2f08163d0474892ad0b6a165c205824f020e3a9cb7c8273238646b489d8f45807609227a0ce911e8a3e92797cf39081624a47978f431e82436a78bcf751e0e3df2100c3d51f2a3c5c2f982009ea345f414e911285e7197416187450e961ddc3bd877f052a046492287431e720bcc2058f4f92523d0e79f8c850396353279fc2031c7a03340698efc9e6f0d241c24f2f853a3cba662cf0708a233148634eff83b60f7609795f485e73ce479b8f43081624a41ee8eff190a4ab42cb8051049e3a9cab9827305e53bfe9568051049e080c77f8f3f019a339e18c8ce69e7f18ecb4284fd24b13bfe9568597049e3a9cb7c43dd881624a40838f3716223d347a78c851e7e309485c8ce5111a17d40e583dd103e20841d98eff107e22040d590e508f62e8c30b4f3f9e7e5be27a7c10708163d3c6128d1321cd3d3e79e96f89e9b444c68990ee9237248c4a2960706d6246a7a2c9291e813d0e20581671252) (ReplayFast.packedGroup 6 0x15942cfc5c31d2915962b1867b0d85154605e819b034e0eca235c2c31c1e11aa28dc72b0011131610a89071d723afc65d8ebc8903457c808829b21b111ae00486710cde0b0c99194d51a3e519c2b184c51a6d10761e286710cde188c6ec43a194ba3ac40b28bc2865f2f6c5d78bd914be2f443b0899c85e7193ca7f412598122eba05bc3c304290026092877b0ce6192c324874f25be0abc05b811b0232002418580ad03961f2c0d5843905e60edc19783a1200e36b42a784432c990e866ab83fb2c9a13c451242f3824a1dec33980b70012046408d82af25be192c18581cb05e50cbe1938b128617050c6d6830a85e704943bd86730d22192c32482f30e5a0074a4e8923127a23e459d891685e704943bd86730c96192446d801c8597076c76183b6856311ac5d1853316710abe3a5875b0ce508062928b50824b08041c38385024a02dc07882c30012353cb628dbb040601d43a886730e861ddc79f8e3d01ae24b2100c0b702ce049405b811901e20b0c0048d4f0cba041c15782b1113238a41ae80750ea219cc3bb877f15ba0b2c17984f9224608048ad42f3a252457402e8b111b0d0b2e27c8fc28563146c87482b112150abe05b82c30012353c07882af1236226479e835c855f02dc08c82c30012353c09281070a36242c02e82ae856308048f442afacc63092100c5bb1e69049605b811b02260b0c00494c9024a01d468e4125858602dca648119015e049470585a10226506c004840319fa046c68e4125816e0b0c70594c90b42044c057941b02363a7400440b7801208043bd92df0ce608ec100877b0ce6192c32492df0d8a02dc16180091a9e197408382af024a4e2c165858910f21e74158805d123e42da158d523010600e47f442afacb2007c6d68f028477192c324877b0586353c08e806d174a59cc0468405152608ec2cf895d04930c9c1c0423b8eb626ac5478dae846f0c8c1c342019ce2368c07882c30012353c11b8e2906ba5a4c03a87510ce61dfc100823b080a5bfa11dc4fd0741080616180b704b6111ca108200846f02dc44c8201a1d247a416180091a9e451c2e7865d1e3a46ea092c23b0b8e26ac12840f18e8a4c9205bce71020e080431e87470e9e1d6c325864d016e04947ab8c7d0b6e03c411b8f571b5a091402b9662846f5a4c3a9832e81e34e9cb498009058619740838d57175a2ddc5e0830b002a00844ad80f1045e2f1c158824902ae48d2092c0b70402193400482c32cb2007c7818dad016e0b0c10086492bd2047c117864d001258f412d827b2d261d4c6a78125070a111c15740b78402193432586490eb61d1c3a982c30012353c08e8115174a01b404684052ce6526c05b823716260c9c1c085650b3e2a3a11bc84502e60cba05bc75b047e09ec12d9659088e02dc10a81731b5e08da100c6730e8a1dec100969305e60cbe16180091a9e36ec42242f38586002433987450e961ddc3bd877f0402096c373825b04f65a4c6a78447055e393cb6a42d58b42100a157c35d046f5aec1574201840219cc3bf877b0e8a0b0c0048d4f048a08dc2028845152a36ec0b98adc854f0ecc1db829585da0e8a11bc20122fe19cc004865d020e08dca60844f18c200cc62342378ef60b0c0048d4f046e26ec13ece29113108de3bd8745058600246a78f18840319cc3bf877b058609ec12d86e7088e3c8a092c35d180e0d7a004c2c30cba0a5433981250232002410092151f6e08dc0b39104846f041c01c85bb04924544b7180572ac647ba100c12502ce049408c8009052a19cc16196050c92491432e810708162c44100823700be09f474885cd222a43e4a1d8f07116a207440f910b0f061e1c41f955f298a179423d949d095e138c36284fd224509f65888107241a017cab142379f8a3e1c78f8fb48403041c8648ee71e76461a004c12502ce0a5433982c3024a581408d81130232192c3ad92450cba041c0048ed5139a080411e82590bae5b8c0b7801500ae007c039819304fa42f472595730f960e241ca81ab219a3c2c87d80a907ae17d411b90fd0b6e43ac221803b19ca50ec291881d10421f9c413878111020a246c6812b0c2e3b2c3fa936884fb041c14e966322d9080614a867305860494b028009139a16dc08c8ed50236044c3ad865d020e08048568249006e3bfc82842018b6e0a7401c8249225d0026083865d024a046414a86730586581415392450c96044c324827d2dc6175c0b7801f0eb6046c03985b70b9a080402b801505aa002495a8f0b01ae0bca004ccc71d2217342db83d521da495c00490bf287655cc40e881f1042110c3c18d930f0e20fc4408523298a179423d861709c2088c370944c85ab041c7488f4c840308f43ad81071dc2392c3e581ab1e163c5c1198200854f19741619245052a19cc3248125023209f43ad811b2dc601cc00f85d702de5814089864b1aaa3d44153823d0eb6041c16a8e4b1e160bce0d587ca854f08f43ad8107053a00e48b98c611c9611443e5917b03563c2a100c29d040109f615385cd0b6e581408d8113020e102c49482f31d220cbc1248d132b0e2f0401b90ef217609f4228904f174243b40588f0b13b2387a197c1071d22344c85542f3ac0a1d3c76d8f1d1df202c495a8f0b01ae035458e87cb006206ac1d1947d25d2267a16accc522110a9eb0290b51aaa017c08382a7053a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x526c11782c3280614e4291844109b2047c1d99693274e4d2471e86df0e4e353c20581750a2e336c5518cd5163e1d8410b859f832e38620baccdd1a662b0c6939645167102460b683a1091a13141b080090c4a18b41e2860f070e0c942cf85a30b4e1afc2b28dbb0bba102c6cd89b10dbe16b41d286ff149a05d435c8cd719b633740488b1e8d730f2440b88670d722f7c9eb46b99a5a34cc6938da7167116b670083b28b3f05b41d0848d098a0e1c18980090c5a167c11e80230b5a10dc35c843f01ae1b9c201840b11bd1ae611e823f070e0c94b4993a7124636ec49e89490e9a43d42938e3d130e24e22cfc16d07421234004862b0c4a18b41e286bb0aca16cc6dd859f01ae0ecc37c89b08b3f002433793a7058619c495b8e4112b60eca262c0090c56189431683c50b3e1aec2b284c51d0626c41cb92e107660ebc18d89868b3f08f4120891306ae0ecc06b9692898b16cc2b284c51d0515964b49692898b490c17cc2f9075d12360b683a1078a131411782c300125274397951d091a15942c3840b0b3e51a40f0964d0aa6100c3738ef50ded15962628009293a1cbc2b2448da56e005424680728a2f5a8c9eb44c5874205b45df840b082213141618d4f0a2e3bec1c345178012547445382c31a9e38a428b86b9080603e437386f704565de406680d30c2d1bde1db83b305da387c1ab8da12d251ae61e2801502de12341ab895b1c85145e9919467003e100a262c009125a107214ac3b70766374c14a43a182da002432e88990a2e18b431283a1293a08bc16194030882047c95f93a7269237a41c283b705f6120418384c48cd7270c34d43a1870a002416185170c5a22640b6865d0cd6102c2088cb70d720e8406b83b307861bdc1ce8e0913611bde2088c850dc333f427c43a1888a096c1d046b982da0e1428b866b081632dc2088899001219bc161865d11fe1104b4992bf274e1ae41158d1f07430bec24083a10b9e240a35cc5230c5618b452683b30d721af61f984f88d73183c35c86df1ae6248c9eb89488d7319c433789b10982100c697801f28cd19ae28b80090c5a2eb45e38a5d28e22f3228bc0090a3636cca8e816d0cde19c428b949d045e15942c386c30cd6078495f859f081519ae1d992a50aa5167e11793a72df638422b2c60f0a4629745d68bcb254e2f3228bc899070a05b432e81070a2e04246cc8ecf2a063d14094451782da2efc20884f9001205b4208840b0982167c4d844c587424eec2e790a8891b55cc9d3446b89f210421d0cc9f1932011c7ec42fba2d2406c14d90e685c701147e34005a7760bec2dd85e910ea21ec3c987dd0496001401f82e320190bee8b9829b20490836abe89d318ee145c3c58987254a0eca0b6c2c302da00249db806b04e208f42cb85a3083a1a6a0bace8b157505b608a8119023a0024338866f058601ec106862d0c4a18ac0b6843b02ea0f1437086bb1b7626c4101816f05f6168c1d0808d0c2e109c97083971b460d621d0cdbb02d6080c1e2957d131619ac1d942fb8d763234720838707660c946f34175841a00240b6843b293a01ec44c82fb02320024106816d070a0b0c12d8899090210eca4e86710cde19740ba83a1080a11ac56e914121c60b948f0446b87e611aa1d0c899070a0834004816d08765274161825b023213fc411417591320834004816d0876527408c866f248a0e84045808d080e123401884f9188605d44d7448d801208340b681190876527444c92450742101c27c816d0172002408c820d087618b435c83b3075e0ccc6f343a18c5a19c4337957d099e0e8427e81750d7226bc24483b2874301ec35e8c8b07410bee49188db11723c0448a416d80f605b449185cb11b622e44a284eb122905b6106811900120b0c3378671023a045401486e70c5618940b683c50d7636ec0b7894b02e602341fe85df138626ba0b6c20d02320024161866f0ce2047408a802928ce18ac316865d020e0e1444c86f701160234018856502da1014262863b09f2500c1d982fb0cd505b637b808b011a0024106862d058619bc338811d0232045401480310aca22641c294670c561894a4d840702da2b743fa416d82da12343ab82148def0e140048671023a045410688990dce18b437b806d10521f341d983c31aae0e74652482980120b0c3378671023a046408a820d0052519ca4d882398c61fd68b38d8521c51bde10680090c5a1bdc3e683b309f61ae631586710cde05d44d786b91c811f36a0184fe8def22641c28009058619bc338811d02320454106802928ce1974083949b0d7a322c8e491c122ce3c1c8e746bd82ea11ae37b89ae82eb1af42ef4029801218ac312862d002e007c01380290aa2535473c8e0f1a3e158c35d81751a6e1af44d7434d8d7a35aa106cbbf011a022c08a811d001201ec10686e1083a185c235834c8eb74604b4a90408dc3090449185cb086e236c45c8945127e24d230bc3c5083a00c44a585650429172e49188db06ea25121a6c20d177e023404581150232047400486710cde0b0c03d8029083a15449ec834d28420cba2d5d0f50b5633a2106c0090a360834235c5ff0b8618e2106c11d177e022c23580090a3654744538899070a023408a81190ce219bc08386e70aa200c42b2820d080a100ca4d816d15b23b222b2c19b03460eca106d51d114e1974262820d0c76) (ReplayFast.packedGroup 6 0x57bc92c8dd523c245048da82e521c511d60028b6687ef2d8c529836916bd0836106900711790836002891104761dec48186730d2a183c32e820d078a258435b8a1301ea1b7c975867d2a3a0ccc26c85ad074a4a9452683f718d230bc586848d0e810fde587873721ea30d2106c005122208ec3bd89030ce61a54307865d041a1b9c26c88a10d6a0ccc34788cb0c4a26bc1fb84cf08ea0ecc52683c3254a26c436f8b6f109a2112267c4d9023255f42bb83b310464a942674577874a261c267852316de2d8c5ba857716c1228611d8695041a13dc373c77b000a244448186731926189461b420d84761b9c26c877b000a244448186730c1e0b0c32e820d11961894315897113560ccc347890f08ea0ecc52683c3254a26c436f88a1185e30d4592873688eb0e9406b85ad257e158a106c23b0dce1364482877b000a244448186730586197445c86250c5625c44d58333121e08341d983c3254a26c436f8474921f529420285de9207192432589aa9173001411d86e709b222e2373c9050ef600144888b13297a1a3c33986b3132e1b9cb1746458212191211dc23b0eee00144888903070e0e1420ec691083a19ca481c0051222240c485c6950701241e61393e1187d240e34687150d2625646d548f98396321246fc9771bed08361068b6e847708ec45e48cb94ee31446149471189522f60028b648feb19cc96f8f0a8f6331a453e8c672c822c32185cc2f186629ccaf28c34852708844bd420d841a148c241423b864e0e1c19383b7075e067c1e1822b05261dec96f86730c9608ec185840a84770a4c3bd867325be08ec36dc6d9080d185e05c80308527001448882c30cde0c9ca6583b7075e08ac0cf82930822102c6a78143070e08ac36986db07020e5c1af820b0fea5a4a149c327075e0edc0cf822b0ce219bc00289110586046408a808b011a0e1c3d8838102d6185c14989610aa222f421d815b1bcd22f600289112a3a35da45ccb6f16c657b417540059ce2001245acbcd178e14d457948a7845e047a426c9c10a622fda422c845136a43d45fe4845908a2eda41ed40309f120a610180bd12951fd606680d308fd1e2e1ba90c08e175d04201466b8c52188c4b887111361146e2e1869a88ff0f144a58031042a04e41af43a1880a0f6a140c5c30cd503d635b8a13135502465798a5d179a2dfcb098bc6801329745e68b9116fe2f1c0b1960e800b024428d82c300121894316800505025274a4d822f200e13c4a01843b0882047c1db83b30dce5a4c33780f511fa09c41fe83db125226aa140c28112521e2c04880090a3618ac3128c9309b225c4140883d000a18b432e84f7109a0edc1d9831d15f60f0c70f89b10dbe2eb445083a08503002428d862d0fea0024048851b0c5a18943c5882909b20014482883d0c5619744b8884d076e0ecc23f831d0786387c4d8854f2b4a1b7c45a847511420a045de944f164e33d43858cf691431c9c87a946527a2228223ac54f149a136423a8281114e1234593814920ed22d62b288fc914f0a04a278bbc88eb153c30783c908ea204444388a105d60ed483b814916ad2286307848d0ee61c1c4e0853316a121363bd80090c5618944b8862d01ae4afc33789b1152e270c19983a50b5921165de85178eca4d9a1d0ca4d0c1e11d430783a1266a51c459c4475949611d21fbc3f7248911d617593d715cd0a065558aad15522acc6708a42841b035c014d3a71bcd0016004851b0c4a18b4048860f0cba1e2c41e80052d96324c26c828113560ccc10685c90c96527411784f1280614e401484b5022a148c1d986df073a08540b08517163e2a8c66e8cd519a6085c0cb84751c31145e28b8bcc908716e462d85e485030edc1d7819f25d23b5a106c0910ef61e2c004851b0c56189400296cb12e2324c41e862d0cba26ac199868f09ee1724325811d0232045472a8029096a16b41068823088900a6094828119323942002c51b001218b441c83070122146c3c5883d005200243168625200e20a42028905011a022c161865d0cde047408c81150fea26ac18e83330b920f6c4c494a704e20ecc46283370712001482a483d858600243158625047e53547078971136100a6004851b0c5a00a441cc3af07862a5a014c51b01221e2c0048441087618b4312900710521014046808b0ef60b0c315866f023a04543fa802912e226ac4b1827107b520a63fa8c9290470e94952854e8feb248c49e894928e2236a3e6c327152d1e2e004851b0a9318b414cc32705322a5a28dc0090122146c6d9878b0a9202fc2e186cf1dae3a54199828113611e2e3c58411177d1e2e08c85488e4f299c5db8369172d15265df80090a9219bc04892bf0822170c74a84b48df32fbc53684e317f9152608a811d0012146c04886c50cba1be4393878b02125354094950305021524728478b8df2002433780910b863a546a04727864a532c42646f9977e02340458115023a0024337851b1b66547445380910cba241437c85c3132e3a547e886e70806101c25a810902520a043d78e508df336cca8e88a70b86265c199847f11f63f442a894cb038e20e44c546f7825e055a35cd021053645ba2d3c755197113162998531160512364e081f1169d0e8657e8bf1176e2ff410d81f1275105d65ea816d8a662bd2048c16d0012183c1d0848d0c5a18942628091293a)) (q (ReplayFast.packedGroup 6 0x4972093cda3083a025c00282c7022a04644e9957d2d961b5c19383812826049c6358d4113861fa42cb85a104da1a8c16086f5052d1fa603684012a7605cc592925c824f1b6436b8acf0da251bc84a952d0fd2049c34686930f9b257c3e64127824e2a8445f83b6959f170c5678afb152d31de22684470a2231da635cc5d2d8d316e37a8daa93ab16a44ea4c479a0e0bac6674c37a33a0c348894b97972e100261ace1d1269107620e8da29867395c22346dba246427c18691a8883b107436d4c2b8ef611d2604c93d1209301e0248e07119d27be4f78aac947316ec2e792968c2f012c0ea81c9147110c670f85a508621d3cbb645a58746169430b4bdf89e642525d2d113207a0a849124b9589d6298a593c4e914b529263b68a48948f1684983865294530e6c1d7489d800a18da3e6cb3b0acd180e0a6814b148d107620e8da30dae1f3423ac2c5271e0b3a20ecda3080a01b408a811d011a0c9c1c0841d02e649bc44e8215026e0694593441d864e0e0404681151b4601b43018ba3172a140c6a0841d12961c541a484748c070c9c1c08da3200e023408e811502321f340368ba3172a140c30182c108fe0a2c1d64603972a140c36b86d1069217749a2821524ba069405c860314524d625d1c005058d0d161a28395042911d600282c7075e11d4145817317060b023e6c72b0f992e865288ba11cce1f4c3ed87930f52031481189f120192e86528824c972f4b844bb4b958cb259ca5c1cc5d2ce50b5692e82d48a0b065c2824aa788de30aa4f7c9ef08de2a9a0ecd25d2689073e0ec81cf04292dde0ed976688ff1adc23f4b698e4e567c2368a2496c3075c0e5821496bf1d4c7114b5b920200c25abc63b09a6101426b4901826a24025a8c4c9097e101a5a7d26f080a36e23a5c7570e961b725a4ca5706c6296a2fbc7210bed2d0e7978b7e967f41e4873830d2321287e2e18a130e2218ca50ec4e914d927ae50f89eb09c6287259dc26d07b50bfe2dd93e5247d04e6b378681016f04e409a80b705fd2cd629c9480955f2a9c557846d155928a600e854e8c0f28a4a5b46038c06181a593cb1b11152c9636b86d90d6e0f14ad58d411386095493793291cb20d7c2cb953f0dea1a8a590d57914a52c765c28b8308da2e1a52aca55161f2c3c58ac3752c312c3e5a48bba961b36ac1c04b0592c2365a57dc68d12be16b257bc6930acd0f6626f83d895db37445ea4ae38c1218146a04adb92c20e02567c3c50d6e284a38ec71d0c6d2a3e547825a94a3011c5284ab78e764f5a559c3c51bad2aae39b84f8917b22f45de4aa98d6e252254ec5a10b3216a459a42db89f249e416d8db8951f51bc3104a8195022b6c5714a8189be2c82171c04105c5294601f80431f99292e3de83b294534a2caa547b78f6e1132512ca61172a0da45d849d794a22cca2d6c7750b5927562cd863293a3265c22249cd92ce11a24e0cbd713fe11cc5ea471d8b861c745098634936b38ec5db49af80324c2a4d3c6911a31267e57b8c6a8e93007c3a4415d8b6e05724a7c221129d098613097248ba31d142e8418d86e606324cec0051a2905562df81548d9b1db436645ef8d02267a079c0f30bdd262e3408dec8a771de429d497b92f626ba266c075099925ee002885a92db18a4311800510b616ca322c2590c89258e00282c492bb08646b1494f89ba5c123f9c6410fe515662758558845308a47154949ac0e258a4a2d25d1a9d24fe5148cdf19c524f6a158bd4927325642ef4105816a04123dbc7b7088d24d6793844692572edc5c2836f14cd1d969bd876519fd247e1ad960712952476741823d06ad246ea10812484c310141304917976e2fec1ba8a66922727545bf47058ec21c12488d60712d9243e4eb890f151a0d8c54e490f86d20dbc643490597aa4f845d7490182720852466d1b5238240648f191cf12024722465ca3d15da0dbc57848bd9b3e29b245cc72711432ff45338bb72c3a2bf2447c76727a507069ff81c0909b1d9ca808892908b18ec26940798c7612ec03c48238a6214cc5a145758eca4d942ba47f189b22adc58a8b2c8f63579c540961918651cde56785628dcf013ca9445d1847a1d3435d85f68b5b25c438885628b0f01cc95b44e1819a034c018430b86160bac3d84475876e2cfc1d7441d84560454045808d191105460a8815300610f2e11580d7023d0b0e0b28223160a0524399928e84771db41e5420d9362284c2e187110c710016002820d16ba2d8c11d8a5304420dbc1e48813101e1fc4161847516e61db42c388cd0b5a107223ac00516c608345ae8a5306de08841e4880f0fe20b0c11d84e108ea05840b186e916bd11d65ae836f04420f2440987b92add0b0e00282c308ea2d6a2d6c76d06de0884a3c4587800a1364276949b16dd138600284d9293652f435a80ca891b223c1db447584b2353c765924516d110765b58e2916bd083645e8475083a083411d82c3000a2dcc5ba848d16de138429896c889c3136427085d116d51236a4d822f0b0e123220ec00512221ddc20e448d800a2dcc5b184d90919097e01f825e891b294c1ba85ac88eb22f424684d9041a001444c86e708ea2474106800516de2dcc5af8a530ade2dd2373c22f0b0e16b65b18b7314a6253c5b5457783363a8a246c20d0476001424684cf88222d92246c2c3294a526c002865d1132) (q (ReplayFast.packedGroup 6 0x12ec450856f0a46524c0f842d5a5e605bc16a8d8e97872fbc5de8c032e3228221cfc6730816050c3a8428d851a2acc35d839f06b12e36002847496f72d8cb4f8b6e89670f842598c9e8adf22641758a5b17762ef42b78b8e91cb23948ee4a99a3624eec86f4879a1b642e486f90a91dde437239fc4d900490d8e1b18a988bd34bec2f4470b9a8a0df2267c5bf1b1209321bec73f16f50af665b826d02e61c2c4a54025899e018401282bd0efa1b7420885c3171a216c4b88bbf0c4a0b3a15ec061004a1df415e948f059d0af601280610efa2c4c339429586fa0af41254025804a018443c82c517860c64167877f2e664d7c931872f03f207ec14a889900c20094162831918ce31fa5e1c06110f20b1401282b3056a104445382cf0efe5ccc9af92630e5e0ecc0fd839306ae22645e18c6788222ae261cc9fd01822bca5d1cbc90c2a2f3255cca5d09d62f2a4bfd6391795247e656901a8fc746ec8f491470fc63eba265c4cb291921e60128061058a29f41678319845e5bba012c061004a0c64167822f02265d6422f969d0c6d0c6600288f52e6500962088061058a29f4167948f2eb2117c3a187472b4e07841d9802506324ab4028938308ce21e4ab980e1015e0e8a43cd48f0e8a117c29c80cf2be6247c55c96ce804b01841628a7d059e117c0f0948f0e865d64089822f078e2e8cb26802512fe1e6c165402580c20b1453e82cf08be07845d197590766104403082c514fa0b3ca4787452eb230e4b7b802510f2297261cc2cf020e0b14154855707260d6444c87cd2aa12e8e03082c514fa0b3ca4787470e8a117c08984110552039c06a80cf087a49745d182c12e4a57c4b7b8ab900492e8e03082c514fa0b3c06780d52eb2117c0f083b32b4e523c3a28113045e10442ab8393051a0d64694889915722e8a1fdd72507f52df61e38280968f0b1453ec77f271d29e61538cb694e348bc88f82a1208128566398bc6911b09ac16247bb97962e441b38b7e8abf00c461c85b288972b4c018428f851e0b02030c061099d0c6e8718e672369098e53e8a7914fd08a663387bb14290246aae8c3080c30244114806116fa1a54307841114ba2f1c5e68223168d0186114809104c629ec5be869706361a540308333082229745e48bcd0c2a33b218dce13255a0092131c0610452024413183310635098e114806116fa1b14048844b0d2e4ab4131444b9f5247848a091b50b9e0ee218dc3070abd098e18382631f064eec7d94263860e098c8799209229616fc14e805d2d6645c4a848107015e37e48404263860e4eec13142c983b6037a131d123216601742de803b111a598c40e8825020e49443cf82c9010a0aa453882630636112a62ac6bb06b92df6048822908225bdc183833116f90fee71483fb1e2217641ae47e39c2e556c3f144cd86b213341ab4ba3860e3ea487191e123c600948998a7b0faa45043c385cf1992473a2afc2cf020e2e8c62a8fc322b6157c9044c55854216fc7b296b51fed2e8e7c190f322463b94859476b8cb22d72030cba3297a1adc048869725d6001442d89030ef61b141148061060e31545828411002a094c3b54c559746024434b8c83045231541299353006631aa641c2291746059c0488c55a97a1adc362830708221dae99b865d0ed52e8e00282291746315263fc411178531f62088a5c98d70014208865d18d63f047d987a11f1531ae52e89fd19063eea5d1cba304524ab492c84112ded317e5a182c098ab1044b7b8bc39f52473c80c810b13f92e8e0488229060e1044b7b8b7da1c64eec8da4b5d82060b025a4c9e9140e0dd44fd4b439c52082c96486bf06b92a4616082c4845308a44d44a7b85660b1243cc87915220a7453d4229845252f435a854c8d87158c4bb86c2964f0054ba74b258d760d62590c2c5059e03dc1604afb8b7216f48f44acf807601147b64ac3a0f6418c14f8fca957f076c54dc3c71289287655f86151585251e115811e860b24041824945809e3a1c0ab8113023604ba447c0d500a921e6676948890030b1407b83ca8b5f25149a242299352024411495950d2a287430a84e914b614c44a392d8845308a4048854d13661c9a114c0910d2a56542d78a1d04522c9a2d7d59514ce2ff45db8615044259dc408884d110e39242d78537074a2bf23ddc46f18a91dae8f08fa921c616249f1913281231044048473f96fa2d2239dc0af0ccb0adcb2c4267a2ca475414e90de84534d5c40888870e7e15aca41409196ca2dfc048940f18c62b3c5e58a5d178e4964871876b044608a45e1946104cd0d961b28b7e86831854332873b111d099e93c8c5f149e2e42114cbcb16fe08a45d640919226503c048865d000a1dec1338fa921c6478452e85bb2bae0d04ac3874b85520b12133d4bd0d6a3a6a048c9130d8a503c5508fa921c6478452e8bc71792088c13383410eea570c16780911a722efa1a0d14116fe1d2c9758b130dba258435a8b91178632f41a08b05100200843dd966f18be062a133c03907be01742e7887510f249443ce82671536020a567cb4317952a8652e84e9178d0d9652e83651721266648083028fd32c845ae47cdab162f5a36bc96708c508065fd8473140d07c60f8853104010b36a3782cc824f049c1e3c3c7058b2e8c16244998d6e1f3220ed237083a129c24c441da46e359c4cc42c7a5e6) (ReplayFast.packedGroup 6 0x3f455245d58baa39624c1c77926f925fe085927c92db2d5429985371af519a63b48668929f2cac2968d0483b307642054943807601147b5493583aa2c9a481c34319550406232846302025b8a47ac4bb268920a66988d2d08da345a32dc65b0ac503f607e8982904748ec68447e388d203f44c947cf8d56398a3d7cf2b29d911ce50d847319351d862748a868eaf13c41c341d583aa072410a465b8c8a196a3a8c0bd0c751cfe65b827515651cf65c88bcd15e625fc52e45b19942149465145078b620e121e0c3c10a0d1c060208fde8dc31d343a987570e6d02de05b83008d7b51bc65b876a87b32a044f583d908e62a3235dccb7080d094e00c80272a8e094a33dcb3308de2cb22f4c05d0b9e17a2335c62d08e9192629b8afc8a4f3bcca4992f2898f50349e043db998633042378a228787208c5a08d52873730e45b2423b975a2f345e389fd1b062f02106d52d0a4107fe5ee84890b6503fe29982ea81eb0a74832406180325592003c0070efe018411d852701ea4d7c1e3820c81eb149c030800510b608ec003839b2a3a07fc07f877f07660edc1e180f5266d0e6e3bf800510b6188c33581f3098d09be35a95b28477001c03081ff0a4e1dfc002885b280618b4315862512e2324c27883b70766240c4d583c30ac60f6c1cd82c516ba09bc1fe41ff89ea10420f8cc2914ee2c246289641189d018607f94210a4e03fc003800510b618ac44c8a5503e224d403040ff81fe07fc11d40ff83fe149c00380050cba500c31680ff004a27d44fe89e91412085c27a84ef140e28043b095d883ff149c003800503fe037c47a942883ff001c2938441087e18b4a0180bf03fe2eb45798bcd158a292c5e241ff800e1dfc29384410afe16140ff81fd000a500c077843f09de102c3a889630fca0b04201970f073625da2d5cbaf177e2f6452f84ef129e2f42293cb47000d018644c83c514aa1dfc002885b0c5a18940f88ab30d76250c176870106ba14e4b0f4007800e0184293420d8ef61b3c1064061800a216c030856f878e19ac54b456d8e2a12d2293c00518560182215c00510b61924325801c855f1dec002885b0d1a1a4c4ac8672800f001c030831d1a89001e1e382af000d10064818672855f0184002885b12061cfc34a8727055e22f42988227289a1b7c25a8024800f19741838331058a0aa46c090d92152001c87343f38fca1b5c0808400873f1d9c215432f9a2e28dc2378d2c85f7001442d89032ea10abe4fc89fa851b27ec5028b4b141109f60608a411632290c1b68b28820b289c66b40ff820a1b82030c0ff09fe018211dc0050cba1b8408289fe83e3001442d942111321894592413f841620a207fc41109f209f407f4105820a04fc0858fa30f5e3e2209fcf5d202200ec09f8fec820b3eb4085901a81ff0f1c08284110ce219bc002885b03e2041407f865d04761b841e3840b0822183c39f80050ade0ebc14685ab17022f6c5ec8baf0ada1cf2146c6710cde001442d86250c5613e41f98d730e6d03fe1e38105082219c4337800510b603fc0f8c7190c4618a455540ff9ce203fa09fc5cf055d03fe32e823b0dc2102c00282c505522fbc07f89ff127a042c1f6832e81ff1cfc082823b058a0f1c20584110cde001442d862503e20e9414682c1040a082c07d80ff12de015409f428d88224d249798445039e33f441e41f1858a0aa418383c70cba0ecc59e81f1051a0bec2408007277642a2146c62b0ce219bc002885b051a0e6c361867b13610abe80d8c9f202108ee002810511ea102c208873f0cba0b14157823b1bbe18b45c98bd914be2f54b1a8bae84770b1400288f50c1e0e7c1d7856f047610fc5ec8a5f175e2f6c2938b80847749743de823a8adf2fec5338bb717fa2e14293d5d70e7908ee4c7852704763aaa293c5271406360c5da439f858a19bc002839f01be30241d297410f9e2d721cfc2c5078e0014b3f88f50ce219bc307843f24ba15bc0ed81cb074a036406881430f9e0b04105813f827e0e7a2b7ca4d01de0ecc0f887bd080625dc36f8bc3109a26d2289cca90e2225dc4b6439f8d7a25ea157d1b723ca3eac16a9142847711bc5044231968608c45678aac84630dcc1b78cf8820b00142058513020a11d416288990e8e317a082c40b08220414b38873f000a3022082c513081608ec22381050c9a1174548410584761134291873f2d92197411d8513137604141548bef0fc64d4c2b741058822001411d844d0462144c2059577055e0e7c3bb8c35107a33f41fa8105039d30d64dd8447076e339c05c8c348a2703c411d85132842111c97983931c8d144e20584112ce2144a5f7d01b17de4042370d1d3236244fc3d790168a27001411d82af0a261cfc604451388221134223823104b6550428982b50dc115be14f856e9423312c622846f142124d61788958873f19cc3248447073e02e449a439f88160abc002839f028633f4082821497df001c7f646e18dc208525a1cb8919220dd45464acf86e22b922b7d16922be44ac19acacf0f410b5601d87a084772e343a28747058a102c11d8a55113238a45a183591b760b0417682d484770014205873f0ade297c5ec8bd518122ebc11d83ed066a2f422b7cb8d08160b143bb8743004a15bc0f080d1088613e4b7284bb1e8e397c21c456f971a102c3bb80250e7e0ecc27c81f19c52)))) (q (q (ReplayFast.packedGroup 6 0x56e0ad88db058a022c1e38119023a5b841b4818904da1adc0028557011a1e9c1b0811504c2069c3ae80bd0b4a35943a192eb143e1a5c26c8405125631fc23f946f0a4643d417c436991b60d8424c869506f9098601388db02b60b141e3811d011606241368369075e26ac217840304c205cc4578b1a86d306245ef88db058a51bc013815b011a022c3d38119023a153423f83690a4607d4a95898888ff4a24002855702322e548bf8b7a86d3001494682f921ea299c5fc8bfd1c9208846df42f9ab462ee20adc8db058a0f1c046808b06c2047408a836905c2351423f8e2909321b0c0ad82f105f11b0e162808b170631cc2dac31d2a7d056e46d82c5011a022c08e811506d211fc32b86c30b6a51bc1b08d45078e4a242e18697133231cc1458b13000a023404587a711b61fa408c917f163a24ac1b083c7058a0da424c811d022a11fc04d82e1020e13640ad8c7f0a462b4c12290f5035e186452d814b15151b0e2d9895f01f5126635b8b450d1a1a4c202849886d30df434a8189800a567c046808b0f4e1c9c1fb82c5117a1854298818914b61fcc87a8a252dca15320c4c37d011a022c3d38727117a14c4002959f07ee185403d822309d20da45c7816303121b0c0a48b9f074a2bc21b4c4e906d24cd4577947107562e7246dc361047a090446d89231a8a3b42569cb2915a6155263fc44d16b90e863a783a125d52e56a53823d0232047408a80050e563a94acd85ff260e04fc5ca46d38016015c14282a9256d19b636984fa84b3059410b852d04b2052433645fba5d62c4c58241f38e5207cc6d9951d0bf638d43f1c5c30bfa12d2377c7e329d917f62fe86ee80fb003403e920a98e7009c00b828b119d2d7e09f8b5f06b931ae47b817d2532000234ec5c32b1a58246a0869c98d301ac049432d8b760cb4a7b41918b760cb40c84c6786fe0b7244ec66319311106220872f11392be608a8af892f30124aba9273022e25e2591d015238e198c591950c98cb10148d88ee92359317e82690d90946438230fc38718bd0f3630f83cc98bf295456e84f924b13166b92800691bf130446f4c51897e0852627c3fb1b712f7601f8dbd17b9312e265821482a7054c02a48c3840a067c46142818e520a0257bd2a32926516236ec6dd0d2e25c212cc19726dd042612c8109047a2bda622d28900492e5e0ee83dc8a23001404b43c58efa25841e2900708ce4df4bb6851126522e5c1cb8d448e4717fc3914c3998721dbcaea4c3997f21da45fd4c3589da088c6be818a928b07744a24c2f98564362616c2a121bd30ae75a90109703459480b80a1159d2d765d78a5f06de2e02385c70b14a9194e73686531d49267e002899f16ba098a60cc00511f6111422685ff1d492a2e7e48fd3053a3f1a171ca5105c5062611181890f72218c2b983cf0ede30021b1c363151530560948dc71c5a4fc47424c09a3ae46dc8ec849b23bd2fbe04b802497bb00fc91f4bd18072530a5e1c52f27ad1f363e68b66972b15dc10a4b9396c62dcc529956d16dd2e4604192f91b892d76276933896ab035c4a24b4b948a4e1459846438c86536a5a3cc0f183229bca388c148a6b45647df96b522290c2e29a830a968730b41758c58968313e4b3a84fe84c7001413144bf897e5232134c5cf04d117aeab385ea96770a848ac4b298a9e31c42aa48c391860b0258cc5bf2c5231ba584c7790b05263e4c78b00959f475480b820921bd0b1e16386bc955b166473c4aab847a01dc0184725a36e115483b465b8e4a1c6468c82bb0cb51e162cb878486970aec1a54aa98dc2135a429cba316c911666328852872b00141ca42518b2e09421ccd32905821dacb32439588b25a920d1c3ad0732068c0d383951d3e4f72553c74d0e86287a548ca91178d2a9608f80f7058926e69c58ead13724e2a54bd113244a0a748be45358a6a2baa548cbc50a522bca543c7b9109e4ecca4a95c89497187c5254a2b8c3e2a1c10f8a2a8a6b2dd429a8b6e8ffb1ff41e44a8d8bb2100a543c61f14962ab21a6c64b0699285e6348d91142d292e1138d6894870f1c71845138a261b64520c1270821144e167866f0ce20f1c5208513024e102a520c3c70ce20a023acc2eb0eb11cde1e387368d731ae48774a37954e30ba361c6e50a2d19264e586c2898b12848d941f5898a19245fe401d803a25c40fa4a278dca3332511c74f0a3d1b763be84f50db9286e1f789cc9413102c6a78006932b16ec4ca4933900e0dea20ad521082a1b543678a1289c70f14271440d926626aa103c2070819107626c841c8c6b001431a46578cae2cea302c37f155104ee249813a851f03449cf426f8efa09ba07dc0fb051d0afe30282be940b08fc69d494190b600144a04551803e1542501c22b1b85246e56c891a80130d940044951847a33aa03cc01500f1138e3bb895086a309041a8440d83f21032161c4e3058504ee09d8d5e931f2fd42948bfa87e319644c780fd87e203f23a8c20304161d42500d29f251654324fcc13f06b5264e7798992891f1a2c2478495086e0ae409b42bf857e57a24c9d4ed132619645ae801f04ed1b863a286e093eb240417e44dd89ba2fb426f8a6a89bb13745ca49eb89ea2b82239c4731939040692e8d4f020127a69378c8a936b074c0e3875481fb03f423446ab8d56058c44d48459c0a3934422498f8062) (ReplayFast.packedGroup 6 0x6464dd8b6682b70904b2e80b92b06166c5af413f820e046407d89bb011a09040458115023a064448080310136056c775813e832338b46e394e11d09056e8f4901d04be43a209fc13f20360824873413f8cc6056c09f901282b70b7c12f80c521721eac442815c827f3f640c88fca812300141318915012102de0d381a5016e056c0468115023a529c4f2811901165b8411e8005058a155c136819b04060d3c09f8355091a262438d83af05b2359430f84910a8e1014218419b842a066c0d1415b834a022c13b81a70f0902de0d281a7011602dc93c878504ed02dea53823d023a0454045808d120200c40ad82770b4602da0adc11d02e6056c5a741a5a94e08f408e81150116023416281e5074e0984145890100620a3c0b981a5169d0a3e13b85a306090a2e93c87150bed09860f281a7058a0aa453d80fb2512046413084f904ff1cb44c14261820e5d6456e901921c6459c8da829b0b150796046808b034e29ec1838119023a529c11e80fb022a00140838577042a4a2418e83331cb623bc13b8337129605cc0b5809b2a5a26ec5888ba118bd069e162808d29be09fc2ee8407023a0454a538119011a022c11e96e104fe176c0d38577042a03ec15980050b2e098450d828b137609b40f287a7020e13cc25a8d37170231dcb6c41a78d2a069c5a2428b8bb6168432d959a84ff0acc08e811904c20794046808b0f4e529c11e80fb022a001413b82e1093200c42a8827f0b323a944dd8697168d09fe04d8005020e16cc21785ff085226ecb6c8ace84c30234045811d2dc2529c11e81150b4616a42cd93b704ee32c415985770eba359434783ae84b343a47ec90db21ba198c6fe41e5858a0acc08e830701165b84a538115011a096458281e50eea168c6e5827684b30014046808b022a047408c80fb060e0b1415992cf0f4e529c11e874d0e864bac38a8a1f1526136420289e5076e0ebc4dd946f13120e5c29184591a962cfc5a182630cc60a4c61841e5847a2c143ba8577290e1d7405b41a78ada22420d2c2f1115e123a0adc8af0d1503ee046808b022a047408c815b01f609842e58a55000a5bb444c94e706c2069452d81a714c61b0493c817312920b4410a88af0326066c5328a3d0dda4e54a35838e834f00140ad96ed034a29ac52d808d0116045408e811901f609842e5889929ce12bc2ae86a9058a0acc13690c3034e00c44a589511afe28f453293950dda205c145942110ce13749e68da7122d069e53581a7147a07ac536861503ca1904530828f284107ae1d58a54834f009c52d9395101e069c53083f12841069e5358769077a190443794210dda31c453241a582b6430c162815b034e2eec046808b022a047408c80fb04c20014b7681a503d6088c10b891715e24de42488bbd080a13bc30a946f17662ec4354864103c9069607d80050aae056cb7681a717761da44928921011a022c08a811d023209841de85cb14aa0c1c44c8337034a05844a58173027e2ecc209855d09ca1aa4a108c7108462ed45d881990dda190498d887310e2202c42b885107220e3c28595c9090a09fc4f883e508a61e249fa86130b2906960ad85cb0116023408e811529ce08540d28a5511320d8492182c504b2123c5a74259811a022c08a811d0232056c07d8261034e172ca738215034a2ed4376819b15e201ec5d984dd04b1069e046808b022a047408c815b01f609841de85cb000a5bb444c836106ea1dc40d38193040606940cd8bf51602156c37693951026203c4278809071e0b4493c835b17da1a9c35f816510de4edc3208be328de0f8c26e84b8834f0dd40468115023a04640ad80fb0b960014b76889929ce0d8410a894b06aa0d3c0b981a72186155c30a89f918062f6421393cd09ba2fd448b85250f15069e0ad808d011603ec8618899023a0454a73821502e60d3c1aa85cb1296088400296ed0ee20dd408c826114aa0d842ab86a513f2205c209880d0556300c17a852313060eac0d342f586ea4ee45fa853b15ba1e2a0d3c917131e069c2168be285570014b76877104421a9440888870dca1baa130c26117562e7c1ba8a5884c3172c52a80052dda2264a73836105da2e6c10a83a706aa430c2ab8e1f13f20e8c20986df074a0a2c1558bbb177a2ed41308af085570dd4b478c0317ea2c0430a8bc28517296c5368a65147a1854297874084c31da430a852f1151069e320846d0df503ee0ad889914aa02341b082ab0116172c018828b01f6069c601826117550a2e14582c484c329ac5dd8221000a5bb43b186e50d4a204444386eb2185069e046836102b6226452a82ab0116172c01880fb034e2ef41b088991c522ecc354855d14aa0014b7682c521861854130828b03ca2e7a145cc7305160bb43a9874f2c190986002863d0c822c845d880bb1175079637287692946228c38341a7800a056cb768769011a0d8444c8a550556022c2e5803101f638a408c837514da298c35482c5218618540d38b2118e609ec05d8a5905ea148c13041a79c52298c2ae83bb0ea618f41ac82d105da296437294a310e6203c40593b103ca0e3a07dc15b14aa001434880fb047e2c8207dc2c502b62954348808d06c22264155808b006203ec0d38699164909862229420834f056c18e8a5483130014557415b91b60b141e38361023a0454045808d06d206240ad82e10061)) (q (ReplayFast.packedGroup 6 0x13c06d81d1078e2b2215ec23d05790aae11e8a02851f16dc259428b92ce0fca131d7671089098611e873e84bf08ac4b94079804601e207ec01501f9096610584ca831306244f74253844613a41e74239930a2fa2104c6e112e213f20fbc0030129079e5ae86952841079600280032701069e01c80431edd06960d291130b7243ba0d2c5bb0b8247f20d1c77f0ce61c5c2c2419b80ba00ec2de943b0b9e20743d0956309a20ee49288661043e293c6e64191a68e49a40094187814631bc0f385f305422f742978b1882c7017c01c8bd1247e22cc2c0832d043e1f4c3b495172e69056e08c8096828b08140fe81e2825349e41a88e2881f74ca43b595b50731031e315893912f503169a28358818720c469240b98d8a0f7a05bc2cf058a193c160409f878e185a04ec005143a29d2048ca27076902364de8bd48117118c15f84648007049c0014013807e0a6c7014003800602dc08a80050ca60b12001c11901f602dc00190172022406c80e86631fda0b949448fd88007046407d800300264a244dd4013800603ec009808d0116064457d804107c220943ee809105424a249a590e681230f1c08e81150122090c6ce830713ca352a048d28921d1022e07d8003023202dc0488041011647a43d091468117046407d80b70006024457d804107c2207c3c381070542022c18392cf21ce437c854895318c2173c2b4844f0bca1b1404f80bb0c16188421c844d117e14fc1db408b80060a84046808b022a047408c80fb016e004c1e3809115f601041f0881f0f0e20741e9823f020e4a2487390df219642a44a985cf0ad21794362809f017600c4090809c813f03ec86f90e702320014083844704b2264420290e2813b009c09b82390cf24382048cc2b25124362001c11901f6004c05b811d022a022c0468107012202e4001809b0146027c04e80c315f60f8441287ab018e04a407d80c515f602dc009808d047e022c01894570232238c08e811500f6058c381814525e6473459191ca828b2e6c1d38215028a056c0b081f7102e0f245398c0f028e061a0b1c08d0116045408e80fb047e03140d788e307662e6c5b1821507764e54407821b02c21e3a0adc217043629ca0a2c3bf07763072094c11d022a0464048823f0172026c01880a3018a04dc097810700062bec1f088250f56031ca2b809d013e238c002812904a629fc9678c23074e085c0b183bf18da07dc40b94f1186104a662f8afb0f190316a7e8ebc818702dc009808d0116045408e811901f6024411f80b9013600c400191bb231246e4094812f026e41ac8d9928921b20c34632849d063502e60028107028a46c48dd91b9227206442db85cf017203143d187ab0f0e20fc44285e508f211ec73b861b0c3a1b142278569235e17c43818b67133e02ec45f830a817304a411f803d20d604bc2258c4c8123041c0488145236246ec8af91b90322057406188830f52031401e935320d50246050916522d244ac8af916b0b9e2272009c0b701f6046408e81150116023408382410122004c0d280b902b6026c01889011b8e0284742415b82b606440a2901b202e198c80e4191a36246ec33191b882b74924061414595f650d2061cb110186406c7f6901105ca3f62061d435033502e692489ba8027004c20280b70116023406180b9017b497416240b98482045408e83c7120200c408c80b90806080c2d180bd07260c744cc40c3811a09040458115023a0f1c0098119080a02dc71483ed01721d441c983c7023a045434083048173090410a8b9b017238a4546835c81730c14a7185a30d0a134c20140918122004c05b808b011a0f1c0028e6d022a0464120811d120200c4061824117360e4c05e4091a9de004c2028241016e03ec08c811d022a022c0468005020e069460a8901006202e410a809108762c845c18b511811030e480800516422e0c714830505fa166c4ce4091800a1c8a009c091016e03ec08c811d022a022c046810702b6004c0c890168027045408e81a50026474c8a291c323d2472c9249555139e439a009c115023a0694b368119020e068c8e291d5228e47341ea9249046a0194051955508a20964417882b0f0629845e7803f0f561f74009884110ea17b422480c310b2051423b83df0a4630d20d1c115023a069408381a3238e028c92490df007e0a84a678c6e8347045408e81a50232041c92481a2834b0904a7e80bb16b5068e2db8259007e0a8463792911cde46f20c8c2412036404c6e3901d1fda198c4808cbb006202ec80a415b812204fe30080051d490246046808b01f602dc048811905a2183ca77813f0482047408a8107182a2404018815b0482240401881070336064419b81a3095e169c5cd80b913ea3c4c43c41a38336068c87390db215216e450041a390fe52dc93e8c1e833746e486c96ab22bd06460c890e721b642a42dc8d0f1bca54320c8c87f296e49f440e912b1a8645820adcfd920263ff47f690111dde52dc80a881d01721e0c928929f1a1e12bc19b85a6827f437c89f91bf202e474c8b285bb007e0194050829b247e15e43e987d5055a1e0c9288787253e343c1ef95392892200c3344091a49203ec08c81070122437c80b91d32d564592048c11d022a03ec1e3808d023202dc09f830701160904480803102b608540b089bb00f6101c26c8191249a113497187a70121) (q (ReplayFast.packedGroup 6 0x47448f3866323c90a2e2ff828a853319bc14c81690c52001442d85ff0e321cdc39784350f5e009c3344299800a216c38c868b0b020a644c982c485331cbc38c8629000a216c2ff861712e21cdc34586490f5e524c16382c48517170c2304263941e00146e7420d855e06a6002885b0352083434686230e220f3a106c1a90b86001442d8263297a4bac6498b130d621acc35a85ff0c4a037c6f0820d092e0a641d0974105164a0c20843a195c258bc2248e9b24350a660d48263297a1ad4358800510b6324c3128de125d617fc06f820d092e2b84769420d83420832131c1a9000a216c3bd86cf0ada098c1e785c30c7225ec4b183a1000e09b414c43a1812e381c1d042998b861dec367856d0c72001442d826303520f3c36f897b0c1e001c2ee840b179a2eb44fe8225266e2132131c6cf0cfa15e20d4c2990ef61b442b685c3000a216c34689590b5905c62e5800680e30f9c46988ed02e201c424f88d480e301c446888ed07ca1c9a0b8c07111a223b40b888e104c6238c0d4841711aa12ec1f2849308b24eea20bc4a311e2135c1848d9d108e121a131c8ed02e201c446888e104c623c425188d50976124c434830d2775098e03888d1082e0f9497f88d5093e239a0b8c167082d036e2ff9747087e18d2038c5bd00e102b614e94f680e323b43a888f1082e013c03880ad03a23932038c4170cfe41640b8885b0266013c1f380ab006201c446940ad882e19fc82c817104c6080c05680da84c7105c33f9059009e136435f81db04c505c6099804f1c9a2ddc0e281d109c225940b882148ea3126c46a45bd895223b21f3c8ed0b7a171c47488e107ce1e0c40e94b68b7b23b447483e70f0620742de473f90b607ca2dec417296e4ab447044d7882e21a447383212471129635a86d504aa135a20bc417094a23ec47844a5894a2364473841711e223b424f88d50cfe0ccc6b044a591ce23b420b88f1094a127c46888d50cfe52bc469873f11d1105e476875d11da105c25488d0882f1d5446c88e90e7e234c3a888d511ba23b42de867f097652cc20b473f91ba23b4020873e8eab23a43a888d511da1d543aec4ab11cd1d5647685b911ba1d5420bc41711ad1d5621d85ff27de009c1084751894623b23a4c65b2c1212d472d47418e5212d428d44878cf204ac243473fa5a64a2c1f34727895623c2284c36128421424b7447238efa57ea38fd7350f2d09763a7825d0fc90ff60a183fc8e3b08ac00180d715491476001888e891700c4245851c8e3728dc50647178b7e4e8491f427d84fa27b2383ca8b053e0a8482546fb85361e522f1d3cd059d0ed6831907720e63f2c1da906e82f305e40be85e28def2eec9f08bfa878f1cac5be4355878e0d520d3c3c7034d0f3e1e383ce8ddb0f1cae646eb878e1bda0d1c3c703451b861e38b968d870f1c4da46bf878e312a356c3c711bd1a9e1e38af885030f1c14041f3878e07ca34ec3c70fc517ee1e385fa8d330f1c5aa4345878e0d121eec3c707b912fe1e384be86970f1c1a54587878e161a324c3c70c911a2e1e38dda882b0f1c20a4685878e24d20eac3c703a919ce1e38c9684b30f1c12c4669878e3832330c3c71331073e1e381ce84bf0f1c12f465b878e2a9a329c3c715c519061e3948c8c430f1c5b0461d878e38ca30dc3c70e39185e1e38d188c230f1c4d345ad878e16b22d3c3c70b4d17de1e388f88bdb0f1c38d45eb878e37da2f2c3c71c29176e1e38e1a8ba70f1c69142ab878e0aaa2e5c3c71b2d16961e38d4080e70f1c03945a3878e25422cac3c71909050e1e381428b170f1c4d64581878e25da2bcc3c7136112d61e384b48adb0f1c5094255878e09522b3c3c7129902ce1e380b28ac70f1c4f1455d878e27722adc3c713b515461e389ca8a9b0f1c4e1452f878e3a4a285c3c712b513761e388c489a70f1c4524137878e04da265c3c7115d12ce1e38754893b0f1c3564499878e159a097c3c7025d12461e38562842b0f1c10a448f857653fa242c3c71ab111fe0cb892688f70f1c6c54479878e3142232cc3b1ae230f2229c2bb0589032611080c888971d346b74449ad4a00145184431878e1f8ca5e43d3a95211620c6d47726ee06321b3c3c70976231219fc3c712f10b5e1e3869c846b1cb41db4169a8de0b12045d46f04b6022a032c5d300ca011c11a85bd07a652dc172942f2b5e4eec40e8611053a1e0c928886d0ff60fac4568d0f27d20d9c16b81690ffe0cfa217c66305c910b603d802483830a746d2419188a20642015c1af06de051c0e0802a88531f14424442780ba00ec2dc85cf0bd510262dc950c87e7048c0a743e58cfe52ba1f0c7130e3e19121e7c5c31926256425a43c9897654b21dfd4b707c216e487343bd80d63124001931e87771dec9c743b99a0e2ad42748c46876b17e497387eb10ed0e660028a68872301340368e73011f000c047438f80be2e421b4d6a526f22caa0d3c7552e7103d684980f520a500de0d39053006e3dfa1aac0cd038a252c642434f86fe1ba21a1c34313150cb6b6c800514210c6e19b893284af014412b4079803e01e20c3c5bf030d0c2e1e3894481fb008c07e425983f60962182c00308210bf61e38748840f081410342f98006102217ac3c70f35094e298825285e339a462242df80de2b3216cca2b0ad2292a079c00301e50afe300934881b7) (ReplayFast.packedGroup 6 0x4e2168fa9002640648f082e51c0e4502009c243008e0efc41287ab23c210b47d4801322ce0d4c300914105ca197475243fba3c210b47d49259020e375408c90e320320fec2dd813f22ce0a6c050943523690fee2168fa924b2375408c8003000a47848e791e30cc6356c62043d9a392113c92e934728d2459a0e9c72508aa13120e3c1c703a608521e9c04712850f3e3838a8b20ba0a6c83343b58232162a0f1c15103c50e5e066894b0c410d161a28660866b12441cb855c846b24f463a89c0836717dc0eb867283372c341c3415d95da0492085c397076502b6193823480b716fc1508bdc80b341c4835805920f6066c7b680ad20f1016602c866320f1016602c8fcb00b6418c08583b520f1042e0cd80591f96016c8318df520be0cd483c405b80b64134023810b053a41ec83c83bf103e1e1c2c486c50605042e02d95af2099016e02c81671f95016683c80590336057483d40599bf63db42dc810b12a6102440f8787104a1e7c2c49523259a002c02c805b09da30d411186190366105a0aec409104222040ae9063079e0cd453d905e879f1024410888102ba418c53d906b20be10bc944904c878f078498643b5a0f60ed48358663015e29ec82f833502324ab43e38d49259d0ed683586630b6e413421794b720be208444081c114f6418a1d4c62d10710d8e183883886a704fc3d28f5283370d4c831906b29de4134ad7829b1f96066c703905e86a729ec82f94ef209a41ac02390790f421974736419ba0f2413402385cf193e4eeca17865d0d8a0c1c71240ad80f641ac056906314f6009482f800709b239b40cd907a815b39c482685c100f602b483d802506061b54367861d035241c44bf8fca86071cac72d82998cde19c41e340ad80764b4c9e580ac82d719c414c40b38726363c0578e530b5202cc18195830cc200640b5859513450d1e183869e86231b441d0868d0d26257a153ca7b054d0c062ee80770b450bde027812f1555031693c84030bb20312168ca6d06ea2ef2157c4f9004907ae01481ea839b073406980cd129616520bdc015003e2234488417182f605c2123d419079d05c6326877b2ea6502c1628ab124ba0fbc2ff843119261d3435b840502e105ee00285132ea505be4d7809709e654b20afc3a114521692034c3e11121019e03380690d0905365e38bad154243d20a3c26b0c0904f6189890881c70c244f082468103020407183050621038e38a80e3027a1c844b086810d2609044af82c4827b038c014872d0e560204340831d2b0620dcaab94a906024a8c57b888b07260064a6f813d055e051c2ca8a94827b1cb418e813c81c7020418e868101c6053435083831505053618e80e30e5a04f695188370839038e0408681063a560c39580e307420d1c1a9813d055d051e5758c11029a119209ec6a70049038e18880e3058a0204390872d0b060c74340861f090d038e040831d0e5a1a04360926f212a0e8409e92bd092a1ef422d838707f50206396872106224df404084ff0d020c44390872d26fa02041da824106c61c5427b86c10742257c4b38173000a0c7436c86e9189e05ec322813d01c61252040c31106c61a0418e9583000602042ca817302de0d4c1d08b8308150206188872d0d020c74ac180811e96379c1d640818622000c1b182f701020f2420540818622000cb49872106c61c5404089610db2114c37440818d020c74ac1872d02be0c44390937d075229340ac83930e560b4422689c5028e02044e283871585020618e872b0e5a0c4422689c507521c849be86030101038e07187bc876b1a4c27f4365863a503a188c72b055d051e5758a77182630a40a387fd06210d8e1e9831d2952533434083010032537c1b1872b07260d944dd872d004e0ea41c48af7254620dca088a3f26b20ed21e9c31d2952533434083010032537c1b1872b07260d944dd802707520e243968af7254620dc38a84b5147e54441da4365863a0df21b1c681063a555cac1872b0b2a0aba166c681063a1a82157c72108e90a4633d89f684bf191495b420da43a424c25191fe81670ad414840818b620202016c11304bd00a6395868d0d26124c34a87150052074c0e395130eea0e844b083a90d26083435a802d0ace25c4105860d056a02ca106c7150e5a08341d080290eea1ad4b16869501e2258415789c7089a10ca157c1c703a61ad4157845d0286174a157d76d059900a624b872d055e00a490f908f095647e2014c3630d2a1c541d080f10b4a083424b872d26f200a40128003059d00a62398c05005203e471742af86c6083439687150b4a1dd434a83a101e21ad44b0937915020abc1ec822b0052079421a80031c5d0abe2b082af121e20b463d42af89760aba1b1c20d092e1cb438a85a50eea1a541d080f107522584a5486b526f20d940658a8106c60abc1e984bb894e41c21b1c561121e0dbc26d836287a73a6c1e9891f0cc6352a1e9d2cf08210d9639683a929524de41e992cf089a10441b28e890052208a1e9c3d315821b6c3318a9f20e9083624b87150d1a1a4c16284870b4a083416781190049125e38a868d0d2612d4249c2c5090f0aa4073895e88c3005c3cc4435840a1cb40f1417996821462038c07102f10f0603883c0882f01c4a1f42d380e20b4a1f3c0712c010f3e03887c887431c8438a8490810302043b08ca2855f))))) (q (q (q (ReplayFast.packedGroup 6 0x64400280e502de53a20c8c9d50c6e566c4e840e583220434035808f0066123c1de823d0ce203940f7828b0b920ea41838b7d0d8a53640e590a1210a127c84b41cba40612ac63c40e5821a381c24780e483230434703848f01ca0434035808f0032123c1de81c10b8617fc2e886330ce2095482a40e5888a0392086c06b011e005c7a980331c0e123c1de81c1047a170c26c860f0e5207cc41c843b060e040408780050ce2189404b851308f60a044d586dd080a1b7c362816f0b9204340c890f720b6128c88d41918c1e13642e181c11c0e01ac0478033002e3d4c394823d03e610ec41c83070202123c087865d000a025c28986710502189436e840508f61b7c36289ab0b9204344218fdb217643bc87590ed014217e422882e308310436a6c8523277647f481291f322e647b40c8829b0219043e39489d50cb61d02086c451021a314c28b8c5681cb1054002885b0b86547431c869d1cbd021e28784bd0af1004e2b485230ad603940f6816d021e068422486ed045603e40838e7d03d604dc04385432eda195448684bf0c82004c0b9812703960e52043c4c91b6e021a0f7c54d132d07b62b4844910461934087872b0111043e2988d0c81cb1494682402b821e2fec0728bd900560b3c9e6871d0925039601581ed17762ffc3b8810f17f607bc6018493045a29ac11086a52e76205c503883b17b2151c06b937d1e2a1d0c3a384fb040214ac5fa81a112764eb47a3848917c6104c23c80e5275508060fc860f089907e655b94da83df2f64015810f0bc62fea0f6cbcb005607bc2498b0103da2f620f7cbbb00562ffc3b8810f17f64de45358c0304421a94408888703de0e945b98bab0d5e14ac5ec8bf50e3a115c50341ef821e2fec5358bbb171229541c3814b052601645f693512e9907b60878bfb14d605245dd802b17fe1dc49e68a0708e22f8c73a8bf5032e14b44ae402b821e2fec0158b0128062f62015c1af17b200ac087c1ed021e2eec2498bd903da15a4087896d180608640fc8bf4821f2dcc0f68b010a66089c5ff81ed160208742b482a7140e080406092d510c221943e087ad021e29ac0f79406854f15a41138c3917fe07b4580821d054e21ac4c684730ae50a9e40c93951775089e5ec8005140e07b45808b730182505c5f193fd0f5a2054a328bba83db0a9c5ff8005140e07b42378bd917c6193411388891805089e1538bff17b2089c5dd41ed854e2ffc5dd81ed1806089c5ec42a78cba0b3c5dd8569054e5a7c631871d17b10a9e0028bff08da2f2c5f18bd9000634e20f6c56903d626a437b418b90c621843dc87c1031607b40dd402b80562fea113c227280600aa113cbfb28e229aa10cc005140e089c1df41f997f60014503938721ea11bc5e58be30c9a107c23183ed15b900ae58080050efe00ac29185370a5a4f6c2bf8c0317ea07e431686311cca19fc5e584ef260229f44d78a0880572c04535877f0432064c0ca819717562fd437f853927b615fc0fd84d9177600ac60183472c3a2e241b0889905da0a9c1ab402b8a720014316844d074e02fc0158b8884332c0453581490efe00145038219092e2fd429c93db0afe07e426c8bbb08ca300c3168631089a11f405f81bf085212b224bcb0114d605240028a070432125c601862d0a8a2eec4608443017e104c0dd87bf10aa21743988d5d16e5125e5808a6b09662eea249cbcb0926300c58084bb0926300c5dd8b0129e2205c3e18a6b000608bc6018b010a6e125a25dca6b17fe2eec10d8767140e53c45ec845709662fd222bc5391cea115c5f144b3832e119224bd5e3017e2a92249cbff18062eec5808bfb12da4efc50390f5270e11ce26c8c6315ba11b417c8be288cb53c49ff873488bb19bc2bc85df0bf902364ff8bd517b602345e982270dc615d2013c027015e233a22dc0db0952016222ac72f13050d2e68791ea84bf1c5439085cb0696097a229d0470536461200ec693003910d616d8446886710cc023803f204110ce38090ee85c72db4419403d85c600f2218c67f1bc50b06bb681e4807b29447ed803d209d072e0f081d7039610bc218965b0bd618842648527058110c62178a8f058302c416782c5022617dc2ce95a1058110be002833f1e120014012832708ea1ddc3bd869e885b06a427f44038d9e1b5452143ff87fe13cc201441d8d6e244220bc82318ea28c2204c01f002a045c08c957509650fee2808d8c87b313fc06d43bf8ece22ac38443539a9e175c23442f38b9a0bfa0fbc31d0d020204351408f811e02520e0c04d262601ac0fb4023802a008c010964d169904a60ac8a8500b1036e2168fa924b2473c8f091b501b6478c0949141085e1022094d1cf23c2036c8f18663236a16e42168fa924b201ac6ea90e3296e208444081c081b70efc2168fa924b2102492c842d1f520d4c80c804901b619748da91e1296e0b9440e9141104e0f641fd84070bba4d1417986bb0ce204a21fdc42d18d23ea21a9c3fb085a3ea404b91b5085a3ea492c8dd521c6478432e82e522820d4c8b3829b1cce0c1c338806b0bf619bc1fd885b0d76101c2ee84e30bc9004e8da91e1239e10b47d485b90026478c331841721c652dc21788212282220403581c18382459cbb28b0b158e233220bc42d1f5249646ea4013885a3ea492c8013081337548714013802619741dfc3fb059d) (ReplayFast.packedGroup 6 0xdac8a485dd0305015e8ca82a91ce243bc8d8829d0c1e038c17391f70b2619d433b850d12fa015c03180ed24f209bc477827881db5694a5983fa80c703b48ca91b11ce243bc14e80e323ee17d42df8edd22920ab403182d306ae072c1ac425fa0fa46548d88e7121de0c3c19e86c511de097c1bbc3370672452473d93b723d61fdc7d8433d9ce243bc1bc8183066e0ce473d914884bf05241bb41d78d8e0cf41bc4163871247f473890ef053a058c15494010fce1f4ca7b840282c70c9c0508e7121de00fc2fa829d0b7e08cc0b1907d03ae240c6a7919523d60c3409183d5049a1f4c3f3878100ae1b4c12f889083af0c9c8fe8e7121de0a748a481d70805105673890ef007e49d48fd4163864e47f473890ef024e3ec40b181d72291058e0a0836123fa39c48778d4f02c647aa1fdc3fb23e1100e0938fb085e7102c4fe4183a3d60bcc8fe4071830601c2200ce69029e049c1f8cf7f05423efa1f5c26d05de157a1dfc601192620d21ccc04b164e023a1b2c01f002e023a0a5d64f0292052c58b43538d1a121c24c41d383a60162195ce451f7d0c5e7d8817d20f90b8e8d891bf21be181c89f429381f208bc37086eb00965bea138c4c10cd909a69cc87ca84af5a445754225a0863f8c51c8ff6842347f48a48e171f6107ae2e7942e83432bcc5e28bad179a0e6c562414f85c62efc2a48293059d0486388801c8187193c1624085adca0b12037c27100de0d4a034c57d088501160ed8e86801b1ed402283f300d212a4042800d0fba4a246ce90d2810b00343da804507e601a40a78121094612ac3ee80c3010a0234a9683c9095e4a240228d9d1622429c8669507253d030e09080850382030c86a8b072355030e04682111c0e111c52f4085a3462c1c94490d0801b1ed402283f300d2053c00684a30f3e06843da8045029e04841f980690fba12a43cf84ab094600340618ad7010a3e7c8699133234d030e8d28fa1234219fc1e4919b0186435419587f7231d030e89991aa80d30d940618069008a1ed40a78121001a128c3ee879f010b367404240c3894612a43ee80c305e2367488b40c380d201143da814f0242004425487dd0f560504061822506ca07aa112c2f104d1030e58d85010952050412b81eb0422367488380c3062e0092061cf830d023b7c061912283d7367469a4069848201143da814f0242004425484ab0fba1eac0a0924900d22c6c0f582251a6a36c41cc85b5081215f43de4399896e1d6a112d249044a09a61348db127be3f8a134c681063a12dc76f8a94844b1a0408c82131e0a4c320f5c7dd1b3a49240468b11008a1ed40a7812100d20f24a9684af001a12ac112910103d64492112c7b5008a053c090822500d1089e18e92e2844b1a0451e8f0514bd01a692480450f6a053c090800d094612a425587dd0f22089488b91192492446c03490b104d20cdc2f74069891e4924046911d063a01a49db92e3011a12d43898a6f077614f2112c225044e0234583922c844f2c1c91342259b620a7494284b7200a0124204808e8187030cb954085808a02147c28f810b7254b41e484af1ef607ae2e683eb0f06207443e41a1810a3e72014c0291071030629b80c12bc506361678bb9073207ac5fc83bf00565bb41139379180206845c383870296063402c807b03b608d20d0c22703420e945d441a187e22e640f58bf9077e00ac113937918020e6427596ed045e08844a086e51cc61c14354852b17d62f5c5f98173130e0684265822487e307ac5fc83bf00560e6427596ed04421f3a113c1eb17f20efc0158227279a2f5a0f5c39909d207ac99a8afe83d70e641f881eb28e230021f8c94107e2148c29885330a4a2f5c6008aff17e60eac11580d7130e39f42308aa52a2625d21f8c80507310efe8038bc88753005400f826b12210e562cc85a90bfe1b5a1a3c4f7094a13fa171c29b0a250b5e025808f0d864aca15ed5ef01b50aaea1085aa854f1714ac68e8085371cac0028e5b0e560a4c0018005004a170c20142938e56001419382d685030db43554259880e02342054255800608d61178aa4844f00141cc8bb915fe590460042258a16054210ec7450b0908661128a3483af173c4ca40dd8d9200aa055cc1708a60a7415090088133193c4674073a6aa0014028807301ba02ac0589559136e093c19181d701322e343bf92ad058a02dc2cb82770f4a009410c8173036508660ec84fc83af001442d877b03521002080c17b129103463b9876480e7093c04c81d700a20014aba80d106464ab4162859700e604040034073857201cc2d1409980a20014679809904323a043a1935508e9086600280df0eee19aa00ec7750039081e3a1844a821f1d34087420182324c32013c017004d03f601080fc83db013c10341cb8d0609620b7c4e5150d01d603a82bc82b70334155410f8e8a1ab2086c3610e15040608c85da81cb1c341f840878ce219bc2a88495010e19a204bc41f0201019e03392f6811b0234072810d0b865b2c04b815b000a58240878190821b1ca44c1809681cb023427a872b018f396c28d877f0cde1532046c5c3011a1cac3a4408d818e001442d80e50b86025c202873f08ba1b3c39585c30c1e18e4a7485ff2ec608d404640c7800a216c07285c30c5a189404b86710cde10142a680c712f625c447740e58e560434703823d0b86)) (q (ReplayFast.packedGroup 6 0x14091862d034104ae095818919f24dec44d412b922a398c5724123800a216c091856f0ce219bc31685e4824719c4337854d000a1894091814f000e216c12c8405192618b428d412384b219c433786250c5a18ac002885b029e177403b8261196e16cc16f820706a20314921976f040607ec21d843f0846078c1d94117800a053c5f7410fa92e5362081c00517dd03b654e88be81d730dc84840bb91fe54ea054c5ed039e153a053c1272df502960ac814b00b1028eb4c866680ff2dbc30a8bfc80531cbc5844011a466004411582c5154a03dc051401183b648cc1678011058a00a40e382b9000d004616282cf064a0042038c14f077500460a78010805301c426184f724665a4c16784c3025a0b140388007268a01fc072805302a613e401483ba80ff48ccb4982cf058a0aa4073807102e201fa051c2a901ce07440e2804f025e050c10a803109c20bd426180b1016e076407d407f898613e2038d233058a0aa407380a313d601c407b896f05720b3c1c3800680e308b403f8143058a0aa4073812f014a07742708070814b08b405181df0151028e116807f0286028c5c182c524660ff408780fb0bd6040c17a85972df60b3ca0181a2814701fc16282a901ce08b491984ef09e2130c10a896f070e029203fc2c50552039c116819d0392067c0e280a9014e13c403f8757070a0c540a8826b086d01fe0ce819f045a07240e280a9014e13c4051807e8153095403840a7858a03ec9798665052e1684acc407f845a48cc27784c3014a01fc10a40a5858a03dc0818c59059d01fe11681c903da01fa051c2c50552039c116923312de13ec261821503aa071403fd3a700e34f6c16740638256083a02dc3f11ec5015e2008f62808716dc88a401d87025a4c1af401187760e1a005c01123fe39c4877801d204210cc1508c6f0fa6209c02d801123fe39c4877801d204231bc3e99251001645bc12d92f300860e4c8ca8057024e46c202dd1f1088e17cc0c380a300b6106c38b929523f5015e00891ff1ce243bc00e902118de1f4c92891fd001645bc12d8b0b055245242e782648087002c02b916e803b002c8b78e7121de007418380b3232a0c34184907d01c646c200ec00b22de1cec8fe8e7121de010c7d891330fa6494400e80710e5a018a038c00b22de02bc0218e7121de47f47d891330fa6494400e860b0022110c373907d23f6182439d80630942129c1d091f723f212f421840638c12397c32984b500490076005916f1c16206c00e4043801645bc08c8ef720fa02bcaa78049002208fc204811716b200c48fd844304b60ad4250813723ed00761548210802347f40a791b1003a1b248fc808d029e002c8b786010022227c0038e6c8023053c8d8800b22de004402187d324a20b1402bc2a90566084200ec01d0055010e73890ef029e46c4005916f027e069472e824b20fa3bdc2194011801645bc73890ef0612004200ed1fd1ce243bc005916f034a1b14021801d0e22196c33e85c30cba06a450284330b92179c43d87dd06c6092a021c7530cca19bc39d861b0176170c22287292c110076005916f0c0204fc11f801d03d2323c248401d801645bc300814f047e170c00e84b5077d00461c991948017002c8ff872b00220ccc41c4011801647fc2e1801103ee4652008c00b23fe053c8d891fd1ce243bc83e88f70faa1e1c3ec88070fa61e4c92887e7061e004436281a504f6048c02182e706f60de42c8858f01da08842f390210d72190cbab4043a0fa048c00591ff029e46c48fe8e7121de23dc3ea87870fb61e743e988270fce0c3c021872b0b86004436281a504663b7419d80571d4a196cb04959b0be217fc25a837723e247e415483d701524d1c6c68b5305121bec0758199052a482c253821b048d015e32e8588802300ac00591ff029e46c473890ef0b860b348ca83090e5647f40d294e923ee19e40958e3f20fa23dc3e9879313e20ba41b683891a7e06bc1d9400b80163ec400880571ce243bc03190211bba1f9c3e99285060e0b5a031cabf0021002e00880570bea39c4877829d0b7e3b7401c8063204205548d8923f0fa61f6c3f3879d050e002c04d80a5014e076c6fc8aeb020e01c403f415580c6408400880e3864a1fe2031ce7121de015c14e8ddd0fce1f4ca7b91fc802347f40088fb11ce243bc14e94f700ae17d43e987e70e960a0a008c1271ce243bc83e804300ae17d414e85bf23620c3c12687d30fb61f9c92887b31bba0a1c14190210022026c053811929f2018c0d78a0b2416087c0bb83c080c746c473890ef20fa0c3c021831d29f246540d780ed07e5015e02b8389063a02041d7405780ae40841c48e7121de0a742df919500c641f4021830d049a1f4c3ed92510f6647f407191b101da0fcc14e85bf049a1f5c44087d9100e0e2c2fa84cf02aa1d8c32f85371d2e075c1f340eda3622d4c18b91f90232381c19f9149080a0ce41a540e39ce243bc021829d0b7e09343eb8881064e0ebc381815480c7015c55f902080af0e2473890ef18de1f6c3eb87a91102015c19980a1007e0a74a5f815480af39c4877829d18de1f6c3d4803f29a239c4877829d0142058c8d88c6f0fb61ea483e84150e5a0c3c2fa87d30fce0a1415487d711021f64403879d104e1e4c01f80bf071206bc0d881b507620c748ca8123071a097c02b833906ee) (q (ReplayFast.packedGroup 6 0xedc1838d9c80c301bc162864f011201f404a957703b6013c002931519e60b2a006c0c100fa0034829806f000a37e416480b10616110a006c07d021e0034005806101863dfa030c005078d0036005800d00fa01bc021865d10fa207c3c38e0701b90036005807d21be01f47bf865d028200dc037804302fa17a48578045000a21f465a828f104a207c87e87030f0e040c2c484110d8a1a7c18384a3001a0184886410f80fa4444255800a8217295444c87a50201030e037807d2aee197416a90af01860224ba882c505660c9c920948681bb2254857409381a20442022c07d00de011488a407d80e60302022c00b00de03c40858361008a52f406e9220808b090c085807d06c20304022800700da101404940458486011403e410b80de475408580c1008e01bc32e9221021e456451c830709521fe4849410f8182381c03780c10cba3efc208810f2422329c0719092821f10bc4c0407d80de484488a80470cba32d2022c06f018200140858103080a01f4022909280fb01bc7df91150182010c0028141061e5424635820d00fa01861e481af00c1042e0378e6523a9040e03797252ea65bda021c5bb008503a659d90ae81830b147388095821601bc53e80e90042025405e8102812b03a4861810f00de03a4010917f174a0acc01586c9012a030432e8405292e002c2198c9e821f01bc53e80e902162e4c8bf82b3000d042e327806f011203a46f9410380562dbc27396a881d301bc1dd40c180de0eec53e80c1178e0d845d68c6327c103060378b6522fe29ec2888006817b30b48ea4095a4420a84887406580de29f2010c2c50033408400c9039004212a47e740218042030400c802120520aa41de90391fea574425784b127f240da010c0190042009400c9039204201b42548fcf0096023a010c0190042049c63e401980ca1b1407480650206405c36280191ec602f47ef8095060e0c24807810b061e3f3a085c0810d9e1b5441b813111220ea419a865907fd025605e8fdf20421704219802113be092c7fa87d9063632da00cd021080a01b491980951f9e00641e484a3206d040e03286c520520aa481e81030566173481080bd1fbe1704219802125fa0bfc7b1808d22fd040e81e80bd1fbe3fd445687df07bd0196032810300422972081c303017a3f7c2028f63207a408473290172b5e02f4810917f14f627247fa4065820609640329021017a56bc7ef4103818202345b28065a07e408481e9029017a3f7c8bf8a7b00ca3fd2060d021205202f47ef85c100423d8c02f84d0817b408481e802126a6537c17892891f9e00640198f63094640dca9683c9095e40a438f9518804302f49a98020817b3f3c01080bd1ec605f47349016817b4a24010c02120423f7c21985c1017a405c1b98d94817b00843628da28043030409380c12512405c05e9039018240f47ef90210042023c00c804b1f9e0c3c251950b206e0f24814402188663f7c81e802100d601b40878307061e504c7e740c1817a40e47b180c11fbe040c80b817d1f9e40f447d90210b8240ec085849f206d042e1f293f9205212bc4d04103817a40e4074c6d9005503067b18e69202e05f49a98fce817b02f480b81271ec605fc7e78329204240f40938f630076053c7ef80c122fe29ec0f58ff4818356bc81040bd83023f3c9a981851ec606047e7902108663f7c02583bd207a3fd4b6f849b060e52b481b4087858a0adc19380870e2a066a043c327058a0adc51485a51be501be03780bd04b101be08b800510b6053c043862b0c5a1894037808d000e03043bf939b01de19bc6fa847b02163ca409640c1885a01be043806f0c5a2f345798bad000a53c440b87c316ca27f40608a5c80df021c26c80e9010e500c002806f017a111433781030c5a0cbc42d86250c5608242bc86df0c1e0b641cf8104820711a41058145197e04cc1a340e9a80618b403780bd000a183c291843b0a8231d4519832f020a35b4371821927ad021e0748103000a037c64a81230cde0a2cb348db307661dfc3de81ab254a4f142bd84bd08f2021c15f813a8247048ca76806f017a253c0a1902b1c4e40c20a1c72f0aa5048e05e864d0dde31d2081c0e9000a216c0f9942881d302f4037844901d25474326846903fa0814a378587029e058a074c06f017a11243268005082e1bbc42d83950c521ddc3798209092101be338812301d202f43268469041651bc002885b072a31d4081862b0c5a107c037814f156624743448dd31cfd048e0a7812329de001a091c14f017a03a432684690416001442d839518ea113c32e81030c56048c21f8c55000e002c21982e302860c1c0468c930f75040e05e80e918ea05ac2e180bd01d2001442d83950c7103a6074814f020603a405e840681d302340744143a776444c9dd8cb521f903a60a7802509b202f4205800505e62efc31680e90736500c11d40e9978203a45e68def175902f605e81550286053c0a58123080a36cca8e800700ee0ffc28d414b829e02f4b928171000d02f60a1808d017a19340a585dd0ce2001442d81ef1301052e0a78006817b052c05e4155800a216c0a786290eee188c0aa864d02e2001c03b89e708f505c6046814282ab050c0a7815502c702340034155828618a46a889e70af1052e091828a8287053c012806d000a216c14c94bd19262b442ff80bc825b) (ReplayFast.packedGroup 6 0x31dc00a83c480f7169c03d81ac817b09bc2ea868f0d2e111c4e68f0a80f70e7425a402980f600a4020408b800a115431b40298052032408c80d10116117c046844c8117000c06496f706ca04642a3839900b2095c045813f29de023422d848081171edc61985991baa26ea014c003177e00a408c844f019215a40018107089a11dc2a38293107e207cb7b800300b2043c12b8ec5185e0e4404540298192001404680292b3602f2064c0032dee0f640018c62817b0b1492e80032d9600144ea8996813301ec020c041017a002c0648fa701320df2064c041017a002c1c0830706464eec7bf40bd8006047408c812700422d9499b805729de37540d38aad00d5015e01080bd027e5c0a020c05701920344093830700062d9408c80050082183c5d1844d279a148c0a640418122000c5d6877114ba088435288110fda2d9400593bb000a0464010804129b6028c151863d0c7e09ec590942f03820dd454c40d180062efa064c0570132002a061c4ef16d5026618393bb06623dfa02bc0c301a22d944898fa7029e015c04c80b30191034606887e91f4e0e1c803967b16f5034614d82c501ee026406480b3128e2b7a064c2c5056e00142ab810d1f4e0e1c35b815e81333efc7cb8099053e093c01040c38006049c967811905ae2dfc4e9891316ca116425b9702813f38846e640999dc23efa049c6f10dfa0eca048c005031901ce08385348033099c03592ad003101ae4aa91d4809b034c1cb404980920134034806f058a193c044869e80d301bc49b40498a2210140b4800d09b20134022800500da01ac039870300922c5450c8231021611bc1b88a8880930124048820303f601a402692cf00de00143d283b501da26ea048c049000a01a402692cf00de26bc3d28061058a1d1c04880ed056a1882048cc0713750126022800505b201a403580732762204c3dc806d009a4b3c03780f1001a136403d89c514be03240c7816100920f6c53d835c809326ec02481b280e701ac0368045000a0b64026800d09b201cc18f89c50eda37ac40b8867012a354c69e9627147501ce022806d00e6013434f407380de03c4abb809080d701b403780f12aee00340228005127e01cc048806a80e701140068005127e01b426c807b0e06024c9bd809900e6034204cc703008a01ec00284d900da024c9bd800d031224fc16c8073013211bc1408cae81330a04510406d8ef60182035ccf1145e11bc67d4069801a1364022806f000a01a4ba997510856285c16c871b0ece1a9440b88672b9e2dba034c06b00de03c4abb804500da01a4048c49d0a96024427c4069808a0034002806d009a1ec416c806b09b201a4039c51100de03c4202804502f6023c0248435089901b6288840502d101ae288800d080a01140b4832c809b013407a80450206144426c83ab008a001416c800d009a03d403584f91c5255ac04280698e3608a450b8deb1026205c44b886711621b34610404d809a01ac06e8e2901ea2262026c06d00d603747148511008a001442d806f00f6036c202800d2aee03c4034804d00e637542cc859b058a26bc3d280610c9e5b9404c8b570ebe230c45f8a8f092a24fc52f851f079a148c40982eb0f72032466140698a2201b406d800d080a03d4022800500f601a40a0809f02d2030a04fc04b0a2201bc002808f013e0bf422640c3863e24fc5248a5e80d30114002851101ba01b406d82d900d600342028e2901ea01ec0348169063e24fc52f876d05020f6a034c51101ba0214034859900de55dc06e83a501220784a9889ba8123001442d806f0886113405880490812122c21c406980d6144403680db00de03c400680dd080a0d3471480f5008a001442d807b03fe0eac1d28e5f29d21a6c55489bf18860584048852300d23c32048c2d9018604ac39980d1122a024457340d185b2062404982811965030e06882eb0ae65c040c4406d800a216c06e84d900de1e94061804b00da4c7a061c00510b6037426c87a500d638a407a889900de045c047806d8c7601b4061411789b20124026845b185d043e57d887c81bb01bc07a804509f22b7407880db0a220014087840707220374088c06f152a111c1d292f2821f142406d410b95aa2ba44f98d8315c903d603782fa80d701ac07a4103a1860af2035c1c1000a01ac98f8e07007a14443d282c5057229ec247804500de1974202800d05f611a408189bb065a113422388bf05b6291a081d0c3048a26e465a8c1a81eb144407a8e07038229ec022806f080e35e41f681032dfe430a081c0db1376255a07ac06b0ef617ea061c0f109a9024e5168cf9012633ba060c06f01e101f6bb78449001901163bf8060807f01bc96f4035807e00d47bf400d801a011403e80c3018201bc54b873b2ea2368a061c04500fa00340378ba50186011403e800d00de03c454b91d30e765d44003800501bb012408540c3808a01f4006806f14f62a5a04ac77700c300140378474801b0034022c06f058a193c0448a7d16c62dbc4258b74801b002c03e82c5012a011405782b50566030c310806100de0b1453e83bb00fa0254006800510b61974a5b82e5104a41843ee88f7227e3bf406c84a9120901160618045001a0a74030806f058a0eec03e80950cba03d4a5b82e5104a44c43ee82b911ee188479b82668187003403782c50c9e0224a5b88250fba)))) (q (q (ReplayFast.packedGroup 6 0x13644f4403789be4d6a01ac41f144624ea010c4d9000a000494680cb05f22d9200ad1bb0006041c7d79589228d003e1898ade800300840018041002a000407180368003010416282a9000200840078035215d003e000800300823dfc01d86c5002a053c083911300860e3c87e8cb706fe003a01ac00100063dfc083805d008d00860018aa50456000c0208021006a4e9c0008f7f00761b1400a814f020e0b148898043071e43f402a90af056632dc963837f09190156000800300823dfc02e82a9004200d4083804781061e5c9288e172225010673480148077368c00a400b83261652000c001060e4eec0054039832a00660a481b8800300ec000800f822608f400a82c5070201341c382bb076e316c1d640018002455c0018fbd00761fe401c8015020e044c08d96b3048601540754001808200ec1218003002a00e408d811301221fe401b85bf0466041c00c9061008e453c02b824b25361f4c3ed87dd001e1e4c3ce800102fe455436c83671712454c2f0805b226e19e40318d930fa20e24365913080b700540408e8c80af0c3489b80558d020d1409c404780761fe48308039020e56e4b78829d061a44c40599136803300e42df8018807300540a7804700724562023c015029e011c01d83070ff2424c186919f0d02560c1a181350b2900e600a814f008e00ec18387f921260c348cf922500063efc01c8107013e044c19b811b0271011e01d8015029e011c55f9092808f00540a780031f7e00e491285bb04961f6c3ce8107008e48840bf8000808f00540a7800b095636a4911403b800600841218015029e00ec1f8917f14f603a402e8ba50b760a8401a810700e6027ca918307066e1e7c1c1887b017100eead7800a8053013c097835502ad0056023803b0052000c738800b002a0a6c205976500a245fcad740519a9e03dc13a811b009e0bdc03a855a802b011c001802509b2005402893292dee191c75740518082002c01d85c100520054083956327762efc02f83092332276460c40478082011c8ab800b0076041c7874047801600ec2e080470052000c012810700a20e3c213914f0022002c01d80291e260562028c00b0076015c00a8373277500ee73880570016005400181071efe00ec889805100ce42ba028c051196e353c00180250052004454d815906425a4c18c927905ba13e2028ce712226069400580031efe00ec0128107081643f41c78dc10fc100a600a805103ce00a2028c029000600947388057002a4f3402880550a3a01ec58790c31132016c0678b79020101ee00a8029058a000c01282a901ce000c34986950d9e0d4c1be85a104da159462a405580524f3416282a901ce000c01280152d7e1a4cb6886cf17ce0d4c1be826d1c5101469e682c50552039c00180250536189c317820900a218445874051858a0aa407381208053000c0058e7107a6015c00a80910052183c14d8bad04420dd405194db0c7e50ba014c057002a001401487cd058a0aa407380f71ce20054001807b21860fdc02887e90d6e15949d38055088e490c1a7817b06b62c2c34b83ea80f7000c16280f70796005402b80291ce20244002805b0c2a033c06a82d1117a2ef4249836f083a051c5c54067813e0db421340578006009426c805714da019c9e68a5e80af015c51e8a530122185452d821b0a6e07e2035c0031549015e001822b00ae2a92028c0d500a1019e52d969f14cd016e01480030042016c15095fe80af035c52f4051819e0b143f483f7218625a40a386e88053000c195401580063e9c0838015053600a486f805104ce29ec89f8f0f0015014601490df002a0a6c8ea91d30b6e000c7d381071be2019a014c015053647548e985b700063e9c0838050802b2d9401480031f4e041c00a90df00ae002c78485c12b12558c89f805f130246fa00ac029027e001400a93af0b8a2674590402980063e9c048810723aa2d94309802900a300540059589227d00a65b2826723aa29ec89f80910c26000c7d38019820e5624005401580f6002c001802509b23e9c08382c5002a32dc8df840b00be36d418c93552cc6475200ac015000600a453d802509b20aec00c8db5063201441278101019e2efa00cc0030536102c035802100a2093c03a8ea0802b000c0148a7b004a0054360808d09f60a6c2e38018811b000c6a78e38802b1d343a285cb002a537a03dc003004a0b1436780f7057601ec084869504a101ee001807b14f600140b393a7023e008411582a700d501ee001802509b201ec20582c5120e059c18c407b801629ec8b280031f4e177465b82751a9e1adc15491d3021250ec40e87e700f60a1404d80a1004201440a3824e80f700142f885f528aa4752033d13f00521b140018fa7020e437cadc80391e9216ec45991bf05fe1f4c2ee858d0fce00142ab86d322c900a68618b63000a2d945b8802b1726294c11083d11026294c001841102de030a004c8e50cc63032001c12701a2000c0048119089a148c033814c801300a4001800917c25b2c08c8005011a2c4c5a2861b0322566c05d400980ce002416080988013000cb65806700522c4c24784f71c5202640f2865112d619544d5800880cf03440148723045e1c3c001806700f6565c489805880f70454014822f293e000c04696cb13a60d9408c93cd166a1c8c137877d017a01ec35b89611a16) (q (ReplayFast.packedGroup 6 0x2c29d93cd2eb213640048361000200141b48a5f199e34143b8963a801700241b08001000a004cb1b8cd904421dc4b3b881710ce002c23680010892006c596800f134a4c9a007c00108920014007882900363364b1b8015270a344200acb2d00120d8429f869502b21fc407f400f800a00041299636801700040098263001200040098449002a006c00289d706c23364b1b82212cee205c3e188130f7224bc0a480371a36003c05f80d5019e06e431d800a801f000400296370892006c4eb81490012053c7389553079e29ec0078009086e242c1c240158026000422480031002004c0028001001233641b09637044259dc4088829110e22d4a41401380120d8400180132ef2005466b877116662af49d38149003234ac0de852d0046348200cc0150006004cbbc8b33157a05240048a4d06c2335cb3b88130f7200dc68d814f0d6a30fc00c81591ce20eb41e78a7b07260072011c523006a341a00ac76f0006004cbbc8009002a0b1492e841300320e145798bbf175a4e549ce8817178a219c40685290a0a23ac23e803a803300240018013058a5de4002837f058e0e9c4298a4d177e2eb445a8bcd273a4ea45e240158026000cbbc8009076e0eb437a8c5d0335004e494800906c2000400c801501ae034c0668013188e1364b5e802b1a05005600c876f002a333c58f80230a5200cc66a4023ada600245518b1f149a02fc1b085730292062a00ac01900120d8400080230012033c06a8019017e03e41b0802d002a107c49d874f00660bac01c8e610326148408d84d2807313a452240339276148c134402d80120d8400c9357102e219c5a5800906c24d5c40b87c3017e11fc55d85332bc5006605f800906c2000c6838abd19ae34e4067822107a21dc459988170f8600b46908197003100b600480031a0e34e45998cd7157a088407c841f07d200b429193990072332a016c1c32d5a3bc464d402b805a1ad41fc95f0802b03e4b4d40098012010c5ea8033008e0a6c00a85230899005600a800900862bf45b78005031a2edc9ca8811110e1dc40018033058a299c10b9693004a13644638b85005601fc5fe86af27522e9c5f8939d1172228447e8050805700140c68bb70ee2299c4638b850ab21a54015404780122f1c021c003002a001401284d9001200040218bbf27022eb416290f5273a2a42021c0090066000c01280150536010c002818d000211b426c82c5008e39ac99a8bb0808f1dbc26c96e5009a011c57a404da4ba104ca3783e304464e74226852321ea15cc11c8af1176a218c42f8165109e215425c87390ae1010e0018015004a13640048a3d14be01341628a5b273a4b7487a4033808629740048043178e00140c6801500862bcc05f803280ab299c51e8a6314ae1dbc26393268067000c01284d90ede14cc019404d800a06340008a6108da299a021c043019e035400a8005031a000c01284d9001200040268113023601547358ebb02920f7402c4055858a0aa40738009000200145b4805105c23a7c20e4051800a0634000802b122e11b47548a60809b000c012800908160fb427c8003002a03e420583ed07de010c06a811b07ba0b1462e850324ba4e740728421087a158c17081d313560df2023d335175d010e05f8009002a00140c68003004a136457a8a5f17aa1dbc0b68033a682578a00ac003045600cc1e5811f002a2efc06980cd0602102a019c001000a002407c91830037000c4004015845600140c680030796047c5df829b125a006c7388b112dd20052014c12905d60292011c0130771002673880088037044c0264009845e000c552801b0046002402d8029060e033c06b80d5279a000c012800509f61a6406388ef008601dc0c689b32df201640198257013a18540a48b38808709dc36089488053035c9e683b68013000c012800901aa08bc07993cd09de008c00d869f0052102a019c003020e47a47d790e92de24712014ccb700ee16bc4a4843d04390026001802509de044c011801b045e0014162855709ba102c0ec934500ee177402880b1089e056c070803328420a6c0008005020e00244728b7118c23092011c22f0e1e006c11e800300520b7c453804304e64adc2c386b7039a5854170801f00462cd464040438efa006c01482df045e191c15d84850e1e000c45384410dc2401c11e8001000a06340049337122607344b08093081900a600d8647200e4ca4117870f0efa0004001800507c21914acd8687058a0c6432b830b008e063200dc003046a01548038043045e00a400d8ed90e5a0172014c00300860154803822f0052102c01280570a3a401c155405780ae08bc02e938300be1d4c23382270999017e117805d044e0d6202ec585058a1d143a380271221015e11781cd01a6033402b402982262ddc01440558006010c02a96931c52009427d8d45048225a45df405b80060aac0124057843a244202ace290dd20d7427d89308087000c11a80431132015414d80051622063400ac29b0002000c08380150cc63eb48a295892371015602180550882022c4c180d70e7901560218003004a13ecb7c8113045e0b1415480e7177e1a6402c8005031a00040018a5d001204dc03c814909c22bca021c22f00062a940218b35045e1c3c2208005031a191c80380010616044c2b18047a66e0022021d007177d010603795768077) (ReplayFast.packedGroup 5 0xdc0388387070a0e9407880390c420d240b9803125e611ac03e403984160ae46dd40378016003c0f09428800300041484035800209f2001c00302a100ce00081048063000405b402d80022fba015c0010519008e0008a148043000449e401d800203ba00dc001169100660018576802b000c4d540138006252a007c00101bd002e00082ce8013000c0184005800227ea001c85b00030004004800301a603342fb82c50552039c4a5824880070004115806a8003004c0018175002600040018bbf000a460c004836117aa2ebc17584d905f22bb2001c00900060b1415480e70622368a001c013149a003c0018005031a02fc004836100022ff45818bbd11e611b4089847f26ae002c5f28bf7102e5a6c43383ed03ea1be42b9400380261c0c0fa87030016000c00e8018800700140c6800100120d84009800f017e000c13d8a4d003611b400586630c2a0054241401d800a0634000800906c2004c00780bf000609ec526801b08da02bc3b1801d15e22ec40db811307d2107c5da401d801e02fc009800906c24d5c1758811054a008200dc703176e2dbc03f87ef1125000e0058703001e02fc009800906c229340018bb715fa224c40b87c3116e06fc5d38193032e2fc437f8e3c8007000c1624019800a004c00483610002460c48d815d09e60be2001c0032cf600140c6800108da1d8c381800f017e004c0048361024a0bac5788bb1290a1dac04b8bb4802b004c5268005031a00241b084d900420d042b082f91761003e00c80032d26004c0048361000a0074189802318ce00541f1801b001e002c279818d03ea22e411c805505d60b0c578401b8006136400d4023803a008c53d800906460064009814f06c23bd459e85150a9e02aa011c00b0012000c00e83130026141c208401d80320eda00dc411001500660048019064e0eb200cc6f500064e9c0048081010e0e8a00ac0030816002a009c27f1a9a0022007c305001702440058bbf002a004c0078bcc802b0024001899b0a8e035c1e592550289004e5df800b0032005429c801b00260074004814f154614dc0a495532145007600480190036004c1b096a32cee20444438b2e8037002c5df8015166a00640048361163e2bac59b96a30c2a213439c8e62802b006400a8b1f16622bacb5186e30a5636fa00cc00b045e1364a4f8ab8802b00243b183610026005410b961d19aa1b8c2cf401595462aecb5189188027003c00483610c2a0274b0e8c26801f002c9e68ccf001e002c117853b279a002405388c92eb21de407c8983159609742c095850a5e064c9bc827109221a44acb80bf129e0d84b519677102e1f0c0dd8af4801f))) (q (ReplayFast.packedGroup 4 0x3e006804500410006000800f00920802007c127000301b400e800f006a00bc2088a7b06920104060800d012a02fc16280390c423bd403080651c7a0ac43af842f03265dbc0198e970001003e01a801d005e03042088361012a0e1c00782c5027a36ec3278065004e004c06c8c0a806b0e1400e402f9cca007603682c500ca0b1400382b9003a00bc15781730c410046006800300360042017c045004a00ec27f401d812a00740178045006a00ee2058cb7000d00d61d983b70006577c17680c5081d00be1628065058a001c159800d012a008c35e946f076e0eccaef80fa8037006c48b846f1d810026205815307ea0022016c4ff0059006603787f4802f5d44037800a8023000c02480070822102c67e88f50bba0b7c00881cf03a5000e00c801700de03c4326808900065d4c208840700920e4401780db007600f486180db009201bc32e8a9514f60edc18e830706b200d4112403bae8253e2017c06f2e5e5d4c00b802f15b90066520801780de5cbcba9808509f1000e32680fd0006023c001864d01fa00fc3bb801900761d0c012840b000e29ec0088a78800700fc03797530c9a03f4029804b009e005c3bb877f0e8a1934037869f00064d742aa83c303e22b640bc8a70807701bcba99254806f049c024400f8426003c0a7800b058a) (q (ReplayFast.packedGroup 3 0x1d640154007801e01bc0008021089a15042238003000e1dec00b8019003e0d946d64007801e0084008806f0002111c001844d0a82550400380b50061001e007806f000200842268037082220f40088041000e1504223940300063c2c11b83850026141c17780088023001c093800f004203040378001089a1504a0180030822102c9a28d4f04ea130c15c80a8800f003c0109403000601240038025003a102c00893448043009c007806f000211340118045004213fc631832316ca044405640238046009e01080450059008e1c380218ef6011401f80230019007600195c480270e1c3bd8adb070d003e0078003177d) (ReplayFast.packedGroup 2 0x16025402280210002136420889a9024e01a2000c00f00de0004010844d0a46111c003854f084a002400b864b002a000c520806880070084001800d000e1b64014892b11964cd45d8846f00090026007806f000200842268523000e0034001801b1142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35563 : (runProg 6 (evenMask 217) (s35563,get4 s35563 0) p35563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h36 h38 h42 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,Z6937,(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R (R Z4778 u20 20) u84 84),(R Z7755 u98 98),(R u79 Z746 79)⟩,⟨Z1815,(R (R Z5311 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u113 Z2733 113),(R Z6132 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3813,(R Z7132 u98 98),(R Z163 u36 36)⟩,⟨Z1037,(R (R Z4950 u76 76) u86 86),Z1037,Z1037⟩,⟨(R u42 Z2086 42),Z5509,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6288,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4150 u36 36),Z7261,(R u79 Z344 79)⟩,⟨Z1285,(R (R Z5071 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2295,(R (R Z5753 u36 36) u38 38),Z2295,Z2295⟩,⟨Z3175,(R Z6576 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z581,Z4452,Z7479,Z581⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z5226 u20 20) u38 38) u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R Z2502 u104 104),Z5935,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3317,Z6758,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,(R (R Z6994 u98 98) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R Z4827 u96 96),(R Z7825 u104 104),(R u15 Z764 15)⟩,⟨Z1900,(R Z5348 u86 86),Z1900,Z1900⟩,⟨(R Z2779 u38 38),Z6164,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R Z7167 u116 116),(R u1 Z200 1)⟩,⟨Z1095,(R Z4989 u76 76),Z1095,Z1095⟩,⟨(R u42 Z2143 42),(R Z5554 u38 38),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u122 (R Z3015 u106 106) 122),(R Z6410 u98 98),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨Z406,(R (R (R Z4209 u20 20) u84 84) u96 96),(R Z7284 u116 116),Z406⟩,⟨(R u122 Z1324 122),(R (R Z5139 u38 38) u96 96),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2347,(R Z5779 u36 36),Z2347,Z2347⟩,⟨(R u122 (R u94 Z3216 94) 122),(R Z6632 u104 104),(R u122 (R u94 Z3216 94) 122),(R u122 (R u94 Z3216 94) 122)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4570 u36 36),Z7619,(R u79 Z648 79)⟩,⟨Z1493,(R (R (R Z5248 u20 20) u36 36) u84 84),Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z5994,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,Z6814,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z7027,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4908 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1970,(R (R Z5379 u36 36) u86 86),Z1970,Z1970⟩,⟨(R u63 Z2814 63),(R Z6207 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z261,(R (R Z3984 u20 20) u84 84),(R Z7195 u104 104),Z261⟩,⟨Z1181,(R (R Z5019 u36 36) u76 76),Z1181,Z1181⟩,⟨Z2223,(R Z5617 u38 38),Z2223,Z2223⟩,⟨(R u127 Z3063 127),(R Z6467 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R (R Z4242 u20 20) u84 84),Z7338,Z459⟩,⟨Z1366,(R Z5161 u38 38),Z1366,Z1366⟩,⟨Z2383,(R Z5803 u38 38),Z2383,Z2383⟩,⟨(R u63 Z3247 63),(R Z6679 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4620 u38 38),Z7655,(R Z696 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5269 u20 20) u36 36) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6042,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,(R Z6875 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R Z7061 u104 104),(R u1 Z100 1)⟩,⟨Z937,(R (R (R Z4929 u20 20) u76 76) u84 84),Z937,Z937⟩,⟨Z2022,(R Z5409 u86 86),Z2022,Z2022⟩,⟨Z2870,Z6248,Z2870,Z2870⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4084 u36 36) u76 76),Z7232,(R Z298 u86 86)⟩,⟨Z1254,(R Z5050 u76 76),Z1254,Z1254⟩,⟨Z2248,(R (R Z5719 u38 38) u96 96),Z2248,Z2248⟩,⟨(R u63 Z3125 63),(R (R Z6543 u98 98) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,Z4320,Z7425,Z512⟩,⟨Z1394,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5828,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z6722,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z717 94),Z4718,(R Z7679 u116 116),(R u94 Z717 94)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5288 u20 20) u84 84),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2652,(R Z6090 u116 116),Z2652,Z2652⟩,⟨Z3500,Z6911,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3589,Z6942,(R u1 Z7 1)⟩,⟨(R u79 Z750 79),(R (R Z4783 u20 20) u84 84),(R Z7761 u98 98),(R u79 Z750 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5315 u86 86),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2744 113),(R Z6143 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3826,Z7139,(R (R Z167 u20 20) u36 36)⟩,⟨Z1049,(R Z4971 u76 76),Z1049,Z1049⟩,⟨Z2121,Z5518,Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z6310 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z354,Z4168,(R Z7269 u116 116),Z354⟩,⟨Z1290,(R (R Z5079 u38 38) u86 86),Z1290,Z1290⟩,⟨Z2319,(R (R Z5758 u36 36) u38 38),Z2319,Z2319⟩,⟨(R (R Z3200 u30 30) u58 58),(R Z6590 u116 116),(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩⟩,⟨⟨Z587,Z4492,(R Z7568 u98 98),Z587⟩,⟨Z1447,(R (R Z5233 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z5962,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z6767,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R Z7002 u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z768 15),(R (R Z4850 u38 38) u96 96),Z7835,(R u15 Z768 15)⟩,⟨Z1907,(R (R (R Z5364 u38 38) u86 86) u96 96),Z1907,Z1907⟩,⟨Z2790,Z6176,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z213 1),Z3878,Z7176,(R u1 Z213 1)⟩,⟨Z1129,(R (R Z5006 u76 76) u96 96),Z1129,Z1129⟩,⟨(R u42 Z2151 42),Z5573,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3024 63),(R Z6423 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4214 u20 20) u36 36) u84 84),(R Z7290 u116 116),(R u1 Z423 1)⟩,⟨Z1328,(R Z5146 u96 96),Z1328,Z1328⟩,⟨Z2352,(R Z5783 u36 36),Z2352,Z2352⟩,⟨(R u122 Z3220 122),(R Z6640 u104 104),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4578 u36 36),Z7625,(R u79 Z659 79)⟩,⟨(R u94 Z1536 94),(R (R Z5255 u20 20) u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2534 113),Z6006,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,Z6824,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R Z7034 u116 116),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R Z4913 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1974 u104 104),(R (R Z5385 u38 38) u86 86),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2834 127),Z6214,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4000,Z7200,(R Z272 u38 38)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5025 u38 38) u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2230,(R Z5664 u36 36),Z2230,Z2230⟩,⟨Z3091,Z6474,Z3091,Z3091⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4250 u20 20) u84 84),(R (R Z7355 u98 98) u104 104),(R u42 Z472 42)⟩,⟨Z1375,Z5170,Z1375,Z1375⟩,⟨Z2390,(R Z5807 u38 38),Z2390,Z2390⟩,⟨(R u127 Z3251 127),(R Z6690 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z704,Z4648,Z7662,Z704⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z5274 u20 20) u36 36) u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2594,(R Z6062 u98 98),Z2594,Z2594⟩,⟨Z3462,Z6886,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7100 u104 104),(R u65 Z116 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2028 u104 104),(R Z5414 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2883 u24 24),Z6260,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4098 u76 76),Z7236,(R u15 Z309 15)⟩,⟨Z1260,(R Z5056 u76 76),Z1260,Z1260⟩,⟨(R u42 Z2255 42),(R (R Z5724 u38 38) u96 96),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u63 Z3137 63),(R Z6550 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4348,(R Z7431 u116 116),(R u15 Z531 15)⟩,⟨Z1400,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1400,Z1400⟩,⟨Z2454,Z5853,Z2454,Z2454⟩,⟨(R u63 Z3269 63),Z6729,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z7685 u116 116),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),(R (R Z5299 u20 20) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6096,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3519,Z6915,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R Z6972 u98 98),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R (R Z4790 u38 38) u86 86),(R Z7780 u104 104),(R u79 Z754 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R Z5330 u36 36) u86 86),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z2757,Z6152,Z2757,Z2757⟩⟩,⟨⟨(R Z189 u76 76),Z3832,(R (R Z7155 u104 104) u116 116),(R Z189 u76 76)⟩,⟨(R Z1070 u86 86),(R Z4977 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2131 u106 106),(R Z5538 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u122 Z2998 122),(R Z6324 u104 104),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z4190 u20 20) u84 84) u86 86),(R Z7274 u104 104),(R Z378 u24 24)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5089,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2329,(R Z5763 u36 36),Z2329,Z2329⟩,⟨(R u122 Z3208 122),Z6608,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z591,(R (R Z4520 u38 38) u96 96),(R Z7575 u116 116),Z591⟩,⟨(R Z1471 u30 30),(R (R (R Z5237 u20 20) u36 36) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2518 49),Z5970,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R Z6783 u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,Z7012,(R u65 Z34 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4859 u36 36) u38 38),(R Z7846 u116 116),(R (R Z810 u76 76) u96 96)⟩,⟨Z1918,(R (R Z5370 u86 86) u96 96),Z1918,Z1918⟩,⟨Z2800,(R Z6194 u98 98),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z227 65),Z3882,Z7182,(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R (R Z5010 u76 76) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R Z5603 u96 96),Z2191,Z2191⟩,⟨(R u127 Z3045 127),Z6436,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4222 u20 20) u84 84),(R Z7300 u104 104),(R u65 Z440 65)⟩,⟨(R u122 (R u94 Z1332 94) 122),(R Z5152 u36 36),(R u122 (R u94 Z1332 94) 122),(R u122 (R u94 Z1332 94) 122)⟩,⟨(R u42 Z2360 42),(R Z5787 u36 36),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3232 63),Z6654,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z676,(R Z4592 u38 38),(R (R Z7645 u98 98) u104 104),Z676⟩,⟨(R (R u94 Z1549 94) u96 96),(R (R (R Z5260 u20 20) u84 84) u96 96),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6018 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R (R Z6841 u98 98) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,Z7044,(R u65 Z67 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4920 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1978,(R (R Z5389 u38 38) u86 86),Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R Z6222 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z282,Z4020,Z7221,Z282⟩,⟨Z1235,(R Z5030 u76 76),Z1235,Z1235⟩,⟨Z2237,(R (R Z5709 u36 36) u96 96),Z2237,Z2237⟩,⟨(R u122 Z3101 122),Z6488,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z491,(R (R Z4274 u36 36) u86 86),Z7368,Z491⟩,⟨Z1382,Z5186,Z1382,Z1382⟩,⟨Z2398,(R Z5812 u38 38),Z2398,Z2398⟩,⟨(R u127 Z3256 127),Z6696,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z708,Z4684,(R Z7669 u104 104),Z708⟩,⟨Z1659,(R (R (R Z5279 u20 20) u38 38) u84 84),Z1659,Z1659⟩,⟨(R u49 Z2609 49),Z6070,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,Z6896,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R Z7111 u104 104),(R u65 Z127 65)⟩,⟨(R Z964 u84 84),(R (R Z4939 u76 76) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2040,Z5431,Z2040,Z2040⟩,⟨(R u88 Z2900 88),Z6272,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4108 u76 76),(R Z7251 u98 98),(R u15 Z320 15)⟩,⟨Z1265,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1265,Z1265⟩,⟨Z2274,(R Z5731 u96 96),Z2274,Z2274⟩,⟨(R u127 Z3152 127),(R Z6556 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4376,(R Z7448 u98 98),(R u79 Z556 79)⟩,⟨Z1407,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1407,Z1407⟩,⟨Z2476,Z5858,Z2476,Z2476⟩,⟨(R u63 Z3273 63),Z6746,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4747 u76 76),(R (R Z7741 u98 98) u104 104),(R u15 Z734 15)⟩,⟨Z1798,(R (R Z5303 u20 20) u84 84),Z1798,Z1798⟩,⟨Z2700,Z6108,Z2700,Z2700⟩,⟨Z3536,Z6923,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z6977,(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R Z4815 u96 96),(R Z7815 u116 116),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R Z5339 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2775,(R Z6159 u116 116),Z2775,Z2775⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3861,Z7161,(R (R Z193 u76 76) u84 84)⟩,⟨Z1075,(R Z4985 u76 76),Z1075,Z1075⟩,⟨(R u42 Z2137 42),(R Z5546 u36 36),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u122 Z3009 122),Z6336,(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4200 u20 20) u84 84),Z7279,(R u88 Z391 88)⟩,⟨(R u94 Z1319 94),(R Z5116 u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2342,(R Z5774 u36 36),Z2342,Z2342⟩,⟨(R u94 Z3212 94),(R Z6618 u116 116),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4556 u36 36) u38 38),(R Z7598 u104 104),(R u15 Z634 15)⟩,⟨(R u94 Z1481 94),(R (R Z5244 u20 20) u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2526 113),Z5982,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z6790 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,(R Z7017 u104 104),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4874 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R (R Z5374 u36 36) u86 86),Z1923,Z1923⟩,⟨(R Z2804 u86 86),Z6202,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3954,Z7190,(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),(R (R Z5015 u36 36) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2214,(R Z5607 u96 96),Z2214,Z2214⟩,⟨(R u127 Z3056 127),Z6458,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4234 u20 20) u84 84),(R Z7333 u98 98),(R u65 Z449 65)⟩,⟨Z1343,(R Z5156 u36 36),Z1343,Z1343⟩,⟨Z2376,(R Z5793 u38 38),Z2376,Z2376⟩,⟨(R u63 Z3237 63),(R Z6664 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4608 u38 38),(R (R Z7649 u98 98) u116 116),(R Z692 u30 30)⟩,⟨Z1553,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1553,Z1553⟩,⟨(R u49 Z2544 49),Z6034,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,Z6861,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,Z7049,(R u1 Z89 1)⟩,⟨Z917,(R (R (R Z4925 u20 20) u76 76) u84 84),Z917,Z917⟩,⟨Z2002,(R Z5404 u86 86),Z2002,Z2002⟩,⟨(R u127 Z2852 127),Z6234,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z291,Z4048,(R Z7228 u98 98),Z291⟩,⟨Z1241,(R Z5043 u76 76),Z1241,Z1241⟩,⟨Z2242,(R (R Z5714 u36 36) u96 96),Z2242,Z2242⟩,⟨(R u122 Z3113 122),(R Z6539 u98 98),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4284 u86 86),(R Z7381 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1389,Z5192,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5824,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z6715,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4700,Z7674,(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5283 u20 20) u38 38) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6082,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z6905,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3799,(R Z7115 u116 116),Z139⟩,⟨Z969,(R (R Z4944 u76 76) u86 86),Z969,Z969⟩,⟨(R (R Z2053 u36 36) u38 38),Z5439,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2932 49),Z6280,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4122 u20 20) u84 84),(R Z7255 u98 98),(R u79 Z335 79)⟩,⟨Z1274,(R (R Z5067 u20 20) u84 84),Z1274,Z1274⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5748 u96 96),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3163 127),(R Z6562 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z573,Z4420,Z7459,Z573⟩,⟨(R Z1416 u20 20),(R (R (R Z5213 u20 20) u38 38) u84 84),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2492,Z5865,Z2492,Z2492⟩,⟨(R u127 Z3293 127),(R Z6754 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4771 u20 20) u84 84),(R (R Z7749 u98 98) u104 104),(R u79 Z742 79)⟩,⟨Z1809,(R (R Z5307 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u49 Z2719 49),Z6120,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,(R Z6929 u116 116),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z6939 u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R (R Z4779 u20 20) u84 84),(R (R Z7756 u98 98) u116 116),(R u79 Z747 79)⟩,⟨Z1817,(R (R Z5312 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u113 Z2738 113),Z6134,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3816,(R Z7133 u98 98),(R (R Z164 u20 20) u36 36)⟩,⟨Z1045,(R Z4966 u76 76),Z1045,Z1045⟩,⟨(R u42 Z2089 42),(R Z5510 u96 96),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2952 113),Z6298,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4152 u36 36),(R Z7262 u116 116),(R u79 Z346 79)⟩,⟨Z1286,(R (R Z5072 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2300,(R (R Z5755 u36 36) u38 38),Z2300,Z2300⟩,⟨Z3177,Z6580,Z3177,Z3177⟩⟩,⟨⟨Z582,Z4456,Z7481,Z582⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5227 u20 20) u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2503,Z5954,Z2503,Z2503⟩,⟨Z3318,Z6759,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,(R Z6995 u98 98),(R u65 Z26 65)⟩,⟨(R u15 Z765 15),(R Z4829 u38 38),(R Z7828 u104 104),(R u15 Z765 15)⟩,⟨Z1901,(R Z5349 u86 86),Z1901,Z1901⟩,⟨Z2781,Z6170,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z201 1),Z3873,Z7168,(R u1 Z201 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R (R Z5002 u36 36) u76 76) u96 96),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u42 Z2145 42),(R Z5555 u38 38),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u122 (R Z3016 u106 106) 122),(R Z6412 u98 98),(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4210 u20 20) u84 84) u96 96),Z7285,(R u1 Z414 1)⟩,⟨(R u94 Z1325 94),(R Z5140 u96 96),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2348,(R Z5780 u36 36),Z2348,Z2348⟩,⟨Z3217,(R Z6635 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z656 79),(R Z4572 u36 36),(R Z7620 u116 116),(R u79 Z656 79)⟩,⟨Z1499,(R (R Z5250 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z5996,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3373,(R Z6819 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3694,(R Z7028 u116 116),(R u1 Z43 1)⟩,⟨Z864,(R (R Z4910 u76 76) u96 96),Z864,Z864⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5380 u36 36) u86 86),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u63 Z2815 63),(R Z6208 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3988 u86 86),Z7197,(R Z269 u38 38)⟩,⟨(R u88 Z1218 88),(R (R Z5020 u36 36) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2224,(R Z5621 u38 38),Z2224,Z2224⟩,⟨Z3068,(R Z6468 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z462,(R (R Z4244 u20 20) u84 84),Z7339,Z462⟩,⟨Z1369,(R Z5164 u38 38),Z1369,Z1369⟩,⟨Z2384,(R Z5804 u38 38),Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z6682,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4628,(R Z7657 u116 116),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5271 u20 20) u36 36) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6044,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3456,Z6876,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,Z7070,(R u1 Z102 1)⟩,⟨(R Z938 u20 20),(R (R (R Z4931 u20 20) u76 76) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2024 u104 104),(R Z5411 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2871,(R Z6254 u98 98),Z2871,Z2871⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4086 u38 38) u76 76),Z7233,(R Z299 u86 86)⟩,⟨Z1256,(R Z5051 u76 76),Z1256,Z1256⟩,⟨Z2249,(R (R Z5721 u38 38) u96 96),Z2249,Z2249⟩,⟨(R u63 Z3127 63),(R (R Z6544 u98 98) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4332 u36 36),Z7426,(R u15 Z518 15)⟩,⟨Z1395,(R (R (R (R Z5197 u20 20) u84 84) u86 86) u96 96),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5829,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6724 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z719,Z4720,Z7680,Z719⟩,⟨Z1765,(R (R Z5290 u20 20) u84 84),Z1765,Z1765⟩,⟨Z2658,(R Z6092 u116 116),Z2658,Z2658⟩,⟨Z3505,Z6912,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R Z6943 u116 116),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R Z4785 u86 86),(R (R Z7763 u98 98) u116 116),(R u79 Z751 79)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5327 u86 86),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2745 113),(R Z6144 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z174,Z3829,Z7146,Z174⟩,⟨Z1063,(R Z4973 u76 76),Z1063,Z1063⟩,⟨Z2122,Z5519,Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R Z6312 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z366,Z4172,Z7270,Z366⟩,⟨Z1291,(R Z5083 u86 86),Z1291,Z1291⟩,⟨Z2321,(R (R Z5759 u36 36) u38 38),Z2321,Z2321⟩,⟨(R Z3201 u30 30),Z6594,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z588,Z4496,(R Z7571 u104 104),Z588⟩,⟨Z1464,(R (R Z5234 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u49 Z2510 49),Z5964,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,Z6774,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,Z7005,(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R Z4855 u96 96),(R Z7837 u116 116),(R u79 Z786 79)⟩,⟨Z1911,(R (R Z5365 u86 86) u96 96),Z1911,Z1911⟩,⟨Z2791,Z6182,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R Z7178 u98 98),(R u65 Z221 65)⟩,⟨Z1141,(R (R Z5007 u76 76) u96 96),Z1141,Z1141⟩,⟨(R u42 Z2154 42),(R Z5589 u38 38),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3025 63),Z6430,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4216 u20 20) u36 36) u84 84),Z7295,(R u1 Z426 1)⟩,⟨(R u122 Z1329 122),(R (R Z5148 u36 36) u38 38),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨(R u42 Z2354 42),(R Z5784 u36 36),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u122 (R u94 Z3221 94) 122),(R (R Z6642 u104 104) u116 116),(R u122 (R u94 Z3221 94) 122),(R u122 (R u94 Z3221 94) 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4580 u36 36),(R Z7627 u116 116),(R u79 Z660 79)⟩,⟨(R u94 Z1545 94),(R (R Z5256 u20 20) u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2535 113),Z6008,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z6825,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,Z7038,(R u65 Z63 65)⟩,⟨(R Z888 u20 20),(R Z4916 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1975 u98 98),(R (R Z5386 u38 38) u86 86),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u127 Z2837 127),Z6216,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4010 u36 36),Z7215,(R Z273 u38 38)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5026 u38 38) u76 76),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2231,(R Z5668 u36 36),Z2231,Z2231⟩,⟨(R Z3093 u58 58),Z6476,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4252 u20 20) u84 84),(R Z7357 u98 98),(R u42 Z475 42)⟩,⟨Z1376,Z5178,Z1376,Z1376⟩,⟨Z2394,(R Z5809 u38 38),Z2394,Z2394⟩,⟨(R u127 Z3252 127),(R Z6692 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4676,(R Z7664 u116 116),(R u94 Z705 94)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R Z5275 u20 20) u36 36) u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2595 49),(R Z6064 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,Z6889,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R Z7108 u98 98),(R u65 Z117 65)⟩,⟨Z960,(R (R (R Z4935 u20 20) u76 76) u84 84),Z960,Z960⟩,⟨Z2029,(R Z5415 u86 86),Z2029,Z2029⟩,⟨(R Z2884 u24 24),Z6264,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4100 u76 76),(R Z7248 u98 98),(R u15 Z315 15)⟩,⟨Z1261,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1261,Z1261⟩,⟨(R u42 Z2258 42),(R Z5726 u96 96),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3139 63),(R Z6551 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4352,Z7432,(R u79 Z550 79)⟩,⟨Z1401,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1401,Z1401⟩,⟨Z2465,Z5855,Z2465,Z2465⟩,⟨(R u63 Z3270 63),Z6731,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4737 u76 76),(R (R Z7734 u98 98) u104 104),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),(R (R Z5300 u20 20) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6102,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3524,Z6917,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z6973,(R u1 Z18 1)⟩,⟨(R u79 Z755 79),(R Z4795 u86 86),Z7792,(R u79 Z755 79)⟩,⟨Z1871,(R (R Z5331 u38 38) u86 86),Z1871,Z1871⟩,⟨Z2766,Z6154,Z2766,Z2766⟩⟩,⟨⟨(R Z190 u84 84),Z3854,(R Z7156 u104 104),(R Z190 u84 84)⟩,⟨(R Z1071 u86 86),(R Z4978 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2133 u106 106),(R Z5539 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u122 Z3002 122),Z6328,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4194 u20 20) u84 84),(R (R Z7275 u104 104) u116 116),(R u88 Z382 88)⟩,⟨(R u94 Z1315 94),(R Z5093 u38 38),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2330,(R Z5764 u36 36),Z2330,Z2330⟩,⟨(R u122 Z3209 122),Z6610,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z618,(R Z4530 u96 96),Z7576,Z618⟩,⟨(R u94 Z1478 94),(R (R (R Z5238 u20 20) u38 38) u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2521 49),Z5972,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3333,Z6784,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z7013 u116 116),Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4863 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1919,(R (R Z5371 u86 86) u96 96),Z1919,Z1919⟩,⟨(R Z2801 u86 86),(R Z6196 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,Z7183,(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),(R (R Z5011 u76 76) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2203,(R Z5604 u96 96),Z2203,Z2203⟩,⟨(R u127 Z3049 127),Z6442,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4224 u20 20) u84 84),(R Z7304 u116 116),(R u65 Z441 65)⟩,⟨(R u122 (R u94 Z1333 94) 122),(R Z5153 u36 36),(R u122 (R u94 Z1333 94) 122),(R u122 (R u94 Z1333 94) 122)⟩,⟨(R u42 Z2361 42),(R Z5788 u36 36),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3233 63),Z6656,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z680,(R Z4600 u38 38),(R Z7646 u98 98),Z680⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R (R Z5262 u20 20) u84 84) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2540 113),Z6022,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,(R Z6843 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R Z7046 u104 104),(R u65 Z69 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1984,(R Z5393 u86 86),Z1984,Z1984⟩,⟨(R u127 Z2847 127),(R Z6223 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z4028,Z7222,Z284⟩,⟨Z1236,(R Z5031 u76 76),Z1236,Z1236⟩,⟨Z2238,(R (R Z5711 u36 36) u96 96),Z2238,Z2238⟩,⟨Z3107,(R Z6534 u98 98),Z3107,Z3107⟩⟩,⟨⟨Z502,(R (R Z4276 u36 36) u86 86),(R Z7377 u104 104),Z502⟩,⟨Z1383,Z5187,Z1383,Z1383⟩,⟨(R Z2399 u106 106),(R Z5813 u38 38),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3257 127),(R Z6702 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4686,(R (R Z7670 u104 104) u116 116),(R u94 Z709 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5280 u20 20) u38 38) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6075 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,Z6899,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,Z7112,(R u65 Z128 65)⟩,⟨(R Z965 u84 84),(R (R (R Z4941 u76 76) u86 86) u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2050,(R Z5432 u96 96),Z2050,Z2050⟩,⟨(R (R Z2906 u104 104) u116 116),Z6274,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4114 u76 76),(R Z7252 u98 98),(R u79 Z328 79)⟩,⟨Z1267,(R (R (R Z5063 u20 20) u36 36) u84 84),Z1267,Z1267⟩,⟨Z2276,(R Z5738 u96 96),Z2276,Z2276⟩,⟨(R u127 Z3153 127),(R (R Z6558 u98 98) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4392,(R (R Z7450 u98 98) u116 116),(R u79 Z557 79)⟩,⟨Z1410,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1410,Z1410⟩,⟨Z2477,Z5859,Z2477,Z2477⟩,⟨(R u63 Z3274 63),Z6748,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4749 u76 76),(R (R Z7745 u98 98) u116 116),(R u15 Z735 15)⟩,⟨Z1799,(R (R Z5304 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u49 Z2706 49),Z6110,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3540,Z6924,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z6979 u116 116),(R u65 Z22 65)⟩,⟨(R u15 Z761 15),(R Z4816 u36 36),(R Z7818 u104 104),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),(R Z5340 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2776 u38 38),(R Z6160 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z194,Z3863,Z7163,Z194⟩,⟨Z1082,(R Z4986 u76 76),Z1082,Z1082⟩,⟨(R u42 Z2138 42),(R Z5547 u36 36),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6338 u116 116),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4202 u20 20) u84 84),(R Z7280 u116 116),(R u88 Z393 88)⟩,⟨(R u94 Z1320 94),(R Z5118 u38 38),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2343,(R Z5775 u36 36),Z2343,Z2343⟩,⟨(R u94 Z3213 94),(R Z6619 u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4558 u36 36),Z7601,(R u79 Z645 79)⟩,⟨(R u94 Z1482 94),(R (R Z5245 u20 20) u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2527 113),Z5984,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,Z6791,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R Z7018 u104 104),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4875 u38 38),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1958,(R (R Z5376 u36 36) u86 86),Z1958,Z1958⟩,⟨(R Z2805 u86 86),Z6203,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3976 u76 76),(R Z7192 u98 98),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),(R (R Z5016 u36 36) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2217,(R (R Z5608 u36 36) u38 38),Z2217,Z2217⟩,⟨(R u127 Z3057 127),Z6460,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4236 u20 20) u84 84),Z7334,(R u65 Z450 65)⟩,⟨Z1344,(R Z5157 u38 38),Z1344,Z1344⟩,⟨Z2377,(R Z5794 u38 38),Z2377,Z2377⟩,⟨(R u63 Z3238 63),Z6667,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,(R Z4610 u38 38),(R Z7650 u98 98),Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5266 u20 20) u84 84) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),Z6036,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,(R Z6864 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,(R Z7050 u116 116),(R u1 Z90 1)⟩,⟨Z934,(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96),Z934,Z934⟩,⟨Z2015,(R Z5405 u86 86),Z2015,Z2015⟩,⟨Z2855,Z6242,Z2855,Z2855⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4054 u20 20) u76 76) u84 84),Z7229,(R Z294 u86 86)⟩,⟨Z1242,(R Z5044 u76 76),Z1242,Z1242⟩,⟨(R u42 Z2243 42),(R (R Z5715 u36 36) u96 96),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3116,(R Z6540 u98 98),Z3116,Z3116⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4298 u86 86),Z7390,(R (R Z509 u76 76) u106 106)⟩,⟨Z1390,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5825,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z6716,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4712,(R Z7675 u116 116),(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5284 u20 20) u38 38) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6084,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z6907 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z7116,Z141⟩,⟨Z1023,(R (R Z4946 u76 76) u86 86),Z1023,Z1023⟩,⟨(R (R Z2056 u36 36) u38 38),Z5442,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6282 u116 116),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4124 u20 20) u84 84),Z7257,(R u79 Z340 79)⟩,⟨Z1280,(R (R Z5068 u20 20) u84 84),Z1280,Z1280⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5749 u96 96),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3164 127),(R Z6563 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z577,Z4424,(R Z7465 u116 116),Z577⟩,⟨(R Z1418 u20 20),(R (R Z5222 u20 20) u84 84),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2493,Z5871,Z2493,Z2493⟩,⟨(R u127 Z3295 127),Z6755,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4773 u20 20) u84 84) u96 96),(R (R Z7750 u98 98) u104 104),(R u79 Z743 79)⟩,⟨Z1812,(R (R Z5308 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2727 113),Z6121,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3559,Z6930,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,Z6940,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R (R Z4780 u20 20) u84 84),(R Z7757 u98 98),(R u79 Z748 79)⟩,⟨Z1853,(R Z5313 u86 86),Z1853,Z1853⟩,⟨(R u113 Z2739 113),Z6136,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3817,(R (R Z7134 u98 98) u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨Z1046,(R (R Z4968 u76 76) u96 96),Z1046,Z1046⟩,⟨Z2095,Z5515,Z2095,Z2095⟩,⟨(R u113 Z2953 113),Z6302,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,(R Z4156 u38 38),Z7263,Z349⟩,⟨Z1287,(R Z5074 u86 86),Z1287,Z1287⟩,⟨Z2317,(R (R Z5756 u36 36) u38 38),Z2317,Z2317⟩,⟨(R Z3198 u58 58),Z6584,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z585,Z4460,Z7484,Z585⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5231 u20 20) u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2504 u104 104),Z5958,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3319,(R Z6761 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R (R Z6998 u98 98) u116 116),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),Z4836,(R (R Z7830 u104 104) u116 116),(R u15 Z766 15)⟩,⟨Z1905,(R Z5350 u86 86),Z1905,Z1905⟩,⟨Z2782,Z6172,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z206 1),Z3874,(R Z7170 u116 116),(R u1 Z206 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z5003 u38 38) u76 76) u96 96),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u42 Z2147 42),Z5561,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u122 (R Z3017 u106 106) 122),Z6416,(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4211 u20 20) u84 84) u96 96),(R Z7287 u116 116),(R u1 Z415 1)⟩,⟨(R u94 Z1326 94),(R Z5143 u96 96),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u42 Z2349 42),(R Z5781 u36 36),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u94 Z3218 94),(R Z6636 u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4574 u36 36),Z7623,(R u79 Z657 79)⟩,⟨(R u94 Z1532 94),(R (R Z5253 u20 20) u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2532 113),Z5998,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,Z6820,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,Z7029,(R u1 Z44 1)⟩,⟨(R Z885 u20 20),(R (R Z4911 u36 36) u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5382 u38 38) u86 86),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u63 Z2821 63),Z6210,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3992,Z7198,(R Z270 u38 38)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5021 u38 38) u76 76),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2225,(R Z5623 u38 38),Z2225,Z2225⟩,⟨Z3071,Z6470,Z3071,Z3071⟩⟩,⟨⟨Z465,(R (R Z4246 u20 20) u84 84),(R Z7340 u116 116),Z465⟩,⟨Z1370,Z5166,Z1370,Z1370⟩,⟨Z2388,(R Z5805 u38 38),Z2388,Z2388⟩,⟨(R u127 Z3249 127),Z6683,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,Z4632,Z7658,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5272 u20 20) u36 36) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2574 113),Z6050,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3458,(R Z6881 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R Z7075 u104 104),(R u1 Z104 1)⟩,⟨(R Z939 u20 20),(R (R (R Z4932 u20 20) u76 76) u84 84),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2025 u104 104),(R Z5412 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2881 u24 24),(R Z6256 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z300,(R (R Z4088 u38 38) u76 76),Z7234,Z300⟩,⟨Z1257,(R Z5052 u76 76),Z1257,Z1257⟩,⟨Z2252,(R (R Z5722 u38 38) u96 96),Z2252,Z2252⟩,⟨(R u63 Z3128 63),(R Z6546 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4336 u38 38),(R Z7427 u104 104),(R u15 Z519 15)⟩,⟨Z1397,(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5830,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z6726,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4724,(R Z7682 u116 116),(R u15 Z726 15)⟩,⟨Z1782,(R (R Z5291 u20 20) u84 84),Z1782,Z1782⟩,⟨(R Z2668 u36 36),Z6094,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3506,Z6913,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z6961 u98 98),(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R (R Z4788 u86 86) u96 96),(R (R Z7766 u98 98) u116 116),(R u79 Z752 79)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z5328 u86 86),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2750,Z6148,Z2750,Z2750⟩⟩,⟨⟨Z180,Z3830,(R Z7152 u104 104),Z180⟩,⟨Z1064,(R Z4975 u76 76),Z1064,Z1064⟩,⟨Z2125,(R (R Z5533 u38 38) u96 96),Z2125,Z2125⟩,⟨(R u122 Z2992 122),Z6314,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z368,Z4174,(R Z7272 u104 104),Z368⟩,⟨Z1296,(R Z5084 u86 86),Z1296,Z1296⟩,⟨Z2326,(R (R Z5760 u36 36) u38 38),Z2326,Z2326⟩,⟨(R (R Z3202 u30 30) u58 58),Z6596,(R (R Z3202 u30 30) u58 58),(R (R Z3202 u30 30) u58 58)⟩⟩,⟨⟨Z589,Z4500,Z7573,Z589⟩,⟨Z1465,(R (R Z5235 u20 20) u84 84),Z1465,Z1465⟩,⟨(R u49 Z2514 49),Z5966,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,Z6777,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7006 u116 116),(R u65 Z31 65)⟩,⟨(R u79 Z788 79),(R Z4857 u96 96),(R Z7840 u116 116),(R u79 Z788 79)⟩,⟨Z1912,(R (R Z5367 u86 86) u96 96),Z1912,Z1912⟩,⟨Z2793,Z6186,Z2793,Z2793⟩⟩,⟨⟨(R u65 Z225 65),Z3880,Z7179,(R u65 Z225 65)⟩,⟨Z1142,(R (R Z5008 u76 76) u96 96),Z1142,Z1142⟩,⟨(R (R u42 Z2159 42) u58 58),(R (R Z5599 u38 38) u96 96),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u63 Z3030 63),Z6432,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4218 u20 20) u38 38) u84 84),(R Z7297 u98 98),(R u65 Z434 65)⟩,⟨(R u122 Z1330 122),(R Z5149 u36 36),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u42 Z2355 42),(R Z5785 u36 36),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u122 (R u94 Z3222 94) 122),(R (R Z6643 u104 104) u116 116),(R u122 (R u94 Z3222 94) 122),(R u122 (R u94 Z3222 94) 122)⟩⟩,⟨⟨Z669,(R Z4584 u36 36),(R Z7643 u98 98),Z669⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R (R (R Z5258 u20 20) u36 36) u84 84) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u113 Z2536 113),Z6012,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,(R Z6826 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,Z7041,(R u65 Z64 65)⟩,⟨Z889,(R Z4917 u76 76),Z889,Z889⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5387 u38 38) u86 86),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u127 Z2840 127),Z6218,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,(R Z4012 u36 36),Z7218,Z275⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5027 u38 38) u76 76),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2235,Z5698,Z2235,Z2235⟩,⟨(R Z3094 u58 58),Z6478,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4259 u86 86),(R (R Z7359 u98 98) u116 116),(R u42 Z478 42)⟩,⟨Z1377,Z5179,Z1377,Z1377⟩,⟨(R Z2395 u106 106),(R Z5810 u38 38),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3253 127),Z6694,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z706,Z4678,Z7665,Z706⟩,⟨(R Z1629 u30 30),(R (R (R Z5276 u20 20) u36 36) u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2597 49),Z6066,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R Z6891 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,Z7109,(R u65 Z118 65)⟩,⟨Z961,(R (R (R Z4936 u20 20) u76 76) u84 84),Z961,Z961⟩,⟨Z2038,(R Z5416 u86 86),Z2038,Z2038⟩,⟨(R Z2885 u24 24),(R Z6268 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4104 u76 76),(R Z7249 u98 98),(R u15 Z317 15)⟩,⟨Z1262,(R (R Z5059 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2261,(R Z5727 u96 96),Z2261,Z2261⟩,⟨(R u63 Z3140 63),(R Z6552 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4356,(R Z7444 u98 98),(R u79 Z551 79)⟩,⟨Z1404,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1404,Z1404⟩,⟨Z2469,Z5856,Z2469,Z2469⟩,⟨(R u63 Z3271 63),Z6736,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4738 u76 76),(R (R Z7738 u98 98) u116 116),(R u15 Z731 15)⟩,⟨Z1796,(R (R Z5301 u20 20) u84 84),Z1796,Z1796⟩,⟨(R (R Z2672 u20 20) u36 36),Z6104,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3528,Z6920,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,Z6974,(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R Z4797 u86 86),(R Z7794 u116 116),(R u79 Z757 79)⟩,⟨(R Z1892 u38 38),(R Z5336 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2768,Z6156,Z2768,Z2768⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3859,Z7159,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1072 u86 86),(R (R Z4980 u76 76) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2134 u106 106),(R Z5540 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u122 Z3004 122),Z6330,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4196 u20 20) u84 84),(R Z7276 u104 104),(R u88 Z385 88)⟩,⟨Z1317,(R Z5104 u96 96),Z1317,Z1317⟩,⟨Z2338,(R Z5766 u36 36),Z2338,Z2338⟩,⟨(R u122 (R u94 Z3210 94) 122),Z6612,(R u122 (R u94 Z3210 94) 122),(R u122 (R u94 Z3210 94) 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4532 u96 96),(R (R Z7590 u98 98) u104 104),(R u15 Z621 15)⟩,⟨(R u94 Z1479 94),(R (R Z5239 u20 20) u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2524 49),Z5978,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3341,Z6785,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,Z7014,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4864 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1920,(R (R Z5372 u86 86) u96 96),Z1920,Z1920⟩,⟨(R Z2802 u86 86),Z6198,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R Z7185 u116 116),(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2211,(R Z5605 u96 96),Z2211,Z2211⟩,⟨(R u127 Z3050 127),(R Z6454 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4230 u20 20) u84 84),Z7305,(R u65 Z446 65)⟩,⟨(R u122 Z1334 122),(R Z5154 u36 36),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2364,(R Z5791 u38 38),Z2364,Z2364⟩,⟨(R u63 Z3234 63),Z6660,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z682,(R Z4604 u38 38),(R Z7647 u98 98),Z682⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R (R Z5263 u20 20) u84 84) u96 96),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2541,Z6030,Z2541,Z2541⟩,⟨Z3420,(R Z6846 u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3733,Z7047,(R Z87 u98 98)⟩,⟨(R Z914 u84 84),(R (R (R Z4923 u20 20) u76 76) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1990,(R Z5395 u86 86),Z1990,Z1990⟩,⟨(R u127 Z2849 127),Z6226,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z286,Z4032,Z7223,Z286⟩,⟨Z1238,(R Z5034 u76 76),Z1238,Z1238⟩,⟨Z2240,(R (R Z5712 u36 36) u96 96),Z2240,Z2240⟩,⟨(R u122 Z3109 122),(R Z6536 u98 98),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4278 u38 38) u86 86),(R Z7378 u104 104),(R Z506 u76 76)⟩,⟨Z1387,Z5188,Z1387,Z1387⟩,⟨(R Z2400 u106 106),(R Z5814 u38 38),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3258 127),Z6713,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z710,Z4688,(R Z7671 u104 104),Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5281 u20 20) u38 38) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6078,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,Z6901,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,Z7113,(R u65 Z129 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4942 u36 36) u76 76) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5434 u38 38),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2912,Z6276,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),(R Z4116 u76 76),(R Z7253 u98 98),(R u79 Z331 79)⟩,⟨Z1271,(R (R (R Z5064 u20 20) u38 38) u84 84),Z1271,Z1271⟩,⟨Z2285,(R Z5739 u96 96),Z2285,Z2285⟩,⟨(R u127 Z3154 127),(R (R Z6559 u98 98) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4400,(R Z7451 u98 98),(R Z562 u76 76)⟩,⟨Z1413,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1413,Z1413⟩,⟨Z2478,Z5863,Z2478,Z2478⟩,⟨(R u127 Z3291 127),Z6749,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4751 u20 20) u84 84),(R Z7746 u98 98),(R u15 Z737 15)⟩,⟨Z1800,(R (R Z5305 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u49 Z2707 49),Z6112,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,(R Z6925 u104 104),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z6980,(R u65 Z23 65)⟩,⟨(R u15 Z762 15),Z4820,(R Z7821 u104 104),(R u15 Z762 15)⟩,⟨Z1897,(R (R Z5341 u86 86) u96 96),Z1897,Z1897⟩,⟨(R Z2777 u38 38),Z6162,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3864,(R Z7164 u116 116),(R u1 Z195 1)⟩,⟨Z1083,(R Z4987 u76 76),Z1083,Z1083⟩,⟨(R u42 Z2140 42),(R Z5548 u36 36),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u122 Z3013 122),Z6344,(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4204 u20 20) u84 84),Z7281,(R u88 Z396 88)⟩,⟨(R u122 (R u94 Z1321 94) 122),Z5125,(R u122 (R u94 Z1321 94) 122),(R u122 (R u94 Z1321 94) 122)⟩,⟨Z2344,(R Z5776 u36 36),Z2344,Z2344⟩,⟨(R u122 Z3214 122),Z6623,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4560 u36 36),(R (R Z7615 u104 104) u116 116),(R u79 Z646 79)⟩,⟨(R u94 Z1483 94),(R (R Z5246 u20 20) u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2528 113),(R Z5990 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,Z6812,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R (R Z7019 u104 104) u116 116),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1959,(R (R Z5377 u36 36) u86 86),Z1959,Z1959⟩,⟨Z2806,Z6204,Z2806,Z2806⟩⟩,⟨⟨Z244,Z3980,Z7193,Z244⟩,⟨Z1168,(R (R Z5017 u36 36) u76 76),Z1168,Z1168⟩,⟨Z2218,(R Z5611 u36 36),Z2218,Z2218⟩,⟨(R u127 Z3061 127),Z6462,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4238 u20 20) u84 84),Z7335,(R u65 Z452 65)⟩,⟨Z1345,(R Z5159 u38 38),Z1345,Z1345⟩,⟨Z2378,(R Z5795 u38 38),Z2378,Z2378⟩,⟨(R u63 Z3239 63),Z6668,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4612 u38 38),Z7652,(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5267 u20 20) u84 84) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6038,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3439,(R (R Z6866 u104 104) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,Z7051,(R u1 Z91 1)⟩,⟨Z935,(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84),Z935,Z935⟩,⟨Z2016,(R Z5406 u86 86),Z2016,Z2016⟩,⟨Z2859,Z6244,Z2859,Z2859⟩⟩,⟨⟨(R Z296 u86 86),(R (R (R Z4056 u20 20) u76 76) u84 84),Z7230,(R Z296 u86 86)⟩,⟨Z1247,(R Z5045 u76 76),Z1247,Z1247⟩,⟨(R u42 Z2245 42),(R (R Z5716 u36 36) u96 96),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3122 u116 116),(R (R Z6541 u98 98) u104 104),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4300 u86 86),(R Z7395 u116 116),(R Z510 u106 106)⟩,⟨Z1392,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5826,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z6719,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,Z4714,Z7676,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5286 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6086,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,Z6908,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3810,(R (R Z7130 u98 98) u104 104),Z146⟩,⟨Z1025,(R (R Z4948 u76 76) u86 86),Z1025,Z1025⟩,⟨Z2083,(R (R Z5464 u36 36) u38 38),Z2083,Z2083⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6284 u116 116),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u79 Z341 79),Z4140,(R Z7258 u104 104),(R u79 Z341 79)⟩,⟨Z1282,(R (R Z5069 u20 20) u84 84),Z1282,Z1282⟩,⟨(R Z2293 u76 76),(R Z5751 u96 96),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3165 127),(R Z6564 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,(R Z4436 u38 38),(R (R Z7471 u104 104) u116 116),Z579⟩,⟨(R Z1420 u20 20),(R (R (R Z5224 u20 20) u84 84) u96 96),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2499,Z5882,Z2499,Z2499⟩,⟨(R u127 Z3296 127),Z6756,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4774 u20 20) u36 36) u84 84),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u79 Z744 79)⟩,⟨Z1813,(R (R Z5309 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u113 Z2731 113),Z6122,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3564,Z6934,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,Z6941,(R u1 Z6 1)⟩,⟨(R u79 Z749 79),(R (R Z4782 u20 20) u84 84),(R (R Z7760 u98 98) u116 116),(R u79 Z749 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z5314 u86 86),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2743 113),Z6140,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3823,(R Z7135 u98 98),(R (R Z166 u20 20) u36 36)⟩,⟨Z1048,(R (R Z4970 u38 38) u76 76),Z1048,Z1048⟩,⟨Z2109,Z5517,Z2109,Z2109⟩,⟨(R u113 Z2955 113),Z6304,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z4160,Z7267,Z353⟩,⟨Z1288,(R Z5075 u86 86),Z1288,Z1288⟩,⟨Z2318,(R (R Z5757 u36 36) u38 38),Z2318,Z2318⟩,⟨(R (R Z3199 u30 30) u58 58),Z6588,(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩⟩,⟨⟨Z586,(R Z4480 u38 38),(R Z7486 u116 116),Z586⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5232 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R Z2505 u104 104),Z5960,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3320,Z6762,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R Z6999 u98 98),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R (R Z4849 u36 36) u96 96),(R Z7834 u116 116),(R u15 Z767 15)⟩,⟨Z1906,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1906,Z1906⟩,⟨Z2787,Z6174,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z211 1),Z3875,Z7175,(R u1 Z211 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5004 u76 76) u96 96),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u42 Z2149 42),Z5572,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3018,(R Z6422 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4212 u20 20) u84 84) u96 96),Z7288,(R u1 Z420 1)⟩,⟨(R u122 (R u94 Z1327 94) 122),(R Z5144 u96 96),(R u122 (R u94 Z1327 94) 122),(R u122 (R u94 Z1327 94) 122)⟩,⟨Z2351,(R Z5782 u36 36),Z2351,Z2351⟩,⟨(R u94 Z3219 94),(R Z6639 u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4576 u36 36),(R Z7624 u116 116),(R u79 Z658 79)⟩,⟨(R u94 Z1533 94),(R (R Z5254 u20 20) u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2533 113),(R Z6002 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3376,(R Z6822 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3704,Z7032,(R u1 Z45 1)⟩,⟨(R Z886 u20 20),(R (R Z4912 u38 38) u76 76),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5384 u38 38) u86 86),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u63 Z2826 63),Z6212,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z271 u38 38),Z3996,(R Z7199 u116 116),(R Z271 u38 38)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5023 u38 38) u76 76),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2229,(R Z5624 u38 38),Z2229,Z2229⟩,⟨Z3080,Z6472,Z3080,Z3080⟩⟩,⟨⟨Z471,(R (R Z4248 u20 20) u84 84),Z7341,Z471⟩,⟨Z1371,Z5167,Z1371,Z1371⟩,⟨Z2389,(R Z5806 u38 38),Z2389,Z2389⟩,⟨(R u127 Z3250 127),Z6684,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4636,(R Z7660 u104 104),(R u94 Z703 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5273 u20 20) u36 36) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6054,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3460,Z6884,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z7080,(R u65 Z115 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4933 u20 20) u76 76) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2027 u104 104),(R Z5413 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2882 u24 24),Z6258,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4092 u76 76),(R Z7235 u116 116),(R u15 Z308 15)⟩,⟨Z1259,(R Z5053 u76 76),Z1259,Z1259⟩,⟨(R u42 Z2254 42),(R (R Z5723 u38 38) u96 96),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3136 63),(R Z6548 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4340,Z7429,(R u15 Z524 15)⟩,⟨Z1398,(R (R (R (R Z5199 u20 20) u38 38) u84 84) u86 86),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5831,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6728 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4733 u76 76),Z7683,(R u15 Z727 15)⟩,⟨(R Z1786 u36 36),(R (R Z5298 u20 20) u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2669 u20 20),Z6095,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3517,(R Z6914 u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R Z6964 u104 104),(R u1 Z11 1)⟩,⟨(R u79 Z753 79),(R (R Z4789 u36 36) u86 86),Z7774,(R u79 Z753 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5329 u86 86) u96 96),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2753,Z6150,Z2753,Z2753⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3831,(R Z7153 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1065,(R Z4976 u76 76),Z1065,Z1065⟩,⟨(R Z2130 u106 106),(R Z5536 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 Z2995 122),Z6316,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R Z377 u24 24),Z4176,(R Z7273 u104 104),(R Z377 u24 24)⟩,⟨Z1302,(R Z5087 u86 86),Z1302,Z1302⟩,⟨Z2327,(R Z5762 u36 36),Z2327,Z2327⟩,⟨(R (R Z3203 u30 30) u58 58),(R Z6603 u104 104),(R (R Z3203 u30 30) u58 58),(R (R Z3203 u30 30) u58 58)⟩⟩,⟨⟨Z590,(R (R Z4514 u36 36) u96 96),Z7574,Z590⟩,⟨(R Z1470 u30 30),(R (R (R Z5236 u20 20) u84 84) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2515 49),Z5968,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,Z6781,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,Z7007,(R u65 Z32 65)⟩,⟨(R u79 Z793 79),(R Z4858 u96 96),Z7844,(R u79 Z793 79)⟩,⟨Z1913,(R (R Z5369 u86 86) u96 96),Z1913,Z1913⟩,⟨Z2796,Z6188,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R Z7181 u104 104),(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R (R Z5009 u76 76) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R Z5600 u96 96),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6434,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4220 u20 20) u38 38) u84 84),Z7298,(R u65 Z437 65)⟩,⟨(R u94 Z1331 94),(R Z5151 u36 36),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2358,(R Z5786 u36 36),Z2358,Z2358⟩,⟨(R u94 Z3223 94),(R Z6647 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z671,(R Z4586 u36 36),(R Z7644 u98 98),Z671⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R (R (R Z5259 u20 20) u38 38) u84 84) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u113 Z2537 113),Z6016,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,Z6827,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R Z7043 u98 98),(R u65 Z66 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4919 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1977,(R (R Z5388 u38 38) u86 86),Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6220,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z277,(R Z4016 u38 38),(R Z7220 u104 104),Z277⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5028 u38 38) u76 76),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2236,(R (R (R Z5708 u36 36) u38 38) u96 96),Z2236,Z2236⟩,⟨(R u122 Z3100 122),(R Z6482 u116 116),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨Z480,(R Z4267 u86 86),(R Z7363 u104 104),Z480⟩,⟨Z1381,Z5183,Z1381,Z1381⟩,⟨(R Z2397 u106 106),(R Z5811 u38 38),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3254 127),Z6695,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4680,(R Z7668 u104 104),(R u94 Z707 94)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z5277 u20 20) u38 38) u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2598 49),Z6068,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R Z6894 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,Z7110,(R u65 Z126 65)⟩,⟨Z962,(R (R Z4938 u76 76) u86 86),Z962,Z962⟩,⟨Z2039,Z5418,Z2039,Z2039⟩,⟨(R u88 Z2889 88),Z6270,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4106 u76 76),(R (R Z7250 u98 98) u104 104),(R u15 Z318 15)⟩,⟨Z1264,(R (R Z5060 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2273,(R Z5730 u96 96),Z2273,Z2273⟩,⟨(R u127 Z3151 127),(R Z6554 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4368,(R (R Z7446 u98 98) u104 104),(R u79 Z555 79)⟩,⟨Z1406,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1406,Z1406⟩,⟨Z2475,Z5857,Z2475,Z2475⟩,⟨(R u63 Z3272 63),(R Z6741 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4740 u76 76) u96 96),(R Z7739 u98 98),(R u15 Z732 15)⟩,⟨Z1797,(R (R Z5302 u20 20) u84 84),Z1797,Z1797⟩,⟨(R (R Z2673 u20 20) u36 36),Z6106,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3531,(R Z6922 u98 98),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R Z6975 u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R Z4798 u86 86),Z7810,(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),(R Z5337 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6158 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3860,(R Z7160 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1074 u86 86),(R (R Z4982 u38 38) u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2135,(R Z5543 u36 36),Z2135,Z2135⟩,⟨(R u122 Z3006 122),Z6334,(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨Z390,(R (R Z4198 u20 20) u84 84),Z7278,Z390⟩,⟨(R u122 Z1318 122),Z5111,(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2341,(R Z5767 u36 36),Z2341,Z2341⟩,⟨Z3211,Z6616,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4554 u36 36) u38 38),Z7597,(R u15 Z622 15)⟩,⟨(R u94 Z1480 94),(R (R Z5243 u20 20) u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2525 113),Z5980,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,(R Z6786 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R Z7016 u104 104),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4867 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1922,(R (R (R Z5373 u36 36) u38 38) u86 86),Z1922,Z1922⟩,⟨(R Z2803 u86 86),Z6200,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,Z7186,(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),(R (R Z5013 u36 36) u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2212,(R Z5606 u96 96),Z2212,Z2212⟩,⟨(R u127 Z3051 127),(R Z6456 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4232 u20 20) u84 84),(R Z7325 u104 104),(R u65 Z447 65)⟩,⟨Z1341,(R Z5155 u36 36),Z1341,Z1341⟩,⟨(R u42 Z2367 42),(R Z5792 u38 38),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3235 63),(R Z6663 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z689,(R Z4606 u38 38),(R Z7648 u98 98),Z689⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R (R Z5264 u20 20) u84 84) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u49 Z2542 49),Z6032,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,Z6854,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7048,Z88⟩,⟨(R Z915 u86 86),(R (R (R Z4924 u20 20) u76 76) u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2001,(R Z5396 u86 86),Z2001,Z2001⟩,⟨(R u127 Z2850 127),Z6228,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z288,Z4036,Z7225,Z288⟩,⟨Z1239,(R Z5042 u76 76),Z1239,Z1239⟩,⟨Z2241,(R (R Z5713 u36 36) u96 96),Z2241,Z2241⟩,⟨(R u122 Z3110 122),(R Z6538 u98 98),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4280 u38 38) u86 86),(R (R Z7380 u104 104) u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1388,Z5189,Z1388,Z1388⟩,⟨Z2401,(R Z5816 u38 38),Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z6714,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4696,Z7673,(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5282 u20 20) u38 38) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6080,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,Z6902,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,Z7114,(R u65 Z130 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4943 u38 38) u76 76) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5438,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2927 49),Z6278,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4120 u76 76),(R (R Z7254 u98 98) u116 116),(R u79 Z334 79)⟩,⟨Z1273,(R (R Z5065 u20 20) u84 84),Z1273,Z1273⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5743 u96 96),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3162 127),(R (R Z6560 u98 98) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z568,Z4408,(R Z7458 u116 116),Z568⟩,⟨(R Z1415 u20 20),(R (R (R Z5212 u20 20) u36 36) u84 84),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2479,Z5864,Z2479,Z2479⟩,⟨(R u127 Z3292 127),Z6752,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4758 u36 36),(R (R Z7748 u98 98) u104 104),(R u15 Z741 15)⟩,⟨Z1808,(R (R Z5306 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u49 Z2717 49),Z6118,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,Z6927,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z6992 u98 98),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),Z4822,(R Z7823 u104 104),(R u15 Z763 15)⟩,⟨Z1899,(R (R Z5343 u38 38) u86 86),Z1899,Z1899⟩,⟨(R Z2778 u38 38),Z6163,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3866,Z7165,(R u1 Z199 1)⟩,⟨Z1086,(R Z4988 u76 76),Z1086,Z1086⟩,⟨(R u42 Z2141 42),(R Z5553 u38 38),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u122 (R Z3014 u106 106) 122),Z6404,(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4208 u20 20) u84 84),Z7283,(R Z401 u104 104)⟩,⟨(R u122 Z1323 122),(R (R Z5138 u36 36) u96 96),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2345,(R Z5777 u36 36),Z2345,Z2345⟩,⟨(R u122 Z3215 122),(R Z6631 u104 104),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4568 u36 36),(R Z7616 u104 104),(R u79 Z647 79)⟩,⟨Z1491,(R (R (R Z5247 u20 20) u84 84) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R Z5992 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,Z6813,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R Z7020 u104 104),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4905 u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1960,(R (R Z5378 u36 36) u86 86),Z1960,Z1960⟩,⟨(R u63 Z2811 63),(R Z6206 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z247,(R (R Z3982 u20 20) u84 84),Z7194,Z247⟩,⟨Z1171,(R (R Z5018 u36 36) u76 76),Z1171,Z1171⟩,⟨Z2219,(R Z5612 u36 36),Z2219,Z2219⟩,⟨(R u127 Z3062 127),(R Z6466 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R (R Z4240 u20 20) u84 84),(R Z7336 u104 104),Z455⟩,⟨Z1364,(R Z5160 u38 38),Z1364,Z1364⟩,⟨Z2382,(R Z5802 u38 38),Z2382,Z2382⟩,⟨(R u63 Z3242 63),Z6674,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4616 u38 38),(R Z7653 u104 104),(R Z695 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R (R Z5268 u20 20) u36 36) u38 38) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6040,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,(R Z6867 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7056,(R u1 Z92 1)⟩,⟨Z936,(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84),Z936,Z936⟩,⟨Z2019,(R Z5408 u86 86),Z2019,Z2019⟩,⟨Z2860,Z6246,Z2860,Z2860⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4082 u36 36) u76 76),(R Z7231 u104 104),(R Z297 u86 86)⟩,⟨Z1251,(R Z5047 u76 76),Z1251,Z1251⟩,⟨(R u42 Z2246 42),(R (R Z5717 u38 38) u96 96),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3124,(R (R Z6542 u98 98) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4316,(R Z7424 u98 98),(R (R Z511 u76 76) u106 106)⟩,⟨Z1393,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5827,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R Z6721 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u94 Z716 94),Z4716,Z7678,(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5287 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2645 u116 116),Z6088,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3498,(R Z6910 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3811,(R Z7131 u98 98),(R Z162 u20 20)⟩,⟨Z1032,(R (R Z4949 u76 76) u86 86),Z1032,Z1032⟩,⟨(R u42 Z2084 42),(R Z5465 u36 36),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6286,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u79 Z343 79),Z4144,Z7260,(R u79 Z343 79)⟩,⟨Z1283,(R (R Z5070 u20 20) u84 84),Z1283,Z1283⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5752 u96 96),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3166 127),(R Z6575 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z580,Z4440,(R Z7472 u104 104),Z580⟩,⟨Z1424,(R (R (R Z5225 u20 20) u36 36) u84 84),Z1424,Z1424⟩,⟨(R Z2501 u104 104),(R Z5915 u98 98),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3298 127),(R Z6757 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4775 u20 20) u38 38) u84 84),(R (R Z7752 u98 98) u104 104),(R u79 Z745 79)⟩,⟨Z1814,(R (R Z5310 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u113 Z2732 113),(R Z6130 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3577,(R Z6936 u98 98),Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35563 ok35563)
