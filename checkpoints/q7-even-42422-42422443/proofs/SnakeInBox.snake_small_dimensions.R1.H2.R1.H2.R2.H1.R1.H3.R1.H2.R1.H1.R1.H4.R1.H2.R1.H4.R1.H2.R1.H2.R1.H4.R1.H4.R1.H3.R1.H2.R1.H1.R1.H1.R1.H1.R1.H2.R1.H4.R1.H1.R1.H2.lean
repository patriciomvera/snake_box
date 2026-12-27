import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s11143 : Store4 := (node (node (node (node (node (lf 1106053) (lf 139100905906333) (lf 3506553) (lf 120958896275516)) (node (lf 13892968591) (lf 1712335) (lf 116558702215196) (lf 13892968591)) (node (lf 2214830105) (lf 9445746397716005126304) (lf 9127264264) (lf 2214830105)) (node (lf 103365704237220) (lf 1056887) (lf 846766897147379748) (lf 103365704237220))) (node (node (lf 11074117765) (lf 1613893) (lf 13087506460) (lf 13959528528)) (node (lf 1220629) (lf 1108007568553853078) (lf 13825065000) (lf 1220629)) (node (lf 29140078370853) (lf 1957999) (lf 9395634188) (lf 29140078370853)) (node (lf 133603213631667) (lf 2105597) (lf 846770192460939306) (lf 133603213631667))) (node (node (lf 9731907717) (lf 5436432453) (lf 13087752250) (lf 9731907717)) (node (lf 1269787) (lf 8389402717) (lf 11677368366) (lf 1269787)) (node (lf 26940786663433) (lf 139104664576213) (lf 8117477196528920117260) (lf 26940786663433)) (node (lf 1107989974220062870) (lf 3244337) (lf 12616958000) (lf 1107989974220062870))) (node (node (lf 95117487743109) (lf 7315628045) (lf 1008885487810969616) (lf 95117487743109)) (node (lf 85837127663781805736230924) (lf 1135030266232520860) (lf 123157785346106) (lf 85837127663781805736230924)) (node (lf 24741897609229) (lf 8389615675) (lf 91270471270436) (lf 24741897609229)) (node (lf 9224227824150619963546) (lf 3359067) (lf 13153894456) (lf 9224227824150619963546)))) (node (node (node (lf 1597573) (lf 138551150084252) (lf 3416479) (lf 111063828348996)) (node (lf 82209907356971112272592904) (lf 1843409) (lf 11543085096) (lf 82209907356971112272592904)) (node (lf 6509830161) (lf 1925283) (lf 7674755336560062316552) (lf 6509830161)) (node (lf 26941189349415) (lf 974959) (lf 8117477209723059650596) (lf 26941189349415))) (node (node (lf 4764803079) (lf 1630405) (lf 837764099630121004) (lf 4764803079)) (node (lf 46732801187861) (lf 9224371956933029675210) (lf 16912449576) (lf 46732801187861)) (node (lf 11074289796) (lf 1958063) (lf 936825693676175372) (lf 11074289796)) (node (lf 64324987412501) (lf 3375377) (lf 990885382684278826) (lf 64324987412501))) (node (node (lf 11476770955) (lf 7315480645) (lf 14228676692) (lf 11476770955)) (node (lf 6107389979) (lf 68725718556701) (lf 119858445107246) (lf 6107389979)) (node (lf 102816082665643) (lf 8121147479) (lf 936825695555420172) (lf 102816082665643)) (node (lf 66524279136281) (lf 3424567) (lf 13153894448) (lf 66524279136281))) (node (node (lf 774698310208405636) (lf 61028197556295) (lf 94560953106456) (lf 774698310208405636)) (node (lf 121506572181645) (lf 778319) (lf 123159932829786) (lf 121506572181645)) (node (lf 26941055082509) (lf 16980598971) (lf 7674611236765148987428) (lf 26941055082509)) (node (lf 33539064504349) (lf 3408225) (lf 111057922768952) (lf 33539064504349)))) (node (node (node (lf 1335435) (lf 1564859) (lf 3383707) (lf 13154222148)) (node (lf 114908697043081) (lf 120410953392339) (lf 95661001654312) (lf 114908697043081)) (node (lf 303139) (lf 7315693605) (lf 9127690248) (lf 303139)) (node (lf 1071961176664260750) (lf 2105583) (lf 9002947946860493013028) (lf 1071961176664260750))) (node (node (lf 11208302727) (lf 1613961) (lf 13087653934) (lf 11208302727)) (node (lf 3691192343) (lf 9224371956382669815962) (lf 102266124582956) (lf 3691192343)) (node (lf 88859811084653856798556166) (lf 16443662515) (lf 103363488743436) (lf 88859811084653856798556166)) (node (lf 64324987297813) (lf 3391773) (lf 846770195682263082) (lf 64324987297813))) (node (node (lf 13624500363) (lf 7315480589) (lf 15033720928) (lf 13624500363)) (node (lf 14698127515) (lf 139103053766869) (lf 954858786567913518) (lf 14698127515)) (node (lf 8633913990596238000266) (lf 1693423836756623476) (lf 7674584206371291693076) (lf 8633913990596238000266)) (node (lf 66524279021593) (lf 3547567) (lf 111057922768944) (lf 66524279021593))) (node (node (lf 3154255887) (lf 8781650092566125297806) (lf 426008) (lf 3154255887)) (node (lf 221207) (lf 1827023) (lf 12819152934) (lf 221207)) (node (lf 59926672416781) (lf 114852675792889672658419804) (lf 882795691481890852) (lf 59926672416781)) (node (lf 68723570860061) (lf 3514795) (lf 14093533240) (lf 68723570860061)))) (node (node (node (lf 4630814725) (lf 1614019) (lf 774708756574732316) (lf 936859780415881290)) (node (lf 936836693155217544) (lf 46734814781461) (lf 113254932578344) (lf 936836693155217544)) (node (lf 1368227) (lf 16040943787) (lf 738667311950757900) (lf 1368227)) (node (lf 26941189333009) (lf 9445859000902036996286) (lf 11140464678) (lf 26941189333009))) (node (node (lf 1122313) (lf 6107553867) (lf 548916) (lf 1122313)) (node (lf 14429905047) (lf 68725987057755) (lf 119858310889516) (lf 14429905047)) (node (lf 26940786663461) (lf 68727597867093) (lf 8117450174931155845132) (lf 26940786663461)) (node (lf 100617327796375) (lf 3195173) (lf 134151828045866) (lf 100617327796375))) (node (node (lf 3020136461) (lf 7315529741) (lf 16913031292) (lf 3020136461)) (node (lf 85837127537679366701088780) (lf 123709890928797) (lf 14227767348) (lf 85837127537679366701088780)) (node (lf 33538393350187) (lf 1693423836756607032) (lf 9932570644) (lf 33538393350187)) (node (lf 102816351084699) (lf 3457357) (lf 7453367409167124955186) (lf 102816351084699))) (node (node (lf 11745239183) (lf 6510223439) (lf 10469310492) (lf 11745239183)) (node (lf 1319055) (lf 106390194929471084095471648) (lf 1826924) (lf 1319055)) (node (lf 59927477723149) (lf 1153060609606975708) (lf 936838887815708708) (lf 59927477723149)) (node (lf 68723570745373) (lf 3252619) (lf 882808888305942588) (lf 68723570745373))))) (node (node (node (node (lf 1138821) (lf 138551150198956) (lf 3219847) (lf 12617351228)) (node (lf 1187857) (lf 14027448465) (lf 123155772080156) (lf 1187857)) (node (lf 6509830173) (lf 1153045214564843680) (lf 7453367386077380771848) (lf 6509830173)) (node (lf 95119165653132) (lf 1056879) (lf 7453367401470543560740) (lf 95119165653132))) (node (node (lf 13221601413) (lf 11953940565910645915652) (lf 1335336) (lf 13221601413)) (node (lf 29139004497941) (lf 9076798001593970114710) (lf 14227767336) (lf 29139004497941)) (node (lf 88255274378863047984037892) (lf 7449731119) (lf 76973062094860) (lf 88255274378863047984037892)) (node (lf 133602945163411) (lf 17249050849) (lf 909820588183650346) (lf 133602945163411))) (node (node (lf 79174032212100) (lf 7315529803) (lf 13825761358) (lf 79174032212100)) (node (lf 1946378259) (lf 6510321693) (lf 954858784151732270) (lf 1946378259)) (node (lf 31339370061861) (lf 138554908754132) (lf 909804097791148044) (lf 31339370061861)) (node (lf 9076653868811560468630) (lf 3326259) (lf 103361341259824) (lf 9076653868811560468630))) (node (node (lf 95118293082253) (lf 12249124504285802479684) (lf 94567664025616) (lf 95118293082253)) (node (lf 103914386186381) (lf 1135030266232471708) (lf 123159127523406) (lf 103914386186381)) (node (lf 59926403964965) (lf 8255135803) (lf 765702099828031524) (lf 59926403964965)) (node (lf 9224227823600260169882) (lf 3391835) (lf 107759387836472) (lf 9224227823600260169882)))) (node (node (node (lf 1138823) (lf 516155) (lf 3506557) (lf 8117477227315245695044)) (node (lf 82209907429036952849072140) (lf 15101206673) (lf 963864884028997672) (lf 82209907429036952849072140)) (node (lf 10805813393) (lf 1990851) (lf 8117477194329896861704) (lf 10805813393)) (node (lf 91277957943850287122169870) (lf 115457138689183988937637950) (lf 909817291930681380) (lf 91277957943850287122169870))) (node (node (lf 4765048839) (lf 1712327) (lf 11544059948) (lf 4765048839)) (node (lf 85771907383428) (lf 8191345281055680184474) (lf 95669054717996) (lf 85771907383428)) (node (lf 94569074278532) (lf 16040714415) (lf 9395699724) (lf 94569074278532)) (node (lf 31339638464533) (lf 3457297) (lf 93465736511530) (lf 31339638464533))) (node (node (lf 13624254603) (lf 5033730061) (lf 14362894422) (lf 13624254603)) (node (lf 10537361555) (lf 8389369885) (lf 123156980039726) (lf 10537361555)) (node (lf 129204361732267) (lf 8121147447) (lf 9396125708) (lf 129204361732267)) (node (lf 31339638497305) (lf 3359035) (lf 107759387836464) (lf 31339638497305))) (node (node (lf 774704907479523466) (lf 100949364644900102929465358) (lf 327704) (lf 774704907479523466)) (node (lf 121508719730837) (lf 1843423) (lf 138553498501216) (lf 121508719730837)) (node (lf 59926672416805) (lf 16846119099) (lf 93469494558756) (lf 59926672416805)) (node (lf 68723570860085) (lf 3440993) (lf 13959299128) (lf 68723570860085)))) (node (node (node (lf 1597579) (lf 1564855) (lf 10939924496) (lf 990899677409542212)) (node (lf 936828446616682632) (lf 133605361361107) (lf 11677319208) (lf 936828446616682632)) (node (lf 319523) (lf 6778560549) (lf 738667307924226060) (lf 319523)) (node (lf 1071961176664227982) (lf 2056439) (lf 11006738468) (lf 1071961176664227982))) (node (node (lf 11208351879) (lf 1712265) (lf 102265520603188) (lf 11208351879)) (node (lf 5838675991) (lf 1810525) (lf 113261241024556) (lf 5838675991)) (node (lf 100067236438178) (lf 16309182643) (lf 7453367388276404027404) (lf 100067236438178)) (node (lf 93091568025198314593222676) (lf 3490077) (lf 909820590465564714) (lf 93091568025198314593222676))) (node (node (lf 1155085) (lf 7315529797) (lf 15033983072) (lf 1155085)) (node (lf 12550627475) (lf 121510733455517) (lf 12214255668) (lf 12550627475)) (node (lf 8633913991695749628042) (lf 13872528070710259515448) (lf 90169885884436) (lf 8633913991695749628042)) (node (lf 94905178124558541550665754) (lf 3342661) (lf 13959299120) (lf 94905178124558541550665754))) (node (node (lf 5301739535) (lf 8781650092566125265038) (lf 12214255640) (lf 5301739535)) (node (lf 86441664369572614215221262) (lf 12987084341976450695248) (lf 14966882372) (lf 86441664369572614215221262)) (node (lf 33538124849165) (lf 114852675792889672658288700) (lf 936838887815643172) (lf 33538124849165)) (node (lf 33538661785629) (lf 3539297) (lf 14764703800) (lf 33538661785629)))) (node (node (node (lf 9463472261) (lf 1630403) (lf 89620667072540) (lf 945866979670638666)) (node (lf 12013707411) (lf 1098999269653364884) (lf 119852807651368) (lf 12013707411)) (node (lf 1400995) (lf 15772246187) (lf 6936741460621285212172) (lf 1400995)) (node (lf 26941055115281) (lf 8658067577) (lf 11140530214) (lf 26941055115281))) (node (node (lf 22541666230281) (lf 1053962173398212802) (lf 1597492) (lf 22541666230281)) (node (lf 31337759285257) (lf 53332555816989) (lf 123156845821996) (lf 31337759285257)) (node (lf 31338833174565) (lf 68727597867061) (lf 882782500026875916) (lf 31338833174565)) (node (lf 855784546461073558) (lf 3326245) (lf 107756703383600) (lf 855784546461073558))) (node (node (lf 86321394720907) (lf 7315628101) (lf 9663873040) (lf 86321394720907)) (node (lf 85837127663781805736280084) (lf 139103322218653) (lf 983092) (lf 85837127663781805736280084)) (node (lf 26941055131661) (lf 2056315) (lf 7453367392674450538516) (lf 26941055131661)) (node (lf 7010609527555859234970) (lf 3359055) (lf 12616958008) (lf 7010609527555859234970))) (node (node (lf 13892722831) (lf 5436465169) (lf 94568469331996) (lf 13892722831)) (node (lf 1269903) (lf 12987084341976450596896) (lf 90169080578056) (lf 1269903)) (node (lf 95119232770189) (lf 1153060609606779068) (lf 11006312484) (lf 95119232770189)) (node (lf 103916399599773) (lf 3375481) (lf 9002902924058358759484) (lf 103916399599773))))) (node (node (node (node (lf 1204357) (lf 138551150198940) (lf 3375485) (lf 9002902928456405270596)) (node (lf 26939175837705) (lf 15101206735) (lf 94561490010152) (lf 26939175837705)) (node (lf 2214797329) (lf 106994141370981130044981282) (lf 7674728314962298044424) (lf 2214797329)) (node (lf 103365704237196) (lf 1007735) (lf 8117450188125295378468) (lf 103365704237196))) (node (node (lf 13221798021) (lf 116561454579844) (lf 1597480) (lf 13221798021)) (node (lf 46731190542357) (lf 104576584825608357357895706) (lf 15033172008) (lf 46731190542357)) (node (lf 88255274414891845003001860) (lf 1958123) (lf 882782497342423052) (lf 88255274414891845003001860)) (node (lf 1089973376418857106) (lf 2105569) (lf 936842186350526506) (lf 1089973376418857106))) (node (node (lf 9597722763) (lf 5436432397) (lf 13826023502) (lf 9597722763)) (node (lf 3959660571) (lf 68725987057693) (lf 113261375242286) (lf 3959660571)) (node (lf 26940786647049) (lf 16913441010) (lf 114358605185036) (lf 26940786647049)) (node (lf 31339772813337) (lf 3424565) (lf 909834881834975280) (lf 31339772813337))) (node (node (lf 6346382602072256233604) (lf 12249124504285802479628) (lf 95667175669776) (lf 6346382602072256233604)) (node (lf 103914654638221) (lf 794719) (lf 138552290541646) (lf 103914654638221)) (node (lf 59927477723179) (lf 16980599019) (lf 765702100364902436) (lf 59927477723179)) (node (lf 1548349) (lf 3490139) (lf 13288128568) (lf 1548349)))) (node (node (node (lf 1204359) (lf 516151) (lf 3539325) (lf 909834884116725828)) (node (lf 79724190736521) (lf 1712273) (lf 1008900880973791272) (lf 79724190736521)) (node (lf 15100813469) (lf 1597603) (lf 909801898767892488) (lf 15100813469)) (node (lf 131403384971431) (lf 2105595) (lf 114360215797796) (lf 131403384971431))) (node (node (lf 9597689991) (lf 1630345) (lf 13087637548) (lf 9597689991)) (node (lf 116558702747794) (lf 9224371956933029675162) (lf 11543150636) (lf 116558702747794)) (node (lf 1368103) (lf 17181819088) (lf 76973062160396) (lf 1368103)) (node (lf 64325255864357) (lf 3424537) (lf 11408965674) (lf 64325255864357))) (node (node (lf 11476787339) (lf 7315628107) (lf 14631067738) (lf 11476787339)) (node (lf 10537361547) (lf 139103322218715) (lf 11677925422) (lf 10537361547)) (node (lf 6862972516324592599178) (lf 16577880247) (lf 134149814779916) (lf 6862972516324592599178)) (node (lf 66524279119913) (lf 3506491) (lf 936859778536783920) (lf 66524279119913))) (node (node (lf 774704907278172292) (lf 8781650092566125297862) (lf 11543085080) (lf 774704907278172292)) (node (lf 121508719730829) (lf 1827035) (lf 14966423564) (lf 121508719730829)) (node (lf 33538393350157) (lf 2072701) (lf 90163711967268) (lf 33538393350157)) (node (lf 33539064438813) (lf 3473761) (lf 114356457701432) (lf 33539064438813)))) (node (node (node (lf 7158066364012550996100) (lf 1564847) (lf 13087408144) (lf 114362765934666)) (node (lf 936836693155233932) (lf 133605361377491) (lf 102258474123304) (lf 936836693155233932)) (node (lf 417827) (lf 6912794663) (lf 6936714439023520940044) (lf 417827)) (node (lf 26941189365801) (lf 2056431) (lf 134151425392676) (lf 26941189365801))) (node (node (lf 11208417415) (lf 114362498449544) (lf 426019) (lf 11208417415)) (node (lf 12282159251) (lf 53332555817045) (lf 116559775957036) (lf 12282159251)) (node (lf 95668720124038) (lf 2007157) (lf 7674728317161321299980) (lf 95668720124038)) (node (lf 93696104730989123407855638) (lf 3522845) (lf 936842188229836842) (lf 93696104730989123407855638))) (node (node (lf 1946296333) (lf 5436383245) (lf 1597560) (lf 1946296333)) (node (lf 14698373275) (lf 139103053766813) (lf 12482723892) (lf 14698373275)) (node (lf 1417261) (lf 1693419988264583224) (lf 93468420816916) (lf 1417261)) (node (lf 94905178124558541550600218) (lf 3375437) (lf 114356457701424) (lf 94905178124558541550600218))) (node (node (lf 5301985295) (lf 8781650092016033906830) (lf 14227767320) (lf 5301985295)) (node (lf 1319067) (lf 12986944728738600452128) (lf 14966931530) (lf 1319067)) (node (lf 59927477723173) (lf 114852675792889672121417788) (lf 11006246948) (lf 59927477723173)) (node (lf 68723570810925) (lf 3342691) (lf 884792) (lf 68723570810925)))) (node (node (node (lf 11074084997) (lf 1663171) (lf 837759151358033948) (lf 13556875338)) (node (lf 12013756563) (lf 1098995421161226388) (lf 123151745187880) (lf 12013756563)) (node (lf 1466531) (lf 1126030764498567338) (lf 76969572433932) (lf 1466531)) (node (lf 11215841098488869093392) (lf 8658067553) (lf 7453367402570055188518) (lf 11215841098488869093392))) (node (node (lf 9740061023700435124228) (lf 981897982089117834) (lf 13087719478) (lf 9740061023700435124228)) (node (lf 10330428900450345598996) (lf 6241869909) (lf 11543707692) (lf 10330428900450345598996)) (node (lf 22542605918217) (lf 66528305913909) (lf 7674755338759085572108) (lf 22542605918217)) (node (lf 1107989974220161190) (lf 3227943) (lf 114354578456624) (lf 1107989974220161190))) (node (node (lf 95117487743115) (lf 6241689613) (lf 774698303698042896) (lf 95117487743115)) (node (lf 85837127663781805736280076) (lf 139103053717661) (lf 16912449588) (lf 85837127663781805736280076)) (node (lf 59926672416811) (lf 8389615723) (lf 9002947938064399990804) (lf 59926672416811)) (node (lf 9224227824150620029098) (lf 3408207) (lf 909834881834975288) (lf 9224227824150620029098))) (node (node (lf 11745222795) (lf 53331750412305) (lf 95667980976156) (lf 11745222795)) (node (lf 1237135) (lf 1153045214564942032) (lf 91268592222216) (lf 1237135)) (node (lf 103915460059277) (lf 1139548161054572732) (lf 90167201693732) (lf 103915460059277)) (node (lf 139100906021037) (lf 3424633) (lf 909830486070214716) (lf 139100906021037))))) (node (node (node (node (lf 1335429) (lf 1135011022429847708) (lf 3391869) (lf 7674755369545411149892)) (node (lf 44533509398537) (lf 14027448465) (lf 819749693805658152) (lf 44533509398537)) (node (lf 6509830169) (lf 1925315) (lf 107761266884616) (lf 6509830169)) (node (lf 103365704188044) (lf 1007727) (lf 882795694166409252) (lf 103365704188044))) (node (node (lf 2617319431) (lf 963883583311200390) (lf 94568939159596) (lf 2617319431)) (node (lf 46732801155093) (lf 121510733439179) (lf 983080) (lf 46732801155093)) (node (lf 11544076450) (lf 1958095) (lf 909804095509299212) (lf 11544076450)) (node (lf 29140480991253) (lf 3211529) (lf 11408900138) (lf 29140480991253))) (node (node (lf 10403029131) (lf 6241738821) (lf 14228414548) (lf 10403029131)) (node (lf 6107144219) (lf 6241820701) (lf 116559910174766) (lf 6107144219)) (node (lf 32438747504683) (lf 16913440980) (lf 8117504218126684389388) (lf 32438747504683)) (node (lf 66524279136309) (lf 3359031) (lf 936856480001851440) (lf 66524279136309))) (node (node (lf 702640716170477700) (lf 44535523139655) (lf 10469212184) (lf 702640716170477700)) (node (lf 103914386137229) (lf 778331) (lf 123159530176596) (lf 103914386137229)) (node (lf 33538393350181) (lf 16980599003) (lf 6936741473815424745508) (lf 33538393350181)) (node (lf 33539064504365) (lf 3375457) (lf 13556596792) (lf 33539064504365)))) (node (node (node (lf 1597575) (lf 516143) (lf 3359103) (lf 936856481880997956)) (node (lf 88520417976457) (lf 15101206673) (lf 94566053412904) (lf 88520417976457)) (node (lf 15100813457) (lf 133056612024482) (lf 936823496532164616) (lf 15100813457)) (node (lf 1071961176664260774) (lf 2105591) (lf 936838889694953508) (lf 1071961176664260774))) (node (node (lf 10134560903) (lf 1712325) (lf 11678277678) (lf 10134560903)) (node (lf 116558702747780) (lf 9224371956933029609626) (lf 100067101294636) (lf 116558702747780)) (node (lf 56628540203047) (lf 1990771) (lf 7453331359479384997900) (lf 56628540203047)) (node (lf 64325255864341) (lf 3490073) (lf 93465736577066) (lf 64325255864341))) (node (node (lf 11476885643) (lf 6241738765) (lf 14631329882) (lf 11476885643)) (node (lf 12550643867) (lf 123709890977949) (lf 138550143057966) (lf 12550643867)) (node (lf 8633859947400709554314) (lf 16577650871) (lf 990868891083964428) (lf 8633859947400709554314)) (node (lf 66524279119897) (lf 3350935) (lf 13556596784) (lf 66524279119897))) (node (node (lf 774704907479523460) (lf 8191291231262545068174) (lf 11677319192) (lf 774704907479523460)) (node (lf 270363) (lf 1827031) (lf 1004413778584485924) (lf 270363)) (node (lf 59927477755949) (lf 68727329366077) (lf 846766893926055972) (lf 59927477755949)) (node (lf 68723570860077) (lf 3490145) (lf 1098992666072973368) (lf 68723570860077)))) (node (node (node (lf 2483101701) (lf 565315) (lf 1597464) (lf 8117504252211544850506)) (node (lf 936836693155233928) (lf 64327135158341) (lf 426024) (lf 936836693155233928)) (node (lf 1351843) (lf 16040943819) (lf 90169349013516) (lf 1351843)) (node (lf 26941189365777) (lf 2023663) (lf 990882085223497764) (lf 26941189365777))) (node (node (lf 13356032135) (lf 1663051) (lf 1335348) (lf 13356032135)) (node (lf 12282159239) (lf 6510321755) (lf 117659287601196) (lf 12282159239)) (node (lf 100066766635142) (lf 68727597867109) (lf 107761535320076) (lf 100066766635142)) (node (lf 93696104730989123407757334) (lf 3359007) (lf 11409391658) (lf 93696104730989123407757334))) (node (node (lf 3020038157) (lf 7315628113) (lf 16912769148) (lf 3020038157)) (node (lf 1286173) (lf 139103322218709) (lf 13825065012) (lf 1286173)) (node (lf 26941055131685) (lf 1693423836756623416) (lf 936830091722686484) (lf 26941055131685)) (node (lf 103916399648939) (lf 3391821) (lf 884784) (lf 103916399648939))) (node (node (lf 9731956871) (lf 1712209) (lf 983064) (lf 9731956871)) (node (lf 1319063) (lf 12987084341976450695200) (lf 14966980688) (lf 1319063)) (node (lf 59926403915789) (lf 114852675792886373586534460) (lf 90167201628196) (lf 59926403915789)) (node (lf 68723570810909) (lf 3482023) (lf 7453367414664683094076) (lf 68723570810909)))) (node (node (node (lf 10000375941) (lf 1728707) (lf 10940022812) (lf 990902975944425546)) (node (lf 14161436819) (lf 1108007568553951382) (lf 12482723880) (lf 14161436819)) (node (lf 1351717) (lf 8389500973) (lf 846753699786522636) (lf 1351717)) (node (lf 92487031319405306755432466) (lf 8658034785) (lf 114360350015526) (lf 92487031319405306755432466))) (node (node (lf 9731907719) (lf 1053955576127045770) (lf 12483584058) (lf 9731907719)) (node (lf 10330428900450345598984) (lf 68725718605853) (lf 138550008840236) (lf 10330428900450345598984)) (node (lf 31339370061863) (lf 68727329169461) (lf 111060070252556) (lf 31339370061863)) (node (lf 1107989974220161174) (lf 3359023) (lf 458800) (lf 1107989974220161174))) (node (node (lf 86321394720901) (lf 7315431437) (lf 9664004112) (lf 86321394720901)) (node (lf 85837127663780156267462668) (lf 1135030266232520916) (lf 12214796342) (lf 85837127663780156267462668)) (node (lf 33538124898341) (lf 8389615707) (lf 9932996628) (lf 33538124898341)) (node (lf 9224227824150620029082) (lf 3457359) (lf 936856480001851448) (lf 9224227824150620029082))) (node (node (lf 11745222791) (lf 6510223377) (lf 10469408796) (lf 11745222791)) (node (lf 8191210140627507527822) (lf 1153045214564941984) (lf 9127198728) (lf 8191210140627507527822)) (node (lf 103915460010125) (lf 1153060609204125884) (lf 103365099356196) (lf 103915460010125)) (node (lf 139100906021021) (lf 3449251) (lf 9002920938456868274236) (lf 139100906021021))))))
set_option maxRecDepth 524288 in
private def p11143 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18e41d780bc877713c41098215026508461088215029b01240a64333850e0cca105c20b06c20e2a091c3bb0245063e08d8119031d0dd61b083748363155c2f781b10af10bfe1d282fe879f043c14783dc864701d419142a587de0f3c09880ef054900be15c835f073a040c31481f7005d0d961ce83648c2f0adc11c82790c2d1486084827d0c45145e0fc81470c31103616280dc87ff07c420643518206031c15d83ff05ed04960e480b106960492151c33906a105de28b82a302ee05ac29042a38bae05a42a540b981720a8a155c35f055502fe08380be8c730d241a94611838a03e4305825f0c3d092e30e854b0496184231bc001001601b22a7c211019e03fa167c2cf0601147e06781e082c315bc28f81610b4101360a7804d00920252287c1ff0a9d0a7e067850e85230a4414f41d581e2075231ac35f06e90f7e1ef83ec854302e4150436585ee00be017837285570e741b24271843e0874155404384e20c34021440d818a0d8420680dc8733007c03241d3858a074a021c081073100b601680428b8f00bc17b40fb81f6025a284c5090b8d188e039808a88130e8c20443dd874a188a066c3a10c4d032e06580cd00290f6e1ed83dc8a9f033c2a7463384720c8e191826a83170c8c0c5463187ce0bd2314c2c5073a04c230cc0c506c207521e9c0c501ba01bc1f482f487770eec1e943bf877e0ea21b1c36304720a92309c0b503810dae1b582b08a6b018402e80148a27007c033440d86ea0ed61da840c882301e4181440f806204d2139c273045a025a1b2c3650261102608682db0601101e06882ae87ff152406e43e380f20f8a1fcc0c501b90fde025806c85ff043c17f43f5803a17a2145c28b021e188a1f8c10d05fd0f9603c814907c70ca40c84399865606421b2c375005f0f841f4402d805a00bc07f4333864e09ca17cc01d02550696194818e813f027c19981a485cf046431440d982060362056c1c9015903e612880f8841b0d941cc41b782ea144a0cfc2e70a69039600d80e48317083c0c5413185ca0be2092c20d036d044e0898130822304440924115822a067a152c2e7054909ae174826a87670fc41d943cf87e20f921ddc3cf07750f0e1e783c287bf0fdc1ef43c587fe0f121f0c409080d0f6e20483e287af10241eb438b88220e2a079c41101e50f2e20883e0878f10441ed43c188220f2a1dbc411078d0ec61fc83c08717103c1c5430587ea0c12079c3b701e5074e08182e505f20fa420483b1018a036c203836106e60f9c20883cb0352082c0e941d58416075217bc2e505ed0bce17282f285eb0b9417a42eb842218c2127c2eb049d183e08c86128a83046c30c450f8422183a11ec21d04790ee608683b889bf087428742ef85aa137a0c7c215031d049e08b812684eb0bc413a414d823605320a7c11b029d0aa617682a8844b0864112423b843a08ea137c2f104dd09b6178826c84e70bc413941bd842606f20e0c2130381070e10981c283c708440f141dd842207720edc21103b504de08c813682a3046c0a842a385de0a8a150c2ef05410a7e177829e8377084c0dd41bf842606fa0d2c11d0349054e08d8152847f087411f42ff85d60bfa158c2ed05610ab617682ac85570bb415542af85da0aba17ec2eb05f90c06175830080ff086c03f430d82361502007c30d001d009608b802487f70bbc1fd43c9812e00cc09a43ad817a0fac113c3ff0759088e1ff83c880ff00dc113407d80fe01f400a4217842e088a1f9c009025502be10a8079015d0f4608183f301b60ed61e883b48c630da40ee42fb85ca0bea317c325061d0d46172839f05ee0d44316c3eb07fb0ffc1fe462b843e086414e462987320c3a30cc21d06360c3a007c00f026d077e10881de8c2700c409b451382de05e4289460f86d2077a1ccc3a1073104ce08c813283c308440f0454f84220da40f04541863601440a8453987360cec1b943038216018c04a4193842a064a127c289074a0c0a0e2c1c5049e14e4124854e849f071412782470a75093e12681c58a86150412d85328253071409484d30392136a094c1c508e103e6127824b0c2500960128128813302a406d4093813203e404941b5841a06d2303c17b0b9b0084095423d809608f21dfc411077d036617282f901b215261f4806f88120ec2035c06b000601ba09ac1190269143e025823e880b046420245098baa09242e644038a12183c20186068a13142412582490a91142630c825f0a791416282850f0492142229ac0c70549100e12882490a6909c6178808104e10fbe1f883ee87330c941cc43b985d60b6417f43a7824600f601e83b908060e9a313c3290659189604d801f01ce02aa072c0e5011e0192200c37f0bcd0fee1a780b9053d0ebe1d783f1080102be1948192815b0834058834b036e0d5c1e3841107f5001605780050159188e175830286ff087418d8051047d09c61958270832308540c8437d86fa0e341bf45f985e209c22f4c11702510f661fb83d88257045c09543ab87da02de1fb83aa816b02dc05a801489bf0d9c06882ac88e70c7c02b8264880b00dc09b41c78796104420241c5838a073c0e38472838b137c0e284768a2f164c2ba81710a2d17762fc85e904be17722fcc2510496178a2b1c21d0432158c2fe825f0bed158e128824b0bf1048e088812282cb05940b781750ac5) (ReplayFast.packedGroup 6 0x13c275845108a60e6c165862f00b20c7c1ff84e100ea0a4c06a82b106fe08240f0407589c60b84274823b0b09013e0598101064e013c272827900b20b0c07884dc809f0e7c17280b3065202f40e3810101ae0c9419383950642037c16282f707ce0fa41f0822703c6083c317832f03be03f421c8209086a135c26a830500ea013c19b80c309a5077e1ca81e3041e18bc19281cf03bd083e10f821d089e155c22041b38166083c27581b309cd083e06b82e30166071c16182090c01078e08d811d089a078c21f41df841204a402784d4838f07cc0fc84dc83670e6c0ef416d84f20bd2060c2d905fd02f619484cd017a03cc19480c108fa05b4265817185b60bfa0b6c431085e18bc0b68341098d05b60838327098a09e417d83eb07fa13040e7835482b30b5c17f40c18166030402c8327098a040413c82c301e2130205ec329017a1332087c0f709a102f619484cf064a02f419380f3065202cc1c8816d098a132c23e810f051e0bfc18f82cf009a08ec26482390b6605640ad85fd01da150a0b6c0bd065202cc0b88107064e02cc1ca842f0862131423e862f04f20b0418f81b305f613241f4823905560f5c0b6826482e3118418f8519076102f60798329017a03061e784ca817b0ca4267839f02020c9c059839503f20b1417b83e907ae0f8411384c9085e10c4262862f04f20c7c02c8265017a083c11b82930181037e162851701be0f340b883b306ad037e0fc8517038e0dd205ec4cf08c2131c05282c901bd028e0e7839f03e6028c05e42a1854204aa14ac0b3068e16e40ab815b0b2a17342a6424d86760e7c2454227858a0e7c1a881710c69083e16283ab0819077e19c837683ab08240ef41b385a60ab2053c10705f60f9c1e083eb07fa0f140e7833d014e06cc1a983ad02ae0e140ea41dd85f60d241e141918b1a04e42cf4125828a13f208ac10d049d02ce05983cf01e70ca422f40c3869602c4107839b02020edc079838b024a06440618114816711b425e84bb044e07742c18329095610ac21684ad064e18bc25980b3096a11bc177837881670e7c083833d014e02cc25b829509720ad412682f6852b0a54177401d8b9a04ac00e809288df0c9c259829306f309e423742278b06089c2c1839f06520e54215842d095a11ec192862f01460de405ec2c301790de60f281e9009e12c20eec4bb0b060774113c327096612b425782790351077625f81dd065212b411384810945089e1bc81e50945077625f8107044d013e0d081dd009e077a113c39f095a089c23d40fd873a028c249409781fa025a268c0fd0129128e19d830486ab0cf41aa4379864a0e54067851f03be046c0a781a1002618ba06dc2c901b5026606281e901310d061ca839105ba0d041bc4493858a02f2126c62d06a9089e0fb8492817b040417b83eb07d2089c037824d0179124e162833b0917124c17b40c181820ac2156c29305590e062fa85e104be14aa1acc1a103bd06d60da848a86ab0d641c0835488c3118426743b5898e06542514223876a088a261c3cf09750bce1ce82c105e5124e1f583e907fa0f841a983850a7111be25d84b30972041c17d846587be0d8a231c4bf099e065425440ab815604ba1edc0c907b60d8a1dac16b08c504be097856881b70dcc1da80da88c31184268833f09b5118e2da81570b1d118619d83390985102e000800b021601b2203c4cb032a1292152c23906be18d4152840a86cb11ac0ca846e86bb129c0ca84cc825f055c0b585b6822b0d740978114860b0e6c160810706ca0e1418243b187360ec21e4c40f07910ec6160810707610dde02c81f9014a0dda16ac2d5080d0dde18f82cb01bf037c1da837685f70e7c17d40f18146073c1cf80f10759117e230845f08c60654232445f88be1186230819b033212aa230c489032e124a1d8c5c707610fe616180550a8d0f461e88130820b041c08284608757152417b40f181e203621abc10303da0fe2157c2cd055d07660ec80fe81df0d2c0e4835681c3177429685250492149a044c3ab0111037e06f80ef01c1093607880da83a70e740e9406582ba1592023c04700c902ae055817683c703540f14247849a162c2c382470b2d162601b81348ad7162427d45698b2605742b542238b1e05742b441a9820e0d2c058839f05f60fac113822307fa064405e81a906a506ce053833d036516260a0856080cb038c03243ad875a0bea2c2c2390c3d160e25681cf08d909362c48585049a160a2c4c24904b616222abc0d50561146626081f5099d120625881eb097d11d603c810b012d108e211816f02da1462211c51502e21602027c04f029d0aae15c82aa881b040c20641d383d6074a15dc2bb0aad0d8e03a8632819303241b140ad873e02b2167c10d059d0cce03d833285df0bb4177434f8846065421542a1800e002431741b5869e0a820c8c34b03690116024804503210ab606882ac80ef042c03b80fe88cf119c24084d9014611d2240c0a9014a11c2233c46708fe029c2404579809205422abc0c702060372278c23d09e90fbe198834486a30e7c1a8439981ce0e62055c049029d026e04d80aa87bb0bb4178823c878718b41ab43bd870604c20c5c07503150ec61ce8376860b0b041a9862d05ed0aa61b382a8833b034415840b9869e02e2089c113033a0ec41de4115822a0f0c18240b38166)) (q (ReplayFast.packedGroup 6 0x24007809900da1084216805908a60b0c04080ab020600ec183821f07c60bd40a883e901aa01bc22782bb07e605ca04cc453001e10841618103017e1104040844504f20bd41f4806f07ce0f2c064844f01720b442248099087502fe00485e90255003e01d800f051a1042007c081007611140098307043a087c216800f08b20f8c0fd815107e6114c05580d5063e02fc160839d089e0794152400f807601e410e81dd089e003c2168081088a042c10a8013060e08e405783e302a210941f981c70876061c09084ee801f00ec00780ae817f10b40098307043a087c06d80bf0b0217f40ab80d90b6102fe10e821f02ce07bc2c580bf0881036e2168013060e087410f81590ba203660a880bf81aa08e422740b9843a087c15440738026002405f8066807700ec0398452810b105413d828901e901ce1d282890c4d00ee20a8081088a09ec18582190436087410f810902f20acc01d844f01aa1104039808508b20e741b0813107d201bc1f080b904d21154062842105a611241a1833906e2092430240c580aa037205cc17905661054040844504f604240428459073a04c41f3821f043a00ec22780d508820ba4105808908a902960f5843a8113086c10f834b069210f405c844a810b087c10e803b089e0354220817905661054040844504f60bbc1688421089201540628455073e0364052841680e705e4159841502120204222827b00e602141c1826b078e18c2042c4150102111413d8179056601cc08480850076113c0098009043a087c09883e707d20f1c037826b0712022422c82ef00ce14fa044c21f043a035422082b301ba1084169844905461152042c081088a1054039827b021205e415980890076113c10c821d043e014c02a842103ba0b4c0ce845908920d6c1ce813107d20f8406d825f0366171411980850a05036e10e821f04c60dc414b861a81130f541ec83c707da0ef4135403b8102111411c817905661054084827b00e6087401d80f102620f9c1f483ed078e0f2c04483d7016e09ac064842d08e60e1c220805708b2067c2a1842101b607fc29740f1873e1152044c081088a08e41e383cb04d603241c38441033e05240788420807705e4159841502120204222827b00e6014c22a839f007602220bcc081088a004c004821d02f206e403380d1089e0adc11c82330076142a0bcc41504f6004c004821d0c2e113c068842100ce0fe2080c0d1089d036e0bc816f0a4102a6054833f01b503d620a80130012087420480f50842019c2278055020107c60f8837481030cac040421788820d7c0ecc0d5089d020610d821d010209d201dc415082e00ec21240fd874a03f2068c0d104e1072620a842d032e10c20dcc219043a03e20c5c521077e062a089c11305c502fe1d283f0816302c40e480be80330c4c00c41878372076204ac0cb021603fc04a805b0169048e1028186803300640918216844f011403641b780f60c9c113417383ca05cc0b3842282e706dc2bb81730a4508de11b807e81bb03140f880dc84cb0a1c1bf4261858e026212ec34d038109360cb8071011509161cb840f038108ee2f085f1053215620d1c23b034618541288544847718842a582450c3908de1fd8404844f0a1c2fc420f864e09b20efc38f072e0cb206ac0d506d503d61d182cd01ea077a0fec07b0605008601085e883f70e94147862683270a1c193818f87420cb203ec18f002a01f4018819283eb0e541c6832c83c711e425481f1093d077e1b382ae83bb0d9c16a41c783fe0a7a0d9c4030366094c12c82430a6507160e281c704a6096429241c78a52097c2ef41c58bda178c12a852c836706cc12282550c1906ce29d82410a85068e12c82430a7d065608d8117030105c6282824104a614320b6c5a702c6175a00bc13d002d059627f8599027a15d20aec5d502c61692088c5010af604f42cd4017804e005a027c18d009d005e1888016807b154c05d857a802f005c01e811082b305740ac415f8486094c2e2415d82ca16ac0af857682b316842e181630add001e003801100d904ae0a481fd0301044e14882e080570c5401540f9838a184407c826104ba1832083c36307be05b2080c2390a7903f614482fc8113022409840fb873e077207ac0f5060103ce2fa85eb04a61782015c02b022503c60fd818481bf01ec1374029862200a4061c017074d030618c8152817b10ec22a81cf082d029e08e830f034614d2051c43b08aa0cec22c409781ee025a03ac317047d013e18c814e800702cc194800306c9013607a80fa800702cc194835d009e000c026807506820a82026c003009e03cc0858329064a0a34026850f02e20c9c05980bd032a0ed42508407092e127c1cf827903ce029a001c0f3009e000c0ac80b3017a06541948479080e028c24b40ab88a609e42224005839e125a001c32501660ca40558467000a04ac0608003029d03062af815d0aa9013e194804f08c501d6192832901e1013e0798075016602f402780df065203040ca84070186125a078c0ab0165037e1c8828b090611fc061c1f5039e128a03ac32908c603cc1e7804f064a02cc194839500ea07940f781f508fe135406f851e80eb02cc192832901be030c27382c100e9037e0a78003025602aa061c339052901d627384d9020e073c126404f81e60f3c08080d7064a0c9c05983950366) (ReplayFast.packedGroup 6 0x254196838f014604a4062406580ca05542e6812e80cb0d940aa8607009201b400d803d807a05ac052404b837606f404283930102012c18e4047808e16bc0ab857c808f05ac032402d8036011c016400b87420822000c00b0001003602f807c800300040064081869a0202062c5f502d615ea05dc0c502aa049a052c5110bea02ec2af407d826e029404280a8801b003403e406980d211d403640c5818e03142bf40c9817a1542063c16b02ce180a062c16f0b250306310858d02d6174a05fc1df038102f60d581af0b2102e62df857b0272166a05bc1910ba50046111801080ef01dc31b40b58a12057c2e882410b9500d608580b4806700d401980a881630e7c07783af0161029e0c680c0807b00f427d402d814e00b2004c0a7001101de0538076816b029c2a740ab814e0832044c0a7011102a607f80a7814e13dc05484ed07ba13d412184f88153096427c40a7815213e412f84ed0492029a054c22f09e5029e17682f109e101ee03d828304e500b600d802c812b0f24205813480a3014418d814e8013002404a407d801201f2052c0090195028e0048612814300240534099801214d2045c0090c5d022600482e6810b002405a401580120052040c009061d01ce1a7807280e308840b8403b839e06a2008c15d0ae5001e039811b010a01c404481470b4201cc0388089000e00ec0088309032e104c0408451032608fc22181dd001e1132042c071032a10ac0f38436810300ec1d0800700e600441848409050a09dc11f844303ba11341ed82bd0772111a038c11d023600ec175843e800f0654215811d023600ec1758085000e01c201dc073011202040a3803b0236022c2d84081810210fa045c11b022e022401d8073028e159c0b581588103020408e811b03b6033c0448155000d020601d8071011100ee22b808902aa047408d81f9010200ec20f4089822e046c0c0842a810b0214044842903e61072044c1e703d21062042c427086607b420d40818856115c0f7843e80e710bc08c811b034901c608b811b00e201cc28a815b0acd01ce0ab81690a3501c608b811b02c101be074804b0a25019e1948244801f09e400740598396074426d4057874a0a3c1964055825e05b42ba405380a6050c09f856080a715d409d85988077033c0ed402f849600bc30482510a6d00be124825f0a7d004e2b581390249003e15b83da80130024007821b043a0a0c06f400f801e114c01d8459043a087c0558013089e035417780b905a2110421082b30892040c05f82f48027003c0558445001208e4146821d0c29003e004803b01321162004c0d7082a00bc22980810212014c1598009001e10c402b8013020e113a009c03b08b2020408482b3001e004c183821d043e035417781530882108402a818503ca0f4a02bc415010204240078431043a087c21681c900ae09340c583a9028e0f1c220836303b100be01d8459005e021422240538372002601d8459082a004c004806700d20804029844905ba0df419a807308a6020422a80890076116410e81dd089e042415b839f02620fac1fe80bd06a5014e10e803b08b207742278201001e10c402982db08a6042404080d7057a041a029c2bd007611641d0800f086203f41bd845306d20204054844105020f6c222403b8076108405080a500b2031402982d308920cfc21d40538436014c0378333088901be22780a1001e036c218405380a6031405180a1014a01641b7833500de00ec210836d0432087c16f807101d60a72038c5630a61014e05080a500de114c1ce8415021204c41f680b7001e10c403880530116066421240c581420344052c06f08a600ec21082b305720402050c06f018d020613b827d014a111202cc06f08a60e7401d8421001e10c406280d900de114c1ce805906da087410f80a1082a042409883e907c20dcc04082de8143032406c80a300de114c1ce805906da003c0098307043a087c16f831f01aa10b4050815307d206141f081e506e5036601d8421001e10c410e80d105a6113c06c8415036e111406dc4650141036603784530076108406882d3089e003c218839d021204c41f383c706c6035e2228327043a086c140826c81a301bc229839d007610840078431018b03440dc844f01921054084813107ce0f1c06280a88193028c01d842100c60c7c21640a380de028c063c277014a02aa062c36305021112054c21d014a185c22240a58436087410740a386da01bc22982c1073a016405083e907c2028c1b840a180de0bcc229408181aa0294220406f807604542104059843a087c1b082168077086c01d80590666114c081839d0596003c218821d043e1114055813107ce0fa41e3806f07c20d8c191844f01aa110406e825103e1016601d845302060e7416580d706da004c10c8009043a087c20a806704fe03e409882e107d2035403780c5088100ee06b80130432002410e828903660f3c033402f84360874193828504d9003e21d80590076003c22c842101021114185821b043a07dc064802f07ca028c1a282090bfe099c2fd402f801e0164210821f043a032406a844f018e11641af80d908a60e740fb81030152112415f83d1005e028419a862a8193032406cc1fb00750326007805908821164210808108a602ac0e940bf87d201bc130843a80b300ec02c809987460a2a02cc21d0026))) (q (q (ReplayFast.packedGroup 5 0x4e00e800d051a043c033828d031d00360068329051a004c0498097003a0254011c3970381004e0068013051a043c193800101660c9426f82310169004e0068329081e0e5c00e825d03860474045400d851a0024017809701260074109804d00ee17340118013026a0034113402f83ea015c0ef80090126173404b804d003a00bc1f180af08ea00cc01e81b7016a08d403f8113048e05140388506807b0c341ac8540806700240178079012e00ca017c1df0012025c049801d0426013403b803c8027004c0b24009846200fc20783e300120a1c048837f005d002601f840f0062046400e807907c6084c020822d00120ccc113837f034500fe17c803580a602e2019c209006a080a00ec3cf0002007423684af097a12ec056814101610076094800108da12bc25e8001051a00742b684c3016204f4056401f8a0205142bd401b894209e4252400f892a126424e8491001e126a00bc1b1092d002e00585be802b016400a81cd08ed005626d81d108e10046194840e8003002c2eb8011000216241468627074208b402681f508ea0f8c20282290016055400f80b5008615040d081d480030044023828d002e0004118804700460044024801480030a340aa804700021734005801b0ae5007e023828d00160554024837f016a0254011823100d100060088047051a000400bc3e3008900060088001008e01241188047004600561468155001a01b2000c28d002205d40008234801b11d404a4001851a05540238049009e04b41dd81190016023c046840f000200540ef800d0af202ac10385c08023011c00f8017008e008c0aa85cd051a058c019800b02aa00440ac8257048616a42d180ed07ed00ce02380af02aa1734146800b00a2030412185ce802f00cc00b8047003f05542e6800b0ae9006e1298570802f012c08d804702aa084402480af029a014400a808302ea095c12982430c16140c2ce85f701da005c0eb806d0bb2007c0d3855a802b011c005801b011e023401f801501a602a404281290b7d012e0aa80470b9a0a34008828d02aa02bc028800b016901160aa8094806705540198046807b04d40e0402d819202f40d6855c80170554093817702aa000c2e6800b0176012c10a8045073200b401e8054805b0394016405580aa066c23540558016116a025c1550016117a023c155008d002e0aa800b008f049c0bb40338b9a0152005c04700f208540aa8073017600cc023815501760a3400540338216016c071805f015e00cc03e400b8016189a023c1550176019400f80e70c4a01b431b8049026a055400180730b9a011c025812880cb019402f805b02aa01cc2e6828d0006) (ReplayFast.packedGroup 4 0x4c02681f500c6026c04f8237001e06041bf80a70562063c17083ef046a0a6c112400f80020024008805d023a0184042828d03be070404f85e9002601340fa80630136084c0be820507c6063c044807506620ac4007801b802a0032007c00f002f008c00d80168027002402e811d00c202141098091002602fa008c28d00020024087809303be0704008840f031e0f94208802787ea048a009c11d011e023401880130151008e00d802c8027027404c40018252004c000828d01990006099802b004600240308001010617a4088859b0bea14042bd80270622030a015c023012200fa011c0230065004e094828d002602bc307800900560f8c0be817b001a00f2009c129051a00d4009803d83ea00240158063007a00fc02685db0bd617d40f182430802078201ac009005601842f4803480270a34004802b02fe00d40be81330002020c07982290b3616fc2d680130bc900fe11880f2807b0ccc11480f2806b04cc01a402b805600ce1468092805f00240a583e2805704a4011c23107ea00240c181c504ca038200fc5bd0b76095428e401d8b0612f2009c1890055002600480010911003600f85be8013003414680090126063c1948095003a00341468009012e008c0c7400980120be40098329081e00040598091046202dc2eb82530b91)) (q (ReplayFast.packedGroup 3 0x2c13b822b007603ec0da84868017000422e85eb010e16fa004c1270af5001e0058005802a11ac00284a680030f3c003800f00020a3404b8012800f0004008800900c2017400b8007010a02440078012802f00240088091001e00040ef817d07c6103c0de401383be06fa007c0010012003c1438333064e077c009858907ca0024007833300020c9c14381df00261624017803701420024007828703fa0c9c0c780270125004e0e080f700f5003e00080110026002402e811d00c20214031821301360a340fa81df0bd2070400781a101120d1400d8017092d003e00080090022017408e8061010a0a340ef81c10bd2) (q (ReplayFast.packedGroup 2 0x17d428085bf000605542f5808701e608a401285e5003600a42bd400980420e02003c24904b6179c2f9823d00de0a9c11d4003801608bc0048007074a0cb400e80030b7d002e0048007003a00041d2824f05120cb4086800300d6007a004c007003a002408f800d000e00742808001091e12142468469020a) (ReplayFast.packedGroup 1 0x28003000208cc2804003800200fc280400180720014000800302aa002c140822f001217842fa801b0af6006400383808017)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11143 : (runProg 5 (evenMask 217) (s11143,get4 s11143 0) p11143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h88 h90 h96 h100 h102 h108 h114 h116 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u92 := (R (R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96) u124 124)
  have good : Claims4 f s11143 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1546,Z3863,(R (R Z7723 u44 44) u108 108)⟩,⟨(R u79 Z346 79),(R u120 (R u100 Z2062 100) 120),(R (R Z5141 u32 32) u96 96),(R u79 Z346 79)⟩,⟨(R u15 Z759 15),Z2504,(R (R (R Z6824 u44 44) u92 92) u108 108),(R u15 Z759 15)⟩,⟨(R (R Z1124 u88 88) u118 118),(R u63 Z3233 63),(R Z7246 u118 118),(R (R Z1124 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z67 65),Z1712,(R (R Z4148 u32 32) u96 96),(R (R (R Z7825 u44 44) u108 108) u118 118)⟩,⟨Z459,(R Z2240 u108 108),(R (R (R Z5260 u32 32) u84 84) u96 96),Z459⟩,⟨Z875,Z2806,(R (R (R Z6954 u44 44) u88 88) u108 108),Z875⟩,⟨Z1274,(R u127 (R u120 Z3292 120) 127),(R Z7400 u88 88),Z1274⟩⟩,⟨⟨(R u100 Z180 100),(R u38 Z1925 38),(R (R Z4472 u32 32) u96 96),(R u100 Z180 100)⟩,⟨Z618,(R u38 Z2362 38),(R (R (R Z5420 u32 32) u90 90) u96 96),Z618⟩,⟨Z976,Z2997,Z7012,Z976⟩,⟨(R Z1392 u92 92),Z3547,(R (R (R Z7517 u44 44) u88 88) u108 108),(R Z1392 u92 92)⟩⟩,⟨⟨Z285,(R u38 Z1944 38),(R Z4780 u84 84),Z285⟩,⟨Z697,(R Z2398 u102 102),(R (R Z5659 u32 32) u96 96),Z697⟩,⟨Z1082,(R u63 Z3128 63),(R (R Z7183 u44 44) u108 108),Z1082⟩,⟨Z1497,Z3733,(R (R (R Z7647 u44 44) u92 92) u108 108),Z1497⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1552 u90 90) u96 96),Z3875,(R (R Z7743 u44 44) u108 108)⟩,⟨Z375,(R u120 (R u100 Z2073 100) 120),(R (R (R Z5197 u32 32) u84 84) u96 96),Z375⟩,⟨(R u15 Z767 15),(R u113 Z2536 113),Z6856,(R u15 Z767 15)⟩,⟨Z1130,(R u63 Z3241 63),Z7268,Z1130⟩⟩,⟨⟨(R u1 Z92 1),(R u116 (R u100 Z1847 100) 116),Z4266,(R u1 Z92 1)⟩,⟨Z478,Z2342,(R (R (R Z5267 u32 32) u84 84) u96 96),Z478⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R u127 (R u120 Z2841 120) 127),(R Z6975 u92 92),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1298,Z3392,(R Z7407 u88 88),Z1298⟩⟩,⟨⟨(R u65 Z226 65),(R u38 Z1930 38),(R (R Z4528 u32 32) u96 96),(R u65 Z226 65)⟩,⟨(R u15 Z634 15),Z2367,(R (R Z5459 u32 32) u96 96),(R u15 Z634 15)⟩,⟨Z1051,(R u63 Z3024 63),(R Z7020 u118 118),Z1051⟩,⟨Z1404,Z3575,(R (R (R Z7526 u44 44) u88 88) u108 108),Z1404⟩⟩,⟨⟨(R Z296 u102 102),Z1989,(R (R Z4921 u76 76) u84 84),(R Z296 u102 102)⟩,⟨Z715,(R u63 (R u15 Z2421 15) 63),(R (R Z5743 u32 32) u96 96),Z715⟩,⟨Z1088,(R u127 Z3154 127),Z7195,Z1088⟩,⟨Z1506,Z3759,(R (R Z7665 u92 92) u118 118),Z1506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 (R u79 Z1595 79) 127),Z3881,(R (R (R Z7761 u44 44) u108 108) u118 118)⟩,⟨Z392,Z2110,(R (R Z5208 u84 84) u90 90),Z392⟩,⟨(R u49 (R u1 Z821 1) 49),(R u49 Z2548 49),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1179 u88 88),(R u127 Z3250 127),Z7277,(R Z1179 u88 88)⟩⟩,⟨⟨(R u65 Z117 65),(R u116 (R u100 Z1860 100) 116),(R (R Z4328 u32 32) u96 96),(R u65 Z117 65)⟩,⟨(R u15 Z518 15),Z2347,(R (R Z5352 u32 32) u96 96),(R u15 Z518 15)⟩,⟨Z940,(R u113 Z2947 113),(R (R Z6987 u44 44) u108 108),Z940⟩,⟨Z1308,Z3452,(R Z7442 u118 118),Z1308⟩⟩,⟨⟨(R u65 Z239 65),(R u38 Z1934 38),(R (R Z4538 u32 32) u96 96),(R u65 Z239 65)⟩,⟨(R u79 Z648 79),Z2380,(R Z5492 u124 124),(R u79 Z648 79)⟩,⟨Z1074,(R (R Z3092 u44 44) u52 52),Z7046,Z1074⟩,⟨Z1414,Z3620,(R (R Z7544 u88 88) u118 118),Z1414⟩⟩,⟨⟨(R u15 Z308 15),Z2027,(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u15 Z308 15)⟩,⟨(R u15 Z731 15),(R u127 (R u79 Z2447 79) 127),(R (R Z6274 u44 44) u108 108),(R u15 Z731 15)⟩,⟨Z1092,Z3198,(R Z7205 u88 88),Z1092⟩,⟨Z1510,Z3763,(R (R (R Z7673 u44 44) u92 92) u108 108),Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 (R u65 Z1695 65) 113),Z4126,(R Z7801 u118 118)⟩,⟨(R Z405 u88 88),Z2145,(R (R Z5227 u84 84) u90 90),(R Z405 u88 88)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u113 Z2739 113),(R Z6915 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1188,(R u127 Z3263 127),(R (R (R Z7315 u44 44) u88 88) u108 108),Z1188⟩⟩,⟨⟨Z141,(R u38 Z1873 38),(R (R (R Z4379 u32 32) u90 90) u96 96),Z141⟩,⟨(R u79 Z557 79),Z2351,(R (R Z5368 u32 32) u96 96),(R u79 Z557 79)⟩,⟨Z971,Z2977,Z6997,Z971⟩,⟨Z1381,Z3489,(R (R Z7482 u44 44) u108 108),Z1381⟩⟩,⟨⟨(R u38 Z267 38),(R u38 Z1940 38),(R (R Z4552 u32 32) u96 96),(R u38 Z267 38)⟩,⟨Z693,Z2387,(R (R (R Z5535 u32 32) u90 90) u96 96),Z693⟩,⟨Z1078,(R (R Z3097 u44 44) u52 52),(R (R (R Z7113 u44 44) u92 92) u108 108),Z1078⟩,⟨Z1490,Z3675,Z7589,Z1490⟩⟩,⟨⟨(R u79 Z334 79),(R u38 Z2032 38),(R (R (R Z5062 u32 32) u84 84) u96 96),(R u79 Z334 79)⟩,⟨(R u79 Z744 79),Z2478,(R (R (R Z6684 u44 44) u108 108) u118 118),(R u79 Z744 79)⟩,⟨Z1096,(R Z3224 u118 118),(R Z7231 u92 92),Z1096⟩,⟨Z1520,Z3854,(R Z7695 u118 118),Z1520⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z1548 u90 90) u96 96),Z3868,(R (R (R Z7725 u44 44) u108 108) u118 118)⟩,⟨Z353,(R u100 Z2063 100),(R (R Z5144 u32 32) u96 96),Z353⟩,⟨(R u15 Z762 15),(R Z2505 u108 108),Z6840,(R u15 Z762 15)⟩,⟨(R (R Z1125 u88 88) u118 118),(R u63 Z3234 63),Z7249,(R (R Z1125 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1736 u36 36),(R (R (R Z4210 u32 32) u84 84) u96 96),(R u65 Z68 65)⟩,⟨Z471,Z2241,(R (R (R Z5261 u32 32) u84 84) u96 96),Z471⟩,⟨Z887,(R u63 Z2826 63),(R (R Z6957 u88 88) u118 118),Z887⟩,⟨Z1277,(R u127 Z3293 127),(R Z7403 u88 88),Z1277⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u38 Z1927 38),(R (R Z4522 u32 32) u96 96),(R (R Z188 u76 76) u84 84)⟩,⟨(R u15 Z619 15),(R u38 Z2363 38),(R Z5424 u90 90),(R u15 Z619 15)⟩,⟨Z981,(R (R Z3012 u114 114) u124 124),(R Z7014 u118 118),Z981⟩,⟨Z1393,Z3561,(R (R Z7520 u88 88) u118 118),Z1393⟩⟩,⟨⟨Z287,(R u38 Z1945 38),(R (R Z4788 u32 32) u96 96),Z287⟩,⟨Z705,(R Z2400 u102 102),(R (R Z5728 u32 32) u96 96),Z705⟩,⟨Z1083,(R u63 Z3140 63),(R Z7188 u88 88),Z1083⟩,⟨Z1499,Z3735,(R (R Z7650 u92 92) u118 118),Z1499⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u63 (R u15 Z1569 15) 63),Z3878,Z7744⟩,⟨Z377,(R u100 Z2074 100),(R Z5202 u84 84),Z377⟩,⟨(R u79 Z786 79),(R u113 Z2537 113),Z6859,(R u79 Z786 79)⟩,⟨Z1153,(R u63 Z3247 63),(R Z7270 u118 118),Z1153⟩⟩,⟨⟨(R u1 Z104 1),(R u116 (R u100 Z1850 100) 116),(R (R Z4270 u32 32) u96 96),(R u1 Z104 1)⟩,⟨(R (R Z506 u76 76) u90 90),Z2343,(R (R Z5316 u32 32) u96 96),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z915 u90 90) u114 114),(R u127 Z2852 127),(R (R (R Z6977 u44 44) u92 92) u108 108),(R (R Z915 u90 90) u114 114)⟩,⟨Z1302,Z3395,(R (R Z7409 u88 88) u118 118),Z1302⟩⟩,⟨⟨(R u65 Z227 65),(R u38 Z1931 38),(R (R Z4532 u32 32) u96 96),(R u65 Z227 65)⟩,⟨(R u79 Z645 79),(R u38 Z2368 38),(R (R Z5460 u32 32) u96 96),(R u79 Z645 79)⟩,⟨Z1053,(R u63 Z3025 63),(R (R (R Z7029 u44 44) u108 108) u118 118),Z1053⟩,⟨Z1408,Z3589,(R (R Z7529 u88 88) u118 118),Z1408⟩⟩,⟨⟨(R Z297 u102 102),Z2001,(R (R (R (R Z4926 u32 32) u76 76) u84 84) u96 96),(R Z297 u102 102)⟩,⟨Z716,(R u127 (R u79 Z2437 79) 127),(R (R Z5749 u32 32) u96 96),Z716⟩,⟨Z1089,(R u127 Z3166 127),(R (R Z7197 u44 44) u108 108),Z1089⟩,⟨Z1507,Z3760,(R (R (R Z7668 u44 44) u92 92) u108 108),Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 (R u79 Z1598 79) 127),(R (R Z4006 u32 32) u96 96),(R Z7764 u118 118)⟩,⟨(R Z402 u88 88),Z2115,(R (R (R Z5211 u32 32) u84 84) u96 96),(R Z402 u88 88)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2551 49),(R Z6903 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1180 u88 88),(R u127 Z3253 127),(R (R (R Z7285 u44 44) u108 108) u118 118),(R Z1180 u88 88)⟩⟩,⟨⟨(R u65 Z126 65),(R u116 (R u100 Z1863 100) 116),(R Z4374 u90 90),(R u65 Z126 65)⟩,⟨(R u15 Z519 15),Z2348,(R (R Z5365 u32 32) u96 96),(R u15 Z519 15)⟩,⟨(R (R Z965 u84 84) u115 115),(R u113 Z2958 113),Z6993,(R (R Z965 u84 84) u115 115)⟩,⟨Z1314,Z3456,(R Z7466 u118 118),Z1314⟩⟩,⟨⟨Z247,(R u38 Z1936 38),(R (R Z4540 u32 32) u96 96),Z247⟩,⟨(R u79 Z656 79),Z2381,(R (R (R Z5510 u32 32) u90 90) u96 96),(R u79 Z656 79)⟩,⟨Z1075,(R Z3094 u44 44),(R (R Z7048 u44 44) u108 108),Z1075⟩,⟨Z1470,Z3641,(R (R (R Z7547 u44 44) u88 88) u108 108),Z1470⟩⟩,⟨⟨(R u15 Z309 15),Z2028,(R (R (R Z4980 u32 32) u76 76) u96 96),(R u15 Z309 15)⟩,⟨(R u15 Z741 15),(R Z2475 u44 44),(R (R Z6552 u44 44) u108 108),(R u15 Z741 15)⟩,⟨Z1093,Z3200,(R Z7208 u88 88),Z1093⟩,⟨Z1517,Z3764,(R (R (R Z7678 u44 44) u92 92) u108 108),Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 (R u65 Z1701 65) 113),(R Z4134 u90 90),(R Z7806 u118 118)⟩,⟨(R u65 Z440 65),(R Z2185 u108 108),(R (R Z5230 u84 84) u90 90),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u113 Z2745 113),Z6935,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1194,(R u63 Z3265 63),(R (R (R Z7338 u44 44) u92 92) u108 108),Z1194⟩⟩,⟨⟨Z158,(R Z1918 u102 102),(R (R (R Z4380 u32 32) u90 90) u96 96),Z158⟩,⟨Z579,Z2352,(R (R Z5369 u32 32) u96 96),Z579⟩,⟨Z972,Z2978,(R Z6999 u118 118),Z972⟩,⟨(R Z1388 u92 92),Z3496,(R (R Z7502 u88 88) u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨Z275,(R u38 Z1941 38),(R (R (R Z4740 u32 32) u76 76) u96 96),Z275⟩,⟨Z694,Z2390,(R (R (R (R Z5540 u32 32) u90 90) u96 96) u124 124),Z694⟩,⟨Z1079,Z3124,Z7129,Z1079⟩,⟨Z1494,Z3680,(R (R (R Z7638 u44 44) u92 92) u108 108),Z1494⟩⟩,⟨⟨(R u79 Z335 79),(R u38 Z2034 38),(R (R Z5077 u32 32) u96 96),(R u79 Z335 79)⟩,⟨(R u79 Z748 79),(R Z2479 u44 44),(R (R Z6759 u44 44) u108 108),(R u79 Z748 79)⟩,⟨Z1108,(R Z3227 u118 118),(R (R (R Z7233 u44 44) u92 92) u108 108),Z1108⟩,⟨Z1534,Z3858,Z7704,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1549 u90 90) u96 96),Z3873,Z7740⟩,⟨Z365,(R u120 Z2064 120),(R (R Z5194 u84 84) u90 90),Z365⟩,⟨(R u15 Z763 15),(R u49 Z2524 49),Z6841,(R u15 Z763 15)⟩,⟨(R (R Z1126 u88 88) u118 118),(R u63 Z3237 63),Z7253,(R (R Z1126 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1763 u102 102) u114 114),(R (R (R Z4212 u32 32) u84 84) u96 96),(R u65 Z71 65)⟩,⟨Z472,Z2319,(R (R (R Z5264 u32 32) u84 84) u96 96),Z472⟩,⟨Z888,(R u127 (R u120 Z2834 120) 127),(R Z6972 u92 92),Z888⟩,⟨(R Z1286 u90 90),(R u127 (R u120 Z3298 120) 127),(R Z7404 u88 88),(R Z1286 u90 90)⟩⟩,⟨⟨(R u65 Z221 65),(R u38 Z1928 38),(R (R Z4524 u32 32) u96 96),(R u65 Z221 65)⟩,⟨(R u15 Z621 15),Z2364,(R (R Z5456 u32 32) u96 96),(R u15 Z621 15)⟩,⟨Z982,(R (R (R Z3013 u90 90) u114 114) u124 124),(R (R Z7017 u44 44) u108 108),Z982⟩,⟨Z1397,Z3566,(R Z7523 u88 88),Z1397⟩⟩,⟨⟨Z294,(R u38 Z1948 38),(R (R Z4802 u32 32) u96 96),Z294⟩,⟨Z711,(R u63 (R u15 Z2411 15) 63),(R (R Z5731 u32 32) u96 96),Z711⟩,⟨Z1085,(R u127 Z3152 127),(R Z7190 u92 92),Z1085⟩,⟨Z1500,Z3739,(R (R (R Z7655 u44 44) u92 92) u108 108),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 (R u15 Z1572 15) 63),Z3879,(R Z7746 u118 118)⟩,⟨Z380,(R u120 (R u100 Z2075 100) 120),(R Z5204 u84 84),Z380⟩,⟨(R u79 Z788 79),(R u113 Z2539 113),(R Z6861 u118 118),(R u79 Z788 79)⟩,⟨Z1168,(R u127 Z3248 127),(R (R Z7273 u44 44) u108 108),Z1168⟩⟩,⟨⟨(R u65 Z115 65),(R u116 (R u100 Z1854 100) 116),(R (R Z4272 u32 32) u96 96),(R u65 Z115 65)⟩,⟨(R (R Z508 u76 76) u90 90),Z2344,(R (R (R Z5329 u32 32) u90 90) u96 96),(R (R Z508 u76 76) u90 90)⟩,⟨Z917,(R u120 (R (R Z2909 u88 88) u118 118) 120),(R (R Z6980 u92 92) u118 118),Z917⟩,⟨Z1303,Z3434,(R (R (R Z7429 u44 44) u92 92) u108 108),Z1303⟩⟩,⟨⟨(R u65 Z232 65),(R u38 Z1932 38),(R (R Z4534 u32 32) u96 96),(R u65 Z232 65)⟩,⟨(R u79 Z646 79),Z2377,(R (R (R Z5462 u32 32) u96 96) u124 124),(R u79 Z646 79)⟩,⟨Z1070,(R u127 Z3057 127),(R (R Z7030 u44 44) u108 108),Z1070⟩,⟨Z1409,Z3595,(R Z7539 u88 88),Z1409⟩⟩,⟨⟨(R Z298 u102 102),Z2024,(R (R (R Z4941 u32 32) u76 76) u96 96),(R Z298 u102 102)⟩,⟨Z717,(R u127 (R u79 Z2443 79) 127),(R (R Z6084 u44 44) u108 108),Z717⟩,⟨Z1090,Z3177,(R (R Z7203 u88 88) u92 92),Z1090⟩,⟨Z1508,Z3761,(R (R Z7671 u92 92) u118 118),Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 (R u79 Z1599 79) 127),(R (R Z4008 u32 32) u96 96),(R (R Z7798 u44 44) u108 108)⟩,⟨(R Z403 u88 88),Z2121,(R (R Z5223 u84 84) u90 90),(R Z403 u88 88)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u49 Z2610 49),Z6906,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1183,(R u127 Z3254 127),(R (R Z7286 u44 44) u108 108),Z1183⟩⟩,⟨⟨(R u65 Z128 65),(R (R u100 Z1866 100) u108 108),(R (R (R Z4377 u32 32) u90 90) u96 96),(R u65 Z128 65)⟩,⟨(R u79 Z550 79),Z2349,(R (R Z5366 u32 32) u96 96),(R u79 Z550 79)⟩,⟨(R (R Z966 u84 84) u115 115),Z2965,Z6994,(R (R Z966 u84 84) u115 115)⟩,⟨Z1364,Z3458,(R Z7472 u118 118),Z1364⟩⟩,⟨⟨(R u38 Z262 38),(R u38 Z1937 38),(R (R (R Z4548 u32 32) u96 96) u124 124),(R u38 Z262 38)⟩,⟨(R u79 Z660 79),Z2384,(R (R (R Z5521 u32 32) u90 90) u96 96),(R u79 Z660 79)⟩,⟨Z1076,(R (R Z3095 u44 44) u52 52),(R (R Z7077 u44 44) u108 108),Z1076⟩,⟨Z1471,Z3671,(R (R Z7550 u88 88) u118 118),Z1471⟩⟩,⟨⟨(R u15 Z320 15),Z2029,(R (R (R Z5005 u32 32) u76 76) u96 96),(R u15 Z320 15)⟩,⟨(R u79 Z742 79),(R Z2476 u44 44),(R (R Z6612 u44 44) u108 108),(R u79 Z742 79)⟩,⟨Z1094,Z3201,(R (R (R Z7210 u44 44) u88 88) u108 108),Z1094⟩,⟨Z1518,Z3774,(R (R (R (R Z7680 u44 44) u92 92) u108 108) u118 118),Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 (R u65 Z1704 65) 113),Z4142,(R (R (R Z7810 u44 44) u108 108) u118 118)⟩,⟨(R u65 Z449 65),(R Z2186 u108 108),(R (R Z5231 u84 84) u90 90),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z2750 u118 118),(R (R Z6947 u88 88) u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1205 u56 56),(R u63 Z3267 63),Z7354,(R Z1205 u56 56)⟩⟩,⟨⟨(R Z164 u36 36),(R Z1919 u102 102),(R (R Z4428 u32 32) u96 96),(R Z164 u36 36)⟩,⟨(R Z588 u44 44),(R u38 Z2353 38),(R (R (R Z5371 u32 32) u96 96) u124 124),(R Z588 u44 44)⟩,⟨Z973,Z2981,Z7009,Z973⟩,⟨(R Z1389 u92 92),Z3501,(R (R Z7505 u88 88) u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨Z276,(R u38 Z1942 38),(R Z4768 u84 84),Z276⟩,⟨Z695,Z2393,(R (R (R Z5541 u32 32) u90 90) u96 96),Z695⟩,⟨Z1080,(R u63 Z3126 63),Z7157,Z1080⟩,⟨Z1495,Z3682,(R Z7644 u92 92),Z1495⟩⟩,⟨⟨(R u79 Z340 79),Z2039,(R (R Z5091 u32 32) u96 96),(R u79 Z340 79)⟩,⟨(R u79 Z751 79),(R Z2501 u108 108),(R (R Z6774 u44 44) u108 108),(R u79 Z751 79)⟩,⟨Z1110,(R Z3228 u118 118),(R (R Z7236 u92 92) u118 118),Z1110⟩,⟨Z1535,Z3860,(R Z7710 u118 118),Z1535⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1550 u96 96),Z3874,Z7741⟩,⟨Z372,(R u120 Z2066 120),(R Z5195 u84 84),Z372⟩,⟨(R u15 Z765 15),(R u113 Z2535 113),(R (R Z6843 u44 44) u108 108),(R u15 Z765 15)⟩,⟨(R (R Z1128 u88 88) u118 118),(R u63 Z3238 63),(R Z7255 u118 118),(R (R Z1128 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1817 u115 115),(R Z4258 u90 90),(R u1 Z91 1)⟩,⟨Z475,Z2326,(R (R (R (R Z5266 u32 32) u84 84) u96 96) u124 124),Z475⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R u127 (R u120 Z2840 120) 127),(R Z6974 u92 92),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1296,Z3352,(R (R (R Z7406 u44 44) u88 88) u108 108),Z1296⟩⟩,⟨⟨(R u65 Z225 65),(R u38 Z1929 38),(R (R Z4526 u32 32) u96 96),(R u65 Z225 65)⟩,⟨(R u15 Z622 15),(R u38 Z2366 38),(R (R Z5457 u32 32) u96 96),(R u15 Z622 15)⟩,⟨Z1025,(R (R (R Z3017 u90 90) u114 114) u124 124),Z7018,Z1025⟩,⟨Z1398,Z3572,(R Z7524 u88 88),Z1398⟩⟩,⟨⟨(R Z295 u102 102),Z1978,(R (R (R Z4910 u32 32) u76 76) u96 96),(R Z295 u102 102)⟩,⟨Z714,(R u63 (R u15 Z2417 15) 63),(R (R Z5734 u32 32) u96 96),Z714⟩,⟨Z1087,(R u127 Z3153 127),Z7191,Z1087⟩,⟨Z1505,Z3758,(R (R (R Z7662 u44 44) u92 92) u108 108),Z1505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 (R u15 Z1573 15) 63),Z3880,(R Z7752 u118 118)⟩,⟨Z390,(R u120 Z2076 120),(R (R Z5206 u84 84) u124 124),Z390⟩,⟨(R u79 Z793 79),(R (R (R u113 Z2540 113) u114 114) u115 115),(R Z6867 u118 118),(R u79 Z793 79)⟩,⟨(R Z1177 u88 88),(R u127 Z3249 127),(R Z7276 u118 118),(R Z1177 u88 88)⟩⟩,⟨⟨(R u65 Z116 65),(R u116 (R u100 Z1856 100) 116),(R (R Z4326 u32 32) u96 96),(R u65 Z116 65)⟩,⟨(R (R Z511 u76 76) u90 90),Z2345,(R (R Z5341 u32 32) u96 96),(R (R Z511 u76 76) u90 90)⟩,⟨Z935,Z2912,Z6984,Z935⟩,⟨Z1304,Z3437,(R (R Z7432 u92 92) u118 118),Z1304⟩⟩,⟨⟨(R u65 Z237 65),(R u38 Z1933 38),(R (R Z4536 u32 32) u96 96),(R u65 Z237 65)⟩,⟨(R u79 Z647 79),Z2378,(R (R Z5463 u32 32) u96 96),(R u79 Z647 79)⟩,⟨Z1072,(R u127 Z3063 127),(R Z7032 u118 118),Z1072⟩,⟨Z1410,Z3613,(R (R (R Z7541 u44 44) u88 88) u108 108),Z1410⟩⟩,⟨⟨(R Z299 u102 102),Z2025,(R (R (R Z4955 u32 32) u76 76) u96 96),(R Z299 u102 102)⟩,⟨(R u15 Z726 15),(R u127 (R u79 Z2446 79) 127),Z6204,(R u15 Z726 15)⟩,⟨Z1091,Z3195,(R Z7204 u88 88),Z1091⟩,⟨Z1509,Z3762,(R Z7672 u92 92),Z1509⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u49 (R u1 Z1669 1) 49),(R (R (R Z4080 u32 32) u76 76) u96 96),Z7799⟩,⟨(R Z404 u88 88),Z2144,(R (R (R (R Z5224 u32 32) u84 84) u90 90) u96 96),(R Z404 u88 88)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u113 Z2738 113),(R (R Z6912 u44 44) u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1185,(R u127 Z3257 127),(R Z7288 u118 118),Z1185⟩⟩,⟨⟨(R u65 Z130 65),Z1871,(R (R (R Z4378 u32 32) u90 90) u96 96),(R u65 Z130 65)⟩,⟨(R u79 Z555 79),(R u38 Z2350 38),(R (R Z5367 u32 32) u96 96),(R u79 Z555 79)⟩,⟨(R (R Z967 u84 84) u115 115),Z2976,(R (R Z6996 u44 44) u108 108),(R (R Z967 u84 84) u115 115)⟩,⟨Z1366,Z3460,(R (R (R Z7481 u44 44) u108 108) u118 118),Z1366⟩⟩,⟨⟨(R u38 Z263 38),(R u38 Z1938 38),(R (R Z4550 u32 32) u96 96),(R u38 Z263 38)⟩,⟨Z671,Z2386,(R (R (R Z5534 u32 32) u90 90) u96 96),Z671⟩,⟨Z1077,(R (R Z3096 u44 44) u52 52),(R Z7111 u92 92),Z1077⟩,⟨Z1478,Z3672,(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),Z1478⟩⟩,⟨⟨(R u79 Z331 79),Z2030,(R (R (R (R Z5010 u32 32) u76 76) u96 96) u124 124),(R u79 Z331 79)⟩,⟨(R u79 Z743 79),(R Z2477 u44 44),(R (R Z6636 u44 44) u108 108),(R u79 Z743 79)⟩,⟨Z1095,Z3203,(R (R Z7213 u88 88) u118 118),Z1095⟩,⟨Z1519,Z3830,Z7689,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 (R u65 Z1705 65) 113),(R (R Z4146 u32 32) u96 96),(R Z7813 u118 118)⟩,⟨(R u65 Z452 65),(R Z2238 u108 108),(R (R (R Z5247 u32 32) u84 84) u96 96),(R u65 Z452 65)⟩,⟨Z864,(R u38 Z2773 38),(R Z6948 u88 88),Z864⟩,⟨Z1260,(R u63 Z3270 63),(R (R Z7378 u44 44) u108 108),Z1260⟩⟩,⟨⟨(R u100 Z174 100),(R Z1920 u102 102),(R (R Z4470 u32 32) u96 96),(R u100 Z174 100)⟩,⟨(R Z590 u44 44),Z2358,(R (R Z5372 u32 32) u96 96),(R Z590 u44 44)⟩,⟨Z975,Z2984,(R (R Z7011 u44 44) u108 108),Z975⟩,⟨(R Z1390 u92 92),Z3536,(R (R (R (R Z7507 u44 44) u88 88) u92 92) u108 108),(R Z1390 u92 92)⟩⟩,⟨⟨Z284,(R u38 Z1943 38),(R (R (R Z4773 u32 32) u84 84) u96 96),Z284⟩,⟨Z696,(R Z2395 u102 102),(R (R (R Z5606 u32 32) u96 96) u124 124),Z696⟩,⟨Z1081,(R u63 Z3127 63),(R (R (R Z7165 u44 44) u108 108) u118 118),Z1081⟩,⟨Z1496,Z3684,(R Z7645 u92 92),Z1496⟩⟩,⟨⟨(R u79 Z343 79),(R u38 Z2045 38),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u79 Z343 79)⟩,⟨(R u79 Z757 79),(R Z2503 u108 108),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u79 Z757 79)⟩,⟨Z1119,(R Z3229 u118 118),(R (R Z7243 u44 44) u108 108),Z1119⟩,⟨Z1536,Z3861,Z7711,Z1536⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11143 ok11143)
