import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s26144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 8117288054694580748428) (lf 85767544635420) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1044949476048404616) (lf 1004384089891045384) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040911055) (lf 16375513148) (lf 16040911055) (lf 16040911055))) (node (node (lf 92919001325703) (lf 3506557) (lf 92919001325703) (lf 92919001325703)) (node (lf 1035923583082487942) (lf 1135001672419278892) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1761367) (lf 13289119814) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 9003002015344788996178) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 837748699823554576) (lf 11745222791) (lf 11745222791)) (node (lf 133053390676114) (lf 117653516058676) (lf 133053390676114) (lf 133053390676114)) (node (lf 12986944728738600452128) (lf 7231790284410349322248) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 9445872513900345131228)) (node (node (lf 5838675991) (lf 1116976278525083672) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504365) (lf 16107044928) (lf 33539064504365) (lf 33539064504365)) (node (lf 16175145191) (lf 107762072190996) (lf 16175145191) (lf 16175145191)) (lf 3522833))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 1564827) (lf 85768350105628) (lf 1564827) (lf 1564827)) (node (lf 100949364644900102929432590) (lf 1004393986301149204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419347153) (lf 114362765934666) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2885804043) (lf 138546787147828) (lf 2885804043) (lf 2885804043)) (node (lf 102816082665643) (lf 119858310889516) (lf 102816082665643) (lf 102816082665643)) (node (lf 1794139) (lf 122607492366386) (lf 1794139) (lf 1794139)) (lf 70926621122665)) (node (node (lf 720655664502898824) (lf 131951059927056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7986405415) (lf 1135020364117164084) (lf 7986405415) (lf 7986405415)) (node (lf 1925351) (lf 127552476479496) (lf 1925351) (lf 1925351)) (lf 2105535)) (node (node (lf 1677893641) (lf 113259898847256) (lf 1677893641) (lf 1677893641)) (node (lf 95507501207548606221221916) (lf 1117024657037197376) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1925227) (lf 9002947938064399990804) (lf 1925227) (lf 1925227)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3195235) (lf 13221601413) (lf 13221601413)) (node (lf 4362346513) (lf 92365419610152) (lf 4362346513) (lf 4362346513)) (node (lf 16174948559) (lf 1004400584578973734) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 129757942218856) (lf 16443662547) (lf 16443662547))) (node (node (lf 80999653353768227677749252) (lf 684626313834856464) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532865973856059404) (lf 9150404811357684154414) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9224371956933029675162) (lf 1004423676336767044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8389615675)) (node (node (lf 10134659219) (lf 6420169582758764707864) (lf 10134659219) (lf 10134659219)) (node (lf 3691323417) (lf 1116992771199598646) (lf 3691323417) (lf 3691323417)) (node (lf 16443613413) (lf 7231790286609372577804) (lf 16443613413) (lf 16443613413)) (lf 8658034801)) (node (node (lf 3959644179) (lf 92369446043676) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 131955757547606) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 11408998442) (lf 68727060930605) (lf 68727060930605)) (lf 3195187))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 15302197380) (lf 11275075624) (lf 15302197380) (lf 15302197380)) (node (lf 981902380672499858) (lf 1004410480452206634) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329169461) (lf 1098992666072973372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 774704907479523460) (lf 9150359758868735950864) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 855780147877691534) (lf 9298276001523035996206) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16913244378) (lf 1004423677142073424) (lf 16913244378) (lf 16913244378)) (lf 70926889492573)) (node (node (lf 83418980732527781374738436) (lf 94568200896536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 1080966172667019322) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 990868890009960460) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 33537050976269) (lf 85767544537116) (lf 33537050976269) (lf 33537050976269)) (node (lf 15503843527) (lf 1117005965339394126) (lf 15503843527) (lf 15503843527)) (node (lf 1135039063399415980) (lf 107764085456946) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3440961)))) (node (node (node (node (lf 155655) (lf 3359055) (lf 155655) (lf 155655)) (node (lf 990879889489035404) (lf 1116978477548437532) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12175328513094792527882) (lf 14966390792) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 115461874925636) (lf 1974385) (lf 1974385))) (node (node (lf 92919001325701) (lf 3473791) (lf 92919001325701) (lf 92919001325701)) (node (lf 2751782921) (lf 9150404810258172526636) (lf 2751782921) (lf 2751782921)) (node (lf 12618104422856248672278) (lf 13959299135) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712130791)) (node (node (lf 1187857) (lf 927820693310537744) (lf 1187857) (lf 1187857)) (node (lf 7852171315) (lf 136347495432244) (lf 7852171315) (lf 7852171315)) (node (lf 843877) (lf 91268592222216) (lf 843877) (lf 843877)) (lf 1139548161054703836)) (node (node (lf 10268893331) (lf 819738700702728216) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860077) (lf 113256140750912) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257833) (lf 127553281785876) (lf 15638257833) (lf 15638257833)) (lf 3293461))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 1826967) (lf 774711498374479912) (lf 1826967) (lf 1826967)) (node (lf 131405532717255) (lf 122605479100436) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837136) (lf 115462680232016) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10403029131) (lf 6442975267) (lf 10403029131) (lf 10403029131)) (node (lf 129205167038635) (lf 138550008840236) (lf 129205167038635) (lf 129205167038635)) (node (lf 67626072694859) (lf 1044940128856637490) (lf 67626072694859) (lf 67626072694859)) (lf 136905775554793)) (node (node (lf 936836693155233928) (lf 7896134284241535614992) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135801968418983) (lf 117654187327540) (lf 135801968418983) (lf 135801968418983)) (node (lf 1089999768121016514) (lf 8117369107938839773192) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 2056383)) (node (node (lf 10268893333) (lf 136349643374616) (lf 10268893333) (lf 10268893333)) (node (lf 516151) (lf 117661569302606) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 8560280123490093989908) (lf 7181262891) (lf 7181262891)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 10805813393) (lf 819747495453573160) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 1004413778718703654) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 7748515314347014651954) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720907) (lf 702640711002193936) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125901) (lf 927837185984954414) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332555817045) (lf 1004413780866187334) (lf 53332555817045) (lf 53332555817045)) (lf 16980599027)) (node (node (lf 12013723795) (lf 7600761203478323494936) (lf 12013723795) (lf 12013723795)) (node (lf 4362510361) (lf 12214599734) (lf 4362510361) (lf 4362510361)) (node (lf 2007269) (lf 9002776796880513089548) (lf 2007269) (lf 2007269)) (lf 8657969217)) (node (node (lf 12550643867) (lf 6862963500321660567580) (lf 12550643867) (lf 12550643867)) (node (lf 1459212463387459588) (lf 138553095848026) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13429788193594314407980) (lf 115460130095146) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 9150512894450206359592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132995625029) (lf 1004418177033715754) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676543674628493180980) (lf 8117477227315245695044) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3154255887) (lf 837748699420852240) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 100061195714612) (lf 1466419) (lf 1466419)) (node (lf 138553297944732) (lf 1099000918718709842) (lf 138553297944732) (lf 138553297944732)) (lf 68726792364093)) (node (node (lf 83418980840616371656237060) (lf 95667712540696) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 32439015923739) (lf 12482936890) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781927) (lf 9002902897670079692812) (lf 16577781927) (lf 16577781927)) (lf 3211529)) (node (node (lf 85835946946058649289785356) (lf 819740898383806492) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630405) (lf 1080983764853276756) (lf 1630405) (lf 1630405)) (node (lf 7584211051) (lf 120958225186866) (lf 7584211051) (lf 7584211051)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 117658213859356) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053955576127045770) (lf 1004413776705437704) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577312605488510992464) (lf 134153572876356) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268844169) (lf 83567380529176) (lf 10268844169) (lf 10268844169)) (node (lf 11342766217) (lf 94563637657644) (lf 11342766217) (lf 11342766217)) (node (lf 14430134423) (lf 14765514844) (lf 14430134423) (lf 14430134423)) (lf 16577880247)) (node (node (lf 10035389073414974177288) (lf 79171280175120) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4094074901) (lf 14630469684) (lf 4094074901) (lf 4094074901)) (node (lf 843843) (lf 97865662087176) (lf 843843) (lf 843843)) (lf 1007727)) (node (node (lf 14429642899) (lf 102264782405656) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 6443139136) (lf 68723839311925) (lf 68723839311925)) (node (lf 16712016101) (lf 882786895388966932) (lf 16712016101) (lf 16712016101)) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 1318945) (lf 783718697629237288) (lf 1318945) (lf 1318945)) (node (lf 8781650092566125265038) (lf 1004417076045676564) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986913395) (lf 134154378182736) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 16644595832) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981860438154) (lf 95661807009838) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 138003542139083) (lf 122608834625596) (lf 138003542139083) (lf 138003542139083)) (lf 17249018101)) (node (node (lf 1812111379) (lf 981863889644453904) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220062870) (lf 1135039055815114804) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7047258181) (lf 9002902895471056437256) (lf 7047258181) (lf 7047258181)) (lf 1958111)) (node (node (lf 10268876937) (lf 83569326850072) (lf 10268876937) (lf 10268876937)) (node (lf 1564847) (lf 136353267253326) (lf 1564847) (lf 1564847)) (node (lf 15906726059) (lf 107763280150566) (lf 15906726059) (lf 15906726059)) (lf 3375405))) (node (node (node (lf 4764803079) (lf 3342697) (lf 4764803079) (lf 4764803079)) (node (lf 352291) (lf 837761893963087912) (lf 352291) (lf 352291)) (node (lf 63228026216531) (lf 1044957720237375526) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 909834881834975292) (lf 2007157) (lf 2007157))) (node (node (lf 95117487743109) (lf 9297861653864642740240) (lf 95117487743109) (lf 95117487743109)) (node (lf 25841409253391) (lf 95663954591790) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398294557) (lf 1062972120894373958) (lf 51133398294557) (lf 51133398294557)) (lf 16846315739)) (node (node (lf 14161436819) (lf 6715371531134182948888) (lf 14161436819) (lf 14161436819)) (node (lf 8120606745) (lf 1116992771199762486) (lf 8120606745) (lf 8120606745)) (node (lf 7986815079) (lf 108861046964236) (lf 7986815079) (lf 7986815079)) (lf 17249018097)) (node (node (lf 12550627467) (lf 783712100559470620) (lf 12550627467) (lf 12550627467)) (node (lf 125357547602052) (lf 136355548954736) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507057873069) (lf 134151828045866) (lf 132507057873069) (lf 132507057873069)) (lf 3211577))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218610196615) (lf 9298275998224501112872) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734814781461) (lf 1099000916034355242) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 8560280149878373056580) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301723143) (lf 79171280076816) (lf 5301723143) (lf 5301723143)) (node (lf 92487031319405306755432466) (lf 1135007169977434164) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778331) (lf 1099008066416705644) (lf 778331) (lf 778331)) (lf 114852675792886373586534460)) (node (node (lf 702645114753925252) (lf 83567179104280) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1126004372998078634) (lf 138550948364346) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66528037642343) (lf 9002956940865608237068) (lf 66528037642343) (lf 66528037642343)) (lf 3326217)) (node (node (lf 86322065875085) (lf 837755296893321244) (lf 86322065875085) (lf 86322065875085)) (node (lf 1908935) (lf 1117024657037197408) (lf 1908935) (lf 1908935)) (node (lf 7449960527) (lf 13153894460) (lf 7449960527) (lf 7449960527)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 1564833) (lf 136349911810076) (lf 1564833) (lf 1564833)) (node (lf 44535523139655) (lf 12818939916) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192107241) (lf 120959567364166) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1138699) (lf 426019) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 1135001672419377196) (lf 1400875) (lf 1400875)) (node (lf 1761433) (lf 15839256684) (lf 1761433) (lf 1761433)) (lf 2039929)) (node (node (lf 79724190736521) (lf 113259361976336) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363716799950764785684) (lf 16912449588) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 106994141370981130044981282) (lf 111059801817096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105595)) (node (node (lf 1253401) (lf 83569326686232) (lf 1253401) (lf 1253401)) (node (lf 33538661785629) (lf 119853210615872) (lf 33538661785629) (lf 33538661785629)) (node (lf 136905372803241) (lf 8560172037099036901396) (lf 136905372803241) (lf 136905372803241)) (lf 3473695))) (node (node (node (lf 1122437) (lf 3490145) (lf 1122437) (lf 1122437)) (node (lf 6509830173) (lf 837761893560385576) (lf 6509830173) (lf 6509830173)) (node (lf 53331750412305) (lf 1099000914557960212) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332403) (lf 134154512400466) (lf 8255332403) (lf 8255332403))) (node (node (lf 7453250302387237781643) (lf 5756068777307456864272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 1135002771930906670) (lf 33538124898317) (lf 33538124898317)) (node (lf 138003407855771) (lf 1004411581708681284) (lf 138003407855771) (lf 138003407855771)) (lf 2056315)) (node (node (lf 5570224147) (lf 8855419019271705673744) (lf 5570224147) (lf 5570224147)) (node (lf 8120623157) (lf 12214337590) (lf 8120623157) (lf 8120623157)) (node (lf 15906709733) (lf 8117513223126915891208) (lf 15906709733) (lf 15906709733)) (lf 8658067577)) (node (node (lf 1946378259) (lf 756690502795198492) (lf 1946378259) (lf 1946378259)) (node (lf 581699) (lf 16107044948) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 127554489745446) (lf 16846250155) (lf 16846250155)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (node (lf 15369314437) (lf 1116985074618204200) (lf 15369314437) (lf 15369314437)) (node (lf 102158438020456222074355730) (lf 14966669354) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 936859778536783932) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 702640716170477700) (lf 6420241635954756255760) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943849737030778894) (lf 11677630510) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 68725987057693) (lf 1004423676739420234) (lf 68725987057693) (lf 68725987057693)) (lf 16846119099)) (node (node (lf 46731190542357) (lf 9150341748868272947224) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120508441) (lf 12482773050) (lf 8120508441) (lf 8120508441)) (node (lf 6912794663) (lf 127552744914956) (lf 6912794663) (lf 6912794663)) (lf 3195139)) (node (node (lf 33537051025429) (lf 837755296490618908) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027664488512300269574) (lf 981897974504915022) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091565) (lf 8117504234619358806058) (lf 139104396091565) (lf 139104396091565)) (lf 3178813))) (node (node (node (lf 9740061028098481635332) (lf 3219847) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 100617059360903) (lf 837764092583641132) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045589) (lf 1826876) (lf 64327672045589) (lf 64327672045589)) (node (lf 138554908754148) (lf 9003074065242245660740) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745239183) (lf 819734301314039824) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 102261024309300) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827031) (lf 8117197971152999383048) (lf 1827031) (lf 1827031)) (lf 141304224719085)) (node (node (lf 85772108734596) (lf 963853888912785432) (lf 85772108734596) (lf 85772108734596)) (node (lf 35738222026805) (lf 688192) (lf 35738222026805) (lf 35738222026805)) (node (lf 13282196222757368004648) (lf 91269397528596) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326221)) (node (node (lf 121506840682645) (lf 9150422815860589019164) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613961) (lf 122608834625599) (lf 1613961) (lf 1613961)) (node (lf 16175194319) (lf 14093533244) (lf 16175194319) (lf 16175194319)) (lf 3211591))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 90117) (lf 90117)) (node (lf 990879889489084564) (lf 981870486714056732) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663051) (lf 1004393985495842824) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 108864805060676) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268778631) (lf 3359103) (lf 10268778631) (lf 10268778631)) (node (lf 1035927981128999046) (lf 6863008545114027376684) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 65426781003847) (lf 14966898758) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896951) (lf 9003074085033454960744) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 102264245534736) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322962) (lf 119852807749684) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12987084341976450695200) (lf 7748299118475156291592) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1153060609606975724)) (node (node (lf 3691175955) (lf 1134990677303001112) (lf 3691175955) (lf 3691175955)) (node (lf 33539064504349) (lf 16643981376) (lf 33539064504349) (lf 33539064504349)) (node (lf 132506789404841) (lf 114359142055956) (lf 132506789404841) (lf 132506789404841)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 1826971) (lf 1134992876326518812) (lf 1826971) (lf 1826971)) (node (lf 100949364644899552838074382) (lf 12819005460) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9445818464107210014928) (lf 120959835799626) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2885902347) (lf 524323) (lf 2885902347) (lf 2885902347)) (node (lf 96218878664843) (lf 11543511084) (lf 96218878664843) (lf 96218878664843)) (node (lf 51133398278219) (lf 1004410480989077554) (lf 51133398278219) (lf 51133398278219)) (lf 8121131113)) (node (node (lf 7674566190327676371080) (lf 136349106503696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7986405399) (lf 6443139124) (lf 7986405399) (lf 7986405399)) (node (lf 1990887) (lf 129751499767816) (lf 1990887) (lf 1990887)) (lf 2056439)) (node (node (lf 2214797321) (lf 10201235480) (lf 2214797321) (lf 2214797321)) (node (lf 95509714816837451367415836) (lf 1135039055815114816) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315742795) (lf 8117513229723985657876) (lf 7315742795) (lf 7315742795)) (lf 3227943))) (node (node (node (lf 1220741) (lf 3228003) (lf 1220741) (lf 1220741)) (node (lf 6509830161) (lf 1080956277062271016) (lf 6509830161) (lf 6509830161)) (node (lf 14027448465) (lf 122606687060006) (lf 14027448465) (lf 14027448465)) (node (lf 16443662515) (lf 134155988795496) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 684626314640162832) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1351139265865949196) (lf 837765192497971246) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 9224371956933029609626) (lf 1044942878508122180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8255332411)) (node (node (lf 10403094675) (lf 702645108243398680) (lf 10403094675) (lf 10403094675)) (node (lf 8120623145) (lf 1135007169977516086) (lf 8120623145) (lf 8120623145)) (node (lf 15906676933) (lf 7674512144379207122956) (lf 15906676933) (lf 15906676933)) (lf 8658034785)) (node (node (lf 6107389979) (lf 9150341751067296202780) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 138552827412566) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 107763548586026) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227955))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 15302230148) (lf 131952670539816) (lf 15302230148) (lf 15302230148)) (node (lf 1089988771729391762) (lf 1004411579963850794) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389332) (lf 990907372917112892) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1171471) (lf 783705503489703952) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 837769590141796404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832844956) (lf 1099000918584492112) (lf 14832844956) (lf 14832844956)) (lf 68727329366109)) (node (node (lf 83418980840616371656237074) (lf 783709901536215064) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 33539064487979) (lf 1116994970222854202) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 7674728317161321299980) (lf 16040911047) (lf 16040911047)) (lf 3326211)) (node (node (lf 51129237020685) (lf 85768349843484) (lf 51129237020685) (lf 51129237020685)) (node (lf 13893165191) (lf 9150666037728258162766) (lf 13893165191) (lf 13893165191)) (node (lf 1135037413930598572) (lf 111062620389426) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3473729)))) (node (node (node (node (lf 155659) (lf 3457359) (lf 155659) (lf 155659)) (node (lf 270351) (lf 1134992876326354972) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 122604673794056) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129856946281) (lf 120959433146436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268778629) (lf 3506559) (lf 10268778629) (lf 10268778629)) (node (lf 7046766631) (lf 102266124582956) (lf 7046766631) (lf 7046766631)) (node (lf 12618104422856248573974) (lf 14966980688) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712130775)) (node (node (lf 9346855575561) (lf 79170474868752) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661834773) (lf 138546787123252) (lf 33538661834773) (lf 33538661834773)) (node (lf 876645) (lf 93467615510536) (lf 876645) (lf 876645)) (lf 1153060609204256988)) (node (node (lf 10268893319) (lf 8855256894083166552088) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 1135020364117164096) (lf 68723570860061) (lf 68723570860061)) (node (lf 136905372803301) (lf 129752305074196) (lf 136905372803301) (lf 136905372803301)) (lf 3326229))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 1564815) (lf 774711499179786280) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125297862) (lf 1004410478975811604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731804368) (lf 120960238452816) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11476770955) (lf 6442999872) (lf 11476770955) (lf 11476770955)) (node (lf 102816082649227) (lf 1116987273641721900) (lf 102816082649227) (lf 102816082649227)) (node (lf 104576584825608357357961242) (lf 1062972119552196658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16712130805)) (node (node (lf 936836693155217544) (lf 8043708236831480463376) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 855784546461073558) (lf 119853210615860) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876069) (lf 990866690986704904) (lf 1876069) (lf 1876069)) (lf 2023663)) (node (node (lf 10268893321) (lf 138548666662936) (lf 10268893321) (lf 10268893321)) (node (lf 516143) (lf 119860592590926) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 9003001981259928535060) (lf 16040960235) (lf 16040960235)) (lf 3195179))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 10805780625) (lf 100066832859176) (lf 10805780625) (lf 10805780625)) (node (lf 50033618231379) (lf 1004417077253636134) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 8117450195821876772914) (lf 16846315699) (lf 16846315699))) (node (node (lf 95117487743115) (lf 702640712344371216) (lf 95117487743115) (lf 95117487743115)) (node (lf 15906218125) (lf 95663149285422) (lf 15906218125) (lf 15906218125)) (node (lf 68725987057755) (lf 1004417079401119814) (lf 68725987057755) (lf 68725987057755)) (lf 16980599019)) (node (node (lf 14161207443) (lf 702645111196188696) (lf 14161207443) (lf 14161207443)) (node (lf 8120705077) (lf 131953610063926) (lf 8120705077) (lf 8120705077)) (node (lf 1876165) (lf 97865930522636) (lf 1876165) (lf 1876165)) (lf 8657838145)) (node (node (lf 14698127515) (lf 774704902110019612) (lf 14698127515) (lf 14698127515)) (node (lf 1459221259480481796) (lf 16107044960) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788191944845590572) (lf 120957688315946) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3195253) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 1116985074618368040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327672045651) (lf 1004423674591936554) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187076642734132) (lf 8117513256112264724548) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5301739535) (lf 79169132593168) (lf 5301739535) (lf 5301739535)) (node (lf 63225878437907) (lf 100062001020980) (lf 63225878437907) (lf 63225878437907)) (node (lf 16913244316) (lf 1062972122370768988) (lf 16913244316) (lf 16913244316)) (lf 114852675792889672658419804)) (node (node (lf 86321931657363) (lf 9150368770466037219352) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 12483035194) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15503777959) (lf 9002920912068589207564) (lf 15503777959) (lf 15503777959)) (lf 3227913)) (node (node (lf 85837127537679366701088780) (lf 100066027552796) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1712327) (lf 1117012562409111636) (lf 1712327) (lf 1712327)) (node (lf 7584211047) (lf 127555295051826) (lf 7584211047) (lf 7584211047)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 1138821) (lf 1138821)) (node (lf 1319067) (lf 119857237147676) (lf 1319067) (lf 1319067)) (node (lf 1053962173196812426) (lf 1004418174752014344) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242064) (lf 111063962566726) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11342585993) (lf 13087473688) (lf 11342585993) (lf 11342585993)) (node (lf 15637749927) (lf 94564442964012) (lf 15637749927) (lf 15637749927)) (node (lf 16577650887) (lf 14967079004) (lf 16577650887) (lf 16577650887)) (lf 16577781975)) (node (node (lf 10035389081661512728588) (lf 1080943082922835984) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7852236853) (lf 786484) (lf 7852236853) (lf 7852236853)) (node (lf 843811) (lf 9127297032) (lf 843811) (lf 843811)) (lf 974959)) (node (node (lf 12282159239) (lf 9297996766251510611992) (lf 12282159239) (lf 12282159239)) (node (lf 35738221912093) (lf 136347495596096) (lf 35738221912093) (lf 35738221912093)) (node (lf 136904835899561) (lf 936830091722719252) (lf 136904835899561) (lf 136904835899561)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 2214830105) (lf 783718698434543656) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 1004418175557320724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 120960372670546) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 16912449571) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578930204810) (lf 11677368366) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 121510733373595) (lf 122610311200828) (lf 121510733373595) (lf 121510733373595)) (lf 16712114409)) (node (node (lf 3422724115) (lf 1080943082922999824) (lf 3422724115) (lf 3422724115)) (node (lf 4362526773) (lf 837769590544482358) (lf 4362526773) (lf 4362526773)) (node (lf 7852630117) (lf 8117477194329896861704) (lf 7852630117) (lf 7852630117)) (lf 1958079)) (node (node (lf 10805780617) (lf 1080947480969510936) (lf 10805780617) (lf 10805780617)) (node (lf 4362575905) (lf 14362001492) (lf 4362575905) (lf 4362575905)) (node (lf 16040943819) (lf 108862791794726) (lf 16040943819) (lf 16040943819)) (lf 3457325))) (node (node (node (lf 4764852231) (lf 3178861) (lf 4764852231) (lf 4764852231)) (node (lf 417827) (lf 9297996775047603634216) (lf 417827) (lf 417827)) (node (lf 50033618214931) (lf 1062972118746890278) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867123) (lf 945863679390810172) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 95118293082253) (lf 756683905725431824) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142112669538808283150) (lf 1080959575597252654) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 68725718605853) (lf 1099000917913403462) (lf 68725718605853) (lf 68725718605853)) (lf 16846315707)) (node (node (lf 7748434236364146507923) (lf 756688304577249304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362412057) (lf 1116992771199860790) (lf 4362412057) (lf 4362412057)) (node (lf 7047274567) (lf 114358605185036) (lf 7047274567) (lf 7047274567)) (lf 141304157634800)) (node (node (lf 14698111115) (lf 783712101364776988) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 138554572243056) (lf 1630279) (lf 1630279)) (node (lf 139104127639725) (lf 990885382684377130) (lf 139104127639725) (lf 139104127639725)) (lf 3277113))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005338443943) (lf 783720896652492844) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327135158293) (lf 12819251250) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 9003002007648207601732) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 1080943082922737680) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 102258876825652) (lf 102816619585683) (lf 102816619585683)) (node (lf 778327) (lf 5460866824533992112136) (lf 778327) (lf 778327)) (lf 139105067245805)) (node (node (lf 85772108734610) (lf 10200973336) (lf 85772108734610) (lf 85772108734610)) (node (lf 1126004372998078618) (lf 9298239979323086733370) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66528037642281) (lf 8560280119092047478796) (lf 66528037642281) (lf 66528037642281)) (lf 3178765)) (node (node (lf 121506572230805) (lf 102265050841116) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630345) (lf 1135043453861691488) (lf 1630345) (lf 1630345)) (node (lf 7449731119) (lf 13288128572) (lf 7449731119) (lf 7449731119)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 1826977) (lf 138548935098396) (lf 1826977) (lf 1826977)) (node (lf 61028197556295) (lf 14966423564) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107217) (lf 127556637229126) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1812045835) (lf 548916) (lf 1812045835) (lf 1812045835)) (node (lf 32438747504683) (lf 113261241024556) (lf 32438747504683) (lf 32438747504683)) (node (lf 16711868569) (lf 15839518828) (lf 16711868569) (lf 16711868569)) (lf 66528440393833)) (node (node (lf 114908697059469) (lf 9664364560) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 113255335444532) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 114358336749576) (lf 1892581) (lf 1892581)) (lf 2105591)) (node (node (lf 1677910037) (lf 1080947480969347096) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810925) (lf 1135026961187029056) (lf 68723570810925) (lf 68723570810925)) (node (lf 16175145129) (lf 9002893894868871446548) (lf 16175145129) (lf 16175145129)) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 2214797329) (lf 92363272126504) (lf 2214797329) (lf 2214797329)) (node (lf 62127843434513) (lf 1004396186532397094) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 127558113624156) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 684626311687372816) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 6863008546213539004462) (lf 59927477723179) (lf 59927477723179)) (node (lf 138003407790235) (lf 1004413780731969604) (lf 138003407790235) (lf 138003407790235)) (lf 8389615731)) (node (node (lf 3422773267) (lf 1116971880478933008) (lf 3422773267) (lf 3422773267)) (node (lf 4362526761) (lf 100061195796534) (lf 4362526761) (lf 4362526761)) (node (lf 16443580645) (lf 9002956938666584981512) (lf 16443580645) (lf 16443580645)) (lf 8658067569)) (node (node (lf 1946378251) (lf 6715371533333206204444) (lf 1946378251) (lf 1946378251)) (node (lf 614467) (lf 16643981396) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 129753513033766) (lf 15772246187) (lf 15772246187)) (lf 3506479))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (node (lf 11544100996) (lf 1134999473396121640) (lf 11544100996) (lf 11544100996)) (node (lf 133605361377491) (lf 105014769451050) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 990902974870536252) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 774698310208405636) (lf 774698305040252944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384971431) (lf 136351119769646) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718556701) (lf 1062972121162809418) (lf 68725718556701) (lf 68725718556701)) (lf 2072701)) (node (node (lf 46732801155093) (lf 6420241640352802766872) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511056562061215858712) (lf 102260219052090) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 16040927463) (lf 129751768203276) (lf 16040927463) (lf 16040927463)) (lf 3219847)) (node (node (lf 33537051025421) (lf 85766202359836) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027736546106338197510) (lf 1117005965339295822) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127590573) (lf 8560280135584721895466) (lf 139104127590573) (lf 139104127590573)) (lf 3326269))) (node (node (node (lf 9740061028098951421958) (lf 3375485) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127005875364007) (lf 94562295382060) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135043605) (lf 13153894463) (lf 64327135043605) (lf 64327135043605)) (node (lf 138555110105316) (lf 8117504252211544850506) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13892722831) (lf 100065222246416) (lf 13892722831) (lf 13892722831)) (node (lf 102266796662930) (lf 1135009369000722484) (lf 102266796662930) (lf 102266796662930)) (node (lf 1827023) (lf 9002641686692668473352) (lf 1827023) (lf 1827023)) (lf 141304224719069)) (node (node (lf 1677910035) (lf 981868287690702872) (lf 1677910035) (lf 1677910035)) (node (lf 35738222026797) (lf 14362001472) (lf 35738222026797) (lf 35738222026797)) (node (lf 13282196226605860044840) (lf 93468420816916) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3375377)) (node (node (lf 121506840682637) (lf 9297996768450533867548) (lf 121506840682637) (lf 121506840682637)) (node (lf 1908945) (lf 122609103093823) (lf 1908945) (lf 1908945)) (node (lf 16175194287) (lf 14764703804) (lf 16175194287) (lf 16175194287)) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 990879889489084556) (lf 85768349941788) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 58829979639883) (lf 1004396184519131144) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 111063828348996) (lf 16040714415) (lf 16040714415))) (node (node (lf 11342520455) (lf 3383707) (lf 11342520455) (lf 11342520455)) (node (lf 1035927981531652230) (lf 819749694476828716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 47834326425623) (lf 13557555274) (lf 47834326425623) (lf 47834326425623)) (lf 7986667575)) (node (node (lf 13892968591) (lf 9297996761853464100880) (lf 13892968591) (lf 13892968591)) (node (lf 4094074931) (lf 6442975284) (lf 4094074931) (lf 4094074931)) (node (lf 106390194929471084095471648) (lf 8117233999950018412552) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1153060609606975708)) (node (node (lf 5838659603) (lf 819738699360550936) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860085) (lf 16912449600) (lf 68723570860085) (lf 68723570860085)) (node (lf 16712016103) (lf 115458653700116) (lf 16712016103) (lf 16712016103)) (lf 3195157))) (node (node (node (lf 873778601320824964) (lf 3490135) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1237135) (lf 9298239962830412316700) (lf 1237135) (lf 1237135)) (node (lf 131405666967755) (lf 14966489108) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731837160) (lf 127556905664586) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5033517067) (lf 548928) (lf 5033517067) (lf 5033517067)) (node (lf 129204361732267) (lf 131952938975276) (lf 129204361732267) (lf 129204361732267)) (node (lf 51133398278171) (lf 1004417078058942514) (lf 51133398278171) (lf 51133398278171)) (lf 8658034793)) (node (node (lf 936828446616682632) (lf 138548129792016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730988573316399126) (lf 131948912214068) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990891) (lf 134149546344456) (lf 1990891) (lf 1990891)) (lf 2056431)) (node (node (lf 10330320810210796666888) (lf 10201333784) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 532543) (lf 1135043453861691456) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 8560235087493820203028) (lf 7315742763) (lf 7315742763)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 6510092321) (lf 1134999473396023336) (lf 6510092321) (lf 6510092321)) (node (lf 16174948497) (lf 1004410480183771174) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 134156257230956) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652990688889487364) (lf 702640710196887568) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611234445) (lf 102266258800686) (lf 11611234445) (lf 11611234445)) (node (lf 9224371956382669815962) (lf 1062972120760156228) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8255266907)) (node (node (lf 12013707411) (lf 702645109048705048) (lf 12013707411) (lf 12013707411)) (node (lf 8120623129) (lf 113261912113206) (lf 8120623129) (lf 8120623129)) (node (lf 1941733) (lf 91268860657676) (lf 1941733) (lf 1941733)) (lf 8658034753)) (node (node (lf 10537361555) (lf 9297915703657241051164) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 14630518874) (lf 1728707) (lf 1728707)) (node (lf 110016824881924623630630956) (lf 108863060230186) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3309875))) (node (node (node (lf 11208417415) (lf 3506545) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 136350717116456) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 1004413778987139114) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389300) (lf 1098999263142838332) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1140973579) (lf 783705504295010320) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664260750) (lf 100059853537332) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138553297944732) (lf 1004423677276291154) (lf 138553297944732) (lf 138553297944732)) (lf 68727329366077)) (node (node (lf 83418980840614172431630340) (lf 6862972505321892069400) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064422427) (lf 1135009369000771642) (lf 33539064422427) (lf 33539064422427)) (node (lf 16040911015) (lf 8117450174931155845132) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 51131384569877) (lf 1080949679992504348) (lf 51131384569877) (lf 51131384569877)) (node (lf 15503909063) (lf 9298276019115222040654) (lf 15503909063) (lf 15503909063)) (node (lf 1135039063399366828) (lf 114361155321906) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3506497)))) (node (node (node (node (lf 286739) (lf 3490127) (lf 286739) (lf 286739)) (node (lf 221199) (lf 113260167282716) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 1004410478170505224) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 70926084186217) (lf 127556503011396) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11342520453) (lf 3539327) (lf 11342520453) (lf 11342520453)) (node (lf 57727112241161) (lf 837764094328520748) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430134471) (lf 14094426194) (lf 14430134471) (lf 14430134471)) (lf 16712130743)) (node (node (lf 18143082815497) (lf 963849490866372624) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325524299827) (lf 13825065012) (lf 64325524299827) (lf 64325524299827)) (node (lf 876647) (lf 8117333079141820743688) (lf 876647) (lf 876647)) (lf 1056879)) (node (node (lf 12282175639) (lf 9150404799263056248856) (lf 12282175639) (lf 12282175639)) (node (lf 35738221977645) (lf 117653516222528) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175145189) (lf 134150351650836) (lf 16175145189) (lf 16175145189)) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3244381) (lf 4630585349) (lf 4630585349)) (node (lf 1826959) (lf 94569274638376) (lf 1826959) (lf 1826959)) (node (lf 8191291231262545068174) (lf 1004411578487455764) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011597586640) (lf 127557308317776) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 13624254603) (lf 688163) (lf 13624254603) (lf 13624254603)) (node (lf 837765199746654346) (lf 819750793317351470) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510733439179) (lf 1099000916571226162) (lf 121510733439179) (lf 121510733439179)) (lf 16712130793)) (node (node (lf 1204243) (lf 927820694518611984) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 131948912312372) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7315726437) (lf 7748515291257270468616) (lf 7315726437) (lf 7315726437)) (lf 2023647)) (node (node (lf 88520954912905) (lf 927825091759816728) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564859) (lf 13825212494) (lf 1564859) (lf 1564859)) (node (lf 16846266603) (lf 97867675353126) (lf 16846266603) (lf 16846266603)) (lf 3244331))) (node (node (node (lf 1543577607) (lf 3228009) (lf 1543577607) (lf 1543577607)) (node (lf 88521156264080) (lf 819747496795750440) (lf 88521156264080) (lf 88521156264080)) (node (lf 47834460741651) (lf 1004418176765280294) (lf 47834460741651) (lf 47834460741651)) (node (lf 16309182643) (lf 8117504239017405317170) (lf 16309182643) (lf 16309182643))) (node (node (lf 95118293049483) (lf 8043483056850111528976) (lf 95118293049483) (lf 95118293049483)) (node (lf 129753983303820) (lf 963865983540789294) (lf 129753983303820) (lf 129753983303820)) (node (lf 53332555816989) (lf 1004418178912763974) (lf 53332555816989) (lf 53332555816989)) (lf 16980599003)) (node (node (lf 12013756563) (lf 8855139800492854706200) (lf 12013756563) (lf 12013756563)) (node (lf 3557105689) (lf 136351656640566) (lf 3557105689) (lf 3557105689)) (node (lf 1892455) (lf 9395732492) (lf 1892455) (lf 1892455)) (lf 17249050873)) (node (node (lf 12550627475) (lf 94568469331996) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 16643981408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314358828) (lf 127554758180906) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3522871))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 1134999473396285480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132995624981) (lf 1044940128319766570) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 8560235113882099269700) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154239499) (lf 9664102416) (lf 3154239499) (lf 3154239499)) (node (lf 92484965266054652776169490) (lf 1080963973643681844) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1826911) (lf 1099000919389798492) (lf 1826911) (lf 1826911)) (lf 114852675792889672658288700)) (node (node (lf 86321931657349) (lf 819738698689445912) (lf 86321931657349) (lf 86321931657349)) (node (lf 102816351084699) (lf 131953878499386) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870068535266164902) (lf 8117504218126684389388) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260681)) (node (node (lf 85837127663781805736280084) (lf 819740900531290140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15638077639) (lf 136347495694420) (lf 15638077639) (lf 15638077639)) (node (lf 7584211023) (lf 129754318340146) (lf 7584211023) (lf 7584211023)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 1204357) (lf 1204357)) (node (lf 1319063) (lf 10469769244) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 1062972116733624328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209296) (lf 114362497499206) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11342651529) (lf 85765396914204) (lf 11342651529) (lf 11342651529)) (node (lf 15637749897) (lf 1080958476085624876) (lf 15637749897) (lf 15637749897)) (node (lf 9076798001593970114710) (lf 15570821224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781943)) (node (node (lf 10035389081661512728584) (lf 1116971880478670864) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 7852171285) (lf 16107044916) (lf 7852171285) (lf 7852171285)) (node (lf 942187) (lf 107761266884616) (lf 942187) (lf 942187)) (lf 909375)) (node (node (lf 14429642887) (lf 10201071640) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311917) (lf 138546787287104) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241449) (lf 7748515297854340235284) (lf 15638241449) (lf 15638241449)) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 2214830097) (lf 7600842277067709333544) (lf 2214830097) (lf 2214830097)) (node (lf 1712209) (lf 1004423673115541524) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 127557442535506) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 113255335444515) (lf 13624369291) (lf 13624369291)) (node (lf 1053944579064422538) (lf 95663954493486) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 138003407855819) (lf 127556167467068) (lf 138003407855819) (lf 138003407855819)) (lf 17249018089)) (node (node (lf 5570207763) (lf 1116971880478834704) (lf 5570207763) (lf 5570207763)) (node (lf 3691421737) (lf 837769592691966006) (lf 3691421737) (lf 3691421737)) (node (lf 7315693637) (lf 9002920909869565952008) (lf 7315693637) (lf 7315693637)) (lf 1827007)) (node (node (lf 720660063086346376) (lf 1116976278525345816) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11806492703664705601568) (lf 14630469716) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943787) (lf 114360350015526) (lf 16040943787) (lf 16040943787)) (lf 3359023))) (node (node (node (lf 4764917767) (lf 3195245) (lf 4764917767) (lf 4764917767)) (node (lf 11611218053) (lf 11274813480) (lf 11611218053) (lf 11611218053)) (node (lf 102158438002440724053245970) (lf 1099000915765919782) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306159701) (lf 990899676335603772) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 95118293049477) (lf 92368640737296) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594852366) (lf 1116988373153087534) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725987057749) (lf 1004417079669555274) (lf 68725987057749) (lf 68725987057749)) (lf 16846250203)) (node (node (lf 1220629) (lf 92369177608216) (lf 1220629) (lf 1220629)) (node (lf 8120705065) (lf 9150666024534118629430) (lf 8120705065) (lf 8120705065)) (node (lf 7047274535) (lf 115458116829196) (lf 7047274535) (lf 7047274535)) (lf 3162371)) (node (node (lf 14698373275) (lf 7600842270470639566876) (lf 14698373275) (lf 14698373275)) (node (lf 47834057990151) (lf 138555109113976) (lf 47834057990151) (lf 47834057990151)) (node (lf 139104396091621) (lf 8117450191423830261802) (lf 139104396091621) (lf 139104396091621)) (lf 3326265))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100616656707719) (lf 7600842279266732589100) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327672045637) (lf 14966734898) (lf 64327672045637) (lf 64327672045637)) (node (lf 138555110105330) (lf 8707908145663846449220) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9731956875) (lf 1134986279256490000) (lf 9731956875) (lf 9731956875)) (node (lf 133603213631667) (lf 12482723892) (lf 133603213631667) (lf 133603213631667)) (node (lf 778319) (lf 76974940848136) (lf 778319) (lf 778319)) (lf 139105067245789)) (node (node (lf 83572884127876) (lf 927825091356950552) (lf 83572884127876) (lf 83572884127876)) (node (lf 1126004372998013082) (lf 9298276008120105762874) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13282196226605860044900) (lf 9003056020057410568204) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244301)) (node (node (lf 121506572230797) (lf 837755299040804892) (lf 121506572230797) (lf 121506572230797)) (node (lf 1712325) (lf 122605479125012) (lf 1712325) (lf 1712325)) (node (lf 16175194347) (lf 13556596796) (lf 16175194347) (lf 16175194347)) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 1269911) (lf 7896134290838605381660) (lf 1269911) (lf 1269911)) (node (lf 43435743043599) (lf 1004411577950584844) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419347177) (lf 129755660517446) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2885787659) (lf 1597492) (lf 2885787659) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 11543412780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 2039961) (lf 16376127604) (lf 2039961) (lf 2039961)) (lf 8121147509)) (node (node (lf 88520417976457) (lf 119856431841296) (lf 88520417976457) (lf 88520417976457)) (node (lf 3691405351) (lf 113256140750900) (lf 3691405351) (lf 3691405351)) (node (lf 1925349) (lf 115457848393736) (lf 1925349) (lf 1925349)) (lf 2105583)) (node (node (lf 1677910025) (lf 1116976278525181976) (lf 1677910025) (lf 1677910025)) (node (lf 68723570810909) (lf 136347495694400) (lf 68723570810909) (lf 68723570810909)) (node (lf 16712016041) (lf 8117459186528457113620) (lf 16712016041) (lf 16712016041)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 4362346521) (lf 11274715176) (lf 4362346521) (lf 4362346521)) (node (lf 62128917192721) (lf 12819152934) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 129757136912476) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559947) (lf 684626312492679184) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964941) (lf 819750793988456494) (lf 59926403964941) (lf 59926403964941)) (node (lf 9224371956933029675210) (lf 1004417079266902084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8389615723)) (node (node (lf 5570256915) (lf 9150666003643397701648) (lf 5570256915) (lf 5570256915)) (node (lf 4362526745) (lf 100062001102902) (lf 4362526745) (lf 4362526745)) (node (lf 15638241477) (lf 9003056017858387312648) (lf 15638241477) (lf 15638241477)) (lf 8658067553)) (node (node (lf 3959660571) (lf 6862945485923151052828) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 16912449620) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 134151559610406) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522863))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 15302230184) (lf 113260972589096) (lf 15302230184) (lf 15302230184)) (node (lf 133605092909203) (lf 122606955495466) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306045013) (lf 945870276460675132) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 774704907479523466) (lf 94567664025616) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403384971407) (lf 927837187193028654) (lf 131403384971407) (lf 131403384971407)) (node (lf 12839492372788973043740) (lf 1099000918181838922) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 68727732019293)) (node (node (lf 46732801187861) (lf 774702702281457688) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511308763640348606488) (lf 981886979388473402) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 16577798375) (lf 134149814779916) (lf 16577798375) (lf 16577798375)) (lf 3227907)) (node (node (lf 33537319477269) (lf 10469408796) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027736550504384708614) (lf 963883576398102606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399416036) (lf 9003074050948594499626) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3350935))) (node (node (node (lf 9740061028098951421956) (lf 3391869) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 819750800968704134) (lf 11543150636) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12544308438262509879316) (lf 13154902084) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147507) (lf 8117513262709334491216) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222795) (lf 819734302656217104) (lf 11745222795) (lf 11745222795)) (node (lf 133053390700723) (lf 524340) (lf 133053390700723) (lf 133053390700723)) (node (lf 53332555735073) (lf 81372987424776) (lf 53332555735073) (lf 53332555735073)) (lf 141304224653533)) (node (node (lf 1677910023) (lf 83569326587928) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026781) (lf 14630469696) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196226605860028456) (lf 97866467393556) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3457297)) (node (node (lf 121506572181645) (lf 10469507100) (lf 121506572181645) (lf 121506572181645)) (node (lf 1712265) (lf 122610311200831) (lf 1712265) (lf 1712265)) (node (lf 16040943823) (lf 15570108476) (lf 16040943823) (lf 16040943823)) (lf 3293511))))) (node (node (node (node (node (lf 90119) (lf 3342667) (lf 90119) (lf 90119)) (node (lf 990878240020267148) (lf 1080949679992602652) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979607051) (lf 12818907144) (lf 58829979607051) (lf 58829979607051)) (node (lf 8855513644349823500462) (lf 114362363281476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 92918464454789) (lf 3408255) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384489) (lf 100067101294636) (lf 1384489) (lf 1384489)) (node (lf 12618104422856248672326) (lf 14966931530) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16712130803)) (node (node (lf 7600842263877932630150) (lf 9664200720) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3557187605) (lf 131948912050228) (lf 3557187605) (lf 3557187605)) (node (lf 12987084341976450596896) (lf 9002677715489687502856) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 1153060609606910172)) (node (node (lf 5838921751) (lf 100065759117336) (lf 5838921751) (lf 5838921751)) (node (lf 33539064438813) (lf 113255335444544) (lf 33539064438813) (lf 33539064438813)) (node (lf 136904835915945) (lf 120956211920916) (lf 136904835915945) (lf 136904835915945)) (lf 3277077))) (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (node (lf 1564823) (lf 9298275991627431346204) (lf 1564823) (lf 1564823)) (node (lf 114912858300559) (lf 1004400583371014164) (lf 114912858300559) (lf 114912858300559)) (node (lf 1085498367919587536) (lf 134153975529546) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9597722763) (lf 1597504) (lf 9597722763) (lf 9597722763)) (node (lf 102815948431499) (lf 136350985551916) (lf 102815948431499) (lf 102815948431499)) (node (lf 67626206978123) (lf 1004418177570586674) (lf 67626206978123) (lf 67626206978123)) (lf 13872528070710259515496)) (node (node (lf 936836693155233932) (lf 927820693713305616) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 100617327796375) (lf 138546787287092) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 7748434226463977652232) (lf 1990851) (lf 1990851)) (lf 2056415)) (node (node (lf 84122774184073) (lf 131951596797976) (lf 84122774184073) (lf 84122774184073)) (node (lf 516155) (lf 13825114190) (lf 516155) (lf 516155)) (node (lf 7449960523) (lf 9002956945263654748180) (lf 7449960523) (lf 7449960523)) (lf 3326247))) (node (node (node (lf 1613957) (lf 3342691) (lf 1613957) (lf 1613957)) (node (lf 10805813401) (lf 6863008542915004121128) (lf 10805813401) (lf 10805813401)) (node (lf 131955422773392) (lf 1004411579695415334) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880243) (lf 936846584397135922) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997285959254020) (lf 6715317483540607893520) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906218155) (lf 11677466670) (lf 15906218155) (lf 15906218155)) (node (lf 1810525) (lf 1099000917779185732) (lf 1810525) (lf 1810525)) (lf 8255135803)) (node (node (lf 14161191059) (lf 85772107743256) (lf 14161191059) (lf 14161191059)) (node (lf 4362510377) (lf 12214501430) (lf 4362510377) (lf 4362510377)) (node (lf 16443547845) (lf 93467883945996) (lf 16443547845) (lf 16443547845)) (lf 8657969249)) (node (node (lf 10537361547) (lf 774704901304713244) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 131956025983066) (lf 1613893) (lf 1613893)) (node (lf 13429734148749317144620) (lf 114360618450986) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3326259))) (node (node (node (lf 13355901063) (lf 3539313) (lf 13355901063) (lf 13355901063)) (node (lf 56628540203047) (lf 138549740404776) (lf 56628540203047) (lf 56628540203047)) (node (lf 8929206034056095482002) (lf 945860936517435434) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434528969722038816768052) (lf 7453376426261984362564) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140973575) (lf 819734300642934800) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664227982) (lf 12214255668) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138553297944732) (lf 1062972121699680338) (lf 138553297944732) (lf 138553297944732)) (lf 68727329235005)) (node (node (lf 83418980840616371454885892) (lf 783709902341521432) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 67624059232299) (lf 113262180548666) (lf 67624059232299) (lf 67624059232299)) (node (lf 16577781959) (lf 9002893890470824935436) (lf 16577781959) (lf 16577781959)) (lf 3178761)) (node (node (lf 51131384569869) (lf 1134992876326256668) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 1117010363385823316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 115460666966066) (lf 1957999) (lf 1957999)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 188431) (lf 10469670940) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 1004411577682149384) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722695761) (lf 129755526299716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 92919001391241) (lf 83567178965016) (lf 92919001391241) (lf 92919001391241)) (node (lf 7046766601) (lf 11543248940) (lf 7046766601) (lf 7046766601)) (node (lf 16577650899) (lf 14966997074) (lf 16577650899) (lf 16577650899)) (lf 16577880279)) (node (node (lf 44531361882121) (lf 981863889644290064) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 688180) (lf 64324987412501) (lf 64324987412501)) (node (lf 942183) (lf 9002776794681489833992) (lf 942183) (lf 942183)) (lf 1007735)) (node (node (lf 12282159251) (lf 837753097870065688) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977629) (lf 119852807913536) (lf 35738221977629) (lf 35738221977629)) (node (lf 132506789388457) (lf 7674647256766074994708) (lf 132506789388457) (lf 132506789388457)) (lf 3522841))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627507527822) (lf 9150359772062875484200) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092566125297806) (lf 1004413777510744084) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 129756331606096) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 14362001443) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064430763) (lf 837765192095268910) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 121510733439131) (lf 122608700391484) (lf 121510733439131) (lf 121510733439131)) (lf 141303956283625)) (node (node (lf 1543675923) (lf 9150512881256066826256) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161174) (lf 138546787385396) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7852597349) (lf 9002893888271801679880) (lf 7852597349) (lf 7852597349)) (lf 2023615)) (node (node (lf 10805780629) (lf 981868287690965016) (lf 10805780629) (lf 10805780629)) (node (lf 1564855) (lf 131955220676686) (lf 1564855) (lf 1564855)) (node (lf 15906726091) (lf 11140562982) (lf 15906726091) (lf 15906726091)) (lf 3309867))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 319523) (lf 9150404808059149271080) (lf 319523) (lf 319523)) (node (lf 63228026200147) (lf 1004423674323501094) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 9002947954557074407474) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321394720901) (lf 702640713149677584) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 981880382318706734) (lf 1433647) (lf 1433647)) (node (lf 68725718605909) (lf 1004423676470984774) (lf 68725718605909) (lf 68725718605909)) (lf 16980598971)) (node (node (lf 14161240211) (lf 756688303771942936) (lf 14161240211) (lf 14161240211)) (node (lf 8120606761) (lf 138550679928886) (lf 8120606761) (lf 8120606761)) (node (lf 7449944167) (lf 107761535320076) (lf 7449944167) (lf 7449944167)) (lf 17249050865)) (node (node (lf 14698111123) (lf 9297933718055750565916) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 16912449632) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091627) (lf 129753781469226) (lf 139104396091627) (lf 139104396091627)) (lf 3178809))) (node (node (node (lf 13745036271623) (lf 3309941) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617059377319) (lf 9150666016837537234984) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135158341) (lf 1062972119015325738) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 9002956971651933814852) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301723147) (lf 79170474770448) (lf 5301723147) (lf 5301723147)) (node (lf 92487031301390908245950482) (lf 1116992771199516724) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794719) (lf 1062977068226936936) (lf 794719) (lf 794719)) (lf 114852675792889672121417788)) (node (node (lf 702645114753925252) (lf 837753097467363352) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 855786745484361882) (lf 136351925076026) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1908841) (lf 9002947933666353479692) (lf 1908841) (lf 1908841)) (lf 3293449)) (node (node (lf 85837127663781805736280076) (lf 9150404801462079504412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14027382921) (lf 1135043453861691476) (lf 14027382921) (lf 14027382921)) (node (lf 7584210991) (lf 134152364916786) (lf 7584210991) (lf 7584210991)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 1597573) (lf 1597573)) (node (lf 1319055) (lf 131951865233436) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 1099000913752653832) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188991568) (lf 115462009143366) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 6198790635083801870468) (lf 85766403686428) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127554691580040) (lf 1116987273641459756) (lf 127554691580040) (lf 127554691580040)) (node (lf 2040023) (lf 15571083368) (lf 2040023) (lf 2040023)) (lf 16577650871)) (node (node (lf 10035389081661512712200) (lf 1134986279256588304) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64325524299797) (lf 16643981364) (lf 64325524299797) (lf 64325524299797)) (node (lf 876579) (lf 108860778528776) (lf 876579) (lf 876579)) (lf 115457138689183988937637950)) (node (node (lf 14429905047) (lf 83568521379864) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 117654187327552) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712081641) (lf 8117450179329202356244) (lf 16712081641) (lf 16712081641)) (lf 3440927))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 4362346525) (lf 9150368779262130241576) (lf 4362346525) (lf 4362346525)) (node (lf 62128917192783) (lf 1062972117538930708) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896947) (lf 129756465823826) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 1080977167783411747) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 1080959575597154350) (lf 1417261) (lf 1417261)) (node (lf 120410684874907) (lf 134155384815676) (lf 120410684874907) (lf 120410684874907)) (lf 1153058410315284712)) (node (node (lf 3422740499) (lf 8855401004873196158992) (lf 3422740499) (lf 3422740499)) (node (lf 3691421721) (lf 8855274924974350483510) (lf 3691421721) (lf 3691421721)) (node (lf 7852564549) (lf 9002947931467330224136) (lf 7852564549) (lf 7852564549)) (lf 9445859000902036996286)) (node (node (lf 1269787) (lf 9150566928849641881624) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 786516) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 120957419880486) (lf 16846250187) (lf 16846250187)) (lf 3440943))) (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (node (lf 15369347241) (lf 92364614402088) (lf 15369347241) (lf 15369347241)) (node (lf 102158438020455122562727954) (lf 12819185706) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867109) (lf 990900775847247932) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6346382602072256233604) (lf 9150341744470226436112) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142328850567594819598) (lf 1135002771931004974) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332555767837) (lf 1004418179181199434) (lf 53332555767837) (lf 53332555767837)) (lf 16846250171)) (node (node (lf 29139004497941) (lf 756688305919426584) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120705049) (lf 9298276005921082507318) (lf 8120705049) (lf 8120705049)) (node (lf 7449927751) (lf 120955675049996) (lf 7449927751) (lf 7449927751)) (lf 3187075)) (node (node (lf 1286173) (lf 819740897712701468) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511682) (lf 963883575726997582) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507057823917) (lf 9002920928561263624234) (lf 132507057823917) (lf 132507057823917)) (lf 3359035))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875314855) (lf 819749693805723692) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995510293) (lf 1564732) (lf 51132995510293) (lf 51132995510293)) (node (lf 136355885498596) (lf 9003056050843736145988) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9731956871) (lf 6863008529720864587792) (lf 9731956871) (lf 9731956871)) (node (lf 133602945163411) (lf 102260219002932) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827035) (lf 630578718649188360) (lf 1827035) (lf 1827035)) (lf 139105067180253)) (node (node (lf 85771907383428) (lf 83568521281560) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 13825065024) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282160193960349040680) (lf 9003074034455920082956) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293453)) (node (node (lf 88521223348365) (lf 8855274910680699322396) (lf 88521223348365) (lf 88521223348365)) (node (lf 1908933) (lf 122606687084582) (lf 1908933) (lf 1908933)) (node (lf 16175194343) (lf 13959299132) (lf 16175194343) (lf 16175194343)) (lf 3162439)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 1269903) (lf 981870486714220572) (lf 1269903) (lf 1269903)) (node (lf 100949364644900102929465358) (lf 1099000914021089292) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057856721) (lf 134153707094086) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5033271307) (lf 138546787024931) (lf 5033271307) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 117659287601196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16644751512) (lf 16376389748) (lf 16644751512) (lf 16644751512)) (lf 8121147497)) (node (node (lf 114909770817677) (lf 9664462864) (lf 114909770817677) (lf 114909770817677)) (node (lf 3691307031) (lf 1080977167783411764) (lf 3691307031) (lf 3691307031)) (node (lf 1990885) (lf 120955406614536) (lf 1990885) (lf 1990885)) (lf 2105567)) (node (node (lf 2214797333) (lf 1134990677303099416) (lf 2214797333) (lf 2214797333)) (node (lf 68723570745373) (lf 138546787385408) (lf 68723570745373) (lf 68723570745373)) (node (lf 9150666052579048063144) (lf 8117504222524730900500) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162407))) (node (node (node (lf 1155205) (lf 3162467) (lf 1155205) (lf 1155205)) (node (lf 6509830169) (lf 92364614303784) (lf 6509830169) (lf 6509830169)) (node (lf 1513271052884099088) (lf 14966636582) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846332147) (lf 134155183489116) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740957921293) (lf 83572547584016) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723149) (lf 100067235512366) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191345281055680184474) (lf 1004418178778546244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8389615707)) (node (node (lf 5570453523) (lf 9298275985030361579536) (lf 5570453523) (lf 5570453523)) (node (lf 8120705079) (lf 1080963973643763766) (lf 8120705079) (lf 8120705079)) (node (lf 1908965) (lf 81373255860236) (lf 1908965) (lf 1908965)) (lf 8658067521)) (node (node (lf 6107144219) (lf 756690503600504860) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 14362083414) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 990883183661121574) (lf 1941613) (lf 1941613)) (lf 3162419))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 125355869667460) (lf 11274977320) (lf 125355869667460) (lf 125355869667460)) (node (lf 1089990970954113218) (lf 882810541734133802) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528305913909) (lf 990906273405468732) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 774704907278172292) (lf 774698307187736592) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384938639) (lf 1116988373153349678) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103053766813) (lf 1004418179583852624) (lf 139103053766813) (lf 139103053766813)) (lf 68727732019261)) (node (node (lf 83417800140907063963435012) (lf 774702703086764056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11511308769138040963096) (lf 102261024358458) (lf 11511308769138040963096) (lf 11511308769138040963096)) (node (lf 15638257863) (lf 936825693676208140) (lf 15638257863) (lf 15638257863)) (lf 3293443)) (node (node (lf 51129505521677) (lf 927827290380206108) (lf 51129505521677) (lf 51129505521677)) (node (lf 14430101703) (lf 981897974907617358) (lf 14430101703) (lf 14430101703)) (node (lf 1080994218402152620) (lf 11945869362) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3375425))) (node (node (node (lf 9731907719) (lf 3416479) (lf 9731907719) (lf 9731907719)) (node (lf 1035927981531660455) (lf 94563637559340) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12544308438262509764628) (lf 14966882372) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121147479) (lf 8560280157574954451026) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 9150404794865009737744) (lf 13892706443) (lf 13892706443)) (node (lf 133053122240658) (lf 5637668916) (lf 133053122240658) (lf 133053122240658)) (node (lf 12987084341976450695248) (lf 666607515668217864) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 139104664527069)) (node (node (lf 3691192343) (lf 1080947480969248792) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 786496) (lf 68723839311931) (lf 68723839311931)) (node (lf 136905372803303) (lf 9932603412) (lf 136905372803303) (lf 136905372803303)) (lf 3490065)) (node (node (lf 720662262378037388) (lf 927827290380304412) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1908873) (lf 1004379691844468744) (lf 1908873) (lf 1908873)) (node (lf 16040943791) (lf 15838576700) (lf 16040943791) (lf 16040943791)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p26144 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6341974f9b89de1d2c2814f999b0e37ec0f08d569d2b074474a4463878a118a7cbc3931f2b135c3634f8588e639aa363c2451f09070e0e186c7089612aa7c9c24b03693c46367837083d73c440f5450789de141a7c8c5f70bea14a2740c3af031a0caa67cc83510e721d44394cf789de08e426b8502930b261467b8953067e254267bc357068a29224c2c35906860d544c24cf399ee33e40f281e719e533e668281e119f133fe2b0859e99ef33fc67b81e31a551a0e2a586829ce736ac73984711d01293e1db803302ca1e2c1e644638c9a118a4acca4f12b13e3e0e380cd03fd3e363a785d90e053e2e61c8ce908e2331a7c4ce111b1a11c471c446382a2118a7c3ca1909ae2f327c2c4ef0e96140c78283b49f0700fc165825e86e70eb41b94f81842608740da4b418072017404b4a4f96820d4c19e8a4e968329641a08b40933b086c11481b4931b011c1e84959931a256419d899c9eff3dbc123821d04053df60a384649ef7006c04b4f7989f2127a7bbc05d05053dd627b84f908bd3dce2b485650e6d3dc6150837085df094c1774f6f848e06d27b6c3c5028e118a7b5c6cf06e53c063a78f009ed30f142314f678aa601442bc80791ecb213c3b7c82f0edd35be6b48d6b083235ba7b1c56104fd3d8607482d686eb0eb41ba4f5f875a1b3c1ba4f5d839208127adc5bb016e0aca7acc24901a6049a173c3b105cd3d5e2a48262930326047a74d479a8e353415d8d5a9eab14c42bc4f5385c63d4630185ff0a510f261db83c89e9f094404e829e8f530af43d44b098a620f32577c32f05092606762877292db3aac4b6898115ca0d5c5774981867a0d14584496d9d5626044b6833f12e13d36021816e879f00c41e74f4b875a18fc32183709e930944052829e879f14d41e747a98a6a16941db8251013a00c414f87a9079d1fce41787f29e8f152c02382609d5b15243394789905e1e223dac03f04b51eb61ac86668f4700fc131478b8fea1df63ee878a8d07011c12f41ed8ad63ab20dbc15d03d9060e21e82430e8e13bc2f783ab01d20d844188837110a218c3ca87b511061df44308f4505ae044c08a86130c2a0a642aa804f013a00a42d2852d053e1ebc3d6882f10e21d7c42187a3001e146413681830d06084438b81b70d720dd27a2c5ef075603a416a4f4389de1d1c21e85048e17034c066870b00c200927a0c3b70a6a0f2a79fc5330dca172a79ec12b0f053cee78c874d0e6d3ce61e084fb09f20f9a3dfc0a5053904ae43b87be824b04ac10b81249e6f010c1304f3581f6048a799c5290cda1772798c15108cd3cbe01683cb00ea3cb63b487ec9ac700b40148d629e5714fc12f4f29805a0f2a793c3c100c604141f34f25804a3acc17b832e9e4700fc12f4f21815a103a78fc1cb038e103a48cc43d086e246278ec8850f693c6e277850503d620cc3c8c87f0f213c6636586c90a513c5e07c812881c316cc30340dd81ba004c0704f15815a1042789c5b7081a1b442944f11841a044a787c6cd09be1c1a786c5ef0c2910be27d8105085d3c2e05684129e13137c3844f078a7216bc2ef4f058fca20e641d88389e0700f476780249e0317d439b4eff8c9a054417f42098c7a14a43448676840f081c10982089ddf146477785ca9dfb0c3c23d813302cd3bee1a9834116713be62ac805707b91da643c876889d3075c2744ef789421b6c2744ef58e9e1c02779c6e30b953bc628c8eef90a621dc41f4eed8b46171a775c5a5057a171a774c3cb0b963b9e3f7885790e2215a771c6e50cd11ea677187a89dcb1a5c0cb832e90032004771c8770fd53b8629b803308f60f3a76fc61d0c321cda76ec64b0db20c0276dc473026a059a76cc2390422140c3ca888510611e1e42e87868d5f1aa435787369daf085c10a82e70e560cc2769c5fb05cd1ad636684c082f314fc12e417382f200540b9462d8d5a1ad439b45cd87863b4a2e4c0650505142e2e6850b0b91189e313871d0c593b562d185ca9da716ec05b84109da314a4303863f0e6d3b3e0a18141045d3b362a28262885f18142174ecb87620b92745c4fb0c0a10ca385c1f103ee033411781411d151c2638487190e153a2e06c802503e207dc74547a789f610ba3b2c7650f4d3b263d287fd905e1ff2761cec30f513b1e43b88008fef152c13147578eae1fda402c3bf10093b1643b87a890071fe440147d58eca1f52013c54b077e009c1e8484b8af21d6e3ad884a8ff31d6c3fc4ec390ee214a39dc5cb0b8e1cec30a47a190f21e82402c54707a10b861d882e08ec31d84402479f90ee1e7a3e7c79f10ee1f3a760c7c31d7f21c43d64ebd8aaa15e275dc14702ed3ae608b8eb7906e3ad6431877c8bcb06440ca80248bc3179428e85e09d67064c0c780249d63062c0c480249d5f03a408a4ead80d20a0a1dac3a5076919ee0a282fe8ceb19ec28f86749d573aac756835106722612756ceab16820cdc4ce4eab86960ccc1a4898c9d530e045ad4ea7828a3a9632182fe9d47085410e82049d43071c0e584129d3f14bc35186629d3b1c8438f81f303f208ba74dce9b06260c147274e9b9c8e0c247304e99842e087c1024e978a460bd41424e958e421c6415383749d233a441828e939bfe183c6fe4e919bda183c6f54e8f8e421c7c746c0611d1701941174e8980820f42743c03d02ed3a1615f82bb1a8d) (q (ReplayFast.packedGroup 6 0x1d7c3d750698af2419e3ad87eca0cb1ca4383404180823e9a831c0371e4a0092830cfa30a05417e2ec86289faf09147eb505d8a3a149433b505b8a92097282cc25b04ba004c28e82b0a0af1ae41ba504b854e412a82ac0391d99414e1f18430a0a30a641ba504f848e08120f7c3b503de1e4e3c987e4a09b03ac0894ff58e4a3fd2825c2f3004941260e281c700491e6675a8798a08f07247af50378bde03a441888371e3a3ad44308f45206e044a822c71b0e461c1a821c77910b541067868f42a07f0a4c7e2503d8d1e1cda81dc5f3083d191e3238736a07317cc16a5037857a184a81ac04304c540ce3b0879aa06300c4063502f87fa0a5a816c3970e7e0ed2815c59b1f7140a60748112a04f136439e85049e1b20dc4308eb510623c7407485ef1e1a21d41468114a04b1c941ba50238b620aba810c2450e96141a80fc16d02d60092769c26f06620894769501d8fba211280dceb70a0d4066047824b200a405e11281b4a02b0a942de4087810e034409250139d660cc2808c6d90989403e2fd900d8b3618aa805c5d70a51402606880cb0049401e342818709154016047824b0241400e21e8fd6a00306341974fd58bda3f527ffc51f05fd3ff6074877e9ff700f406c477f876a1dfc0894ff78da63fda7fcc0f702513fde0e682f906ed3fd61508eca9fe7024c0924ff18b36189a7f7c0fb02513fb60c683309fd702447db4fe980ba0a027f3c56105013f962a2825c9fc7072c2614fcf843e048a30bcfcf0c25184630b870d0c213f867ed87e51072141a7efc74907691dfe3bf87e49fbb03e476542c3876a0b0c3d987e29fb71d2c1da4fd9807209827ebc74b076a3c142824fd581d6107a7e9c6cd0985219e3f388669fa300e47994fcf9f9a141a255c44b09553f3641c88649f9718147654fc98be60b5a7d1c86d10653dc67a18eb702293d863f9879a9ea7010c799c53f04c13cbe3b188309e530f9c2004f2580b2016c1174eb9887a3ae47a14f1b84222112789c5371f653c062fc86229dfb03ac08a4ef38bf218aa774c03904b53b662378d809daf11143134eaf82a219341804b098022006c0bb4183875a060a385c03d0e1526161d88fa292b30ebc792488d8a823cca445c4ef1db122261db8ee8910f0ec47a9488584723c6a43fc3b71e5d21f62998ef2838713c40e14879805a2c2243bc6cb1e0121d61d58f6090e30ec47b84863930a256241dc3b71e511efe2d487be905f086476b43c387863c4a406c0331df90bb612982ec85ab0eac16a429f84a20a7a14ec25105391fa61208eae8a0b13bc28243d787720f5a1eec3b907b909b6127826c84d7093c1354269849e09a216bc3ab05ad0b4e1d582d288130eec204432587520c9216cc3ab05b10bc612982f087970edc1e54455877a11521ecc3b907b10f6e1dc83da88b30ef422c441f89ea107a3cbc7e90f2d1f9e3f487e68f9b1fa43e647bd8fd21ef23c7c7e90f1d1e063f48780842320ec108479390761e4a3eec83b10191dfe41d877e801f1f7400747db8fba1f6a3bcc7dd0ef11dc63ee87708f8f1f743e3475f905e1d7a3bbc82f0eed205e417881690c3218c430480b90c6202a3dcc8630f711ece43187b2903b21d440e47c990ea1f22411c875104521b643f887c905721fc415481b90fe206a421c88510851d8e442876290532214414481f910a207a404c88510111f5e44287d690bb217443647d390ba1f4a416c8711059204643888108eeb21c43ba47d190f21f4241fc877107d1d5643b8754902721dc409471791121c5a441c88d0e2d211e4438716908b222c38b484391061c5a28cc8430a3121064208518907f20fc28c479d908e14623cdc8450a3108463cd82108f331e6410847978f3a08423cac79704211d8e3ca8210801f1d8c007475f8ebe003a3aec75d001d1d663ac800e8eab1d540074045808a0f421b5c3a706d512ae27884aa890f13cc243448989e61222245c4f30915108e27a8422884313d4210440b8776102a22bc3bd08ad140e277850289ff13bc27f450189de14027d3c3bf1f4d3e6e1228f9a9e230eb478846b589ee1ad25a0c29116813a261df8e88931b0efc4c64f6b875a3daa7bec3c51ef93d0e1218f429e9316a47a44f1f87863c7a790c3c31e413cc63268f309e170f0c7854ee1876e3b8278ac3c31e293be61dc8ef89da70ec476942e387620b8a219c4fb08653f1e1e18e88897b13dc25e43d1877e0f4220ac3c30829103e1e1840e881b0f0c206442d89f610b2215c4fb085510c627d8430865b0ebc1964331875e0cc222fc3c508bd0dde1d6837686e30eb41b8436f875a0dba233c3c508cd11861e28460892b13e424a432b875e0caa197c3af065d0f9e1e083e688230f0c20844138786104a232c3c508c9131627b84c4898313dc26044bf89ee12fa261c4f709853a861e18ea09f430f047d04f838a8a3e0a7bac3c51ee93f162a48f369dcb0ebc7724fc3808a20127e0c53b0ce53efe41a878d90ea1e32172c27d050615941724fbd80660f32412c83b10491f2e43a87ca9f7701841174fb98bf618927dbc24b02513ed60e481fe9f67199c7d8c3cd0fe621ba7d7c133149d3eb63c4886e9f5701847cf82809f5315a42b086b69f4f150c1e84fa58b9e17542944fa38e6e0b7c1174fa180d215ac1f34f9f820203f401243cd876e0f327cec3af0d1a) (ReplayFast.packedGroup 6 0x13e427b917ca32b1c9c38f8706a07303cc81c519380863d5a8c8d18b0a09463e398871f0c5546363a3843d1e86462e7e686148ebb1dd43ae5189828e119a8c3c5451e6d461627c84f722fd460e3208f74a30307fc271517f828e11828bec3c51e6145ee2a28fd8a2f3151481a517789ee13ec8bac5af08191bc639e86f0a2e71b640ea8374a2e31104218516fa0ce15da8b6c14b1ed13f3e1098fcea2d7015c135512b813e44aa8b4c45500120f72778cef11dc5459e22484c7097a45962518bb4a2c716c42ef51618b5e10428afc5bb0825457604f80c4a2b70ef409e809b0ea9456627081cb09d5455e27084eb22ab072c26251538b463b8e30785c689d31b6c2744edb8aa601441ed486f862e3b8c0f0886f0f123b6a8a8c5a5057a3d3a8a7c6cf0e0545362aa908ea297154c2bc509f8d2e427a8a4c2a703a20dba8a3c03d228b05dc00f80dea28712b47be5141871619a289fc01f01b507be11b81eea27704fc31d8456a26b150433c511780160bc23e3c5a50b951e7617887c70f391f66178812b0fb143f629a803311113cf628e911698cf0eb41d78ae315ca0df44eb4c5f826600cc0b28f3d05dd1d963b287f498b7143c1774267a266327489c913322760ebc1d682fd0a4a0ec417d801f056a308c317812d0b7e44d487587290e421c0c1338c5f18ce43f462d4267862a169413386e518ed099e61e824f075e0ec455c8b0b15e22284133833f107e21a433250fd88f600cc1d683170dca3b8c57d8b0b10de0df487e5133875a0ebc899513ba276326289ec2c521c544ee86f8c18a2730eb41d79086a26f06845275135a26a14dc63e5135875a0ebc64e91338c860bf2898c015003e0362897c47119193b8e23986331dc544b6351866690fb169443e512b8946102a887c5530c1e15da001c3630005200e2a985768f5f200c20447778f5e1ddc86d4c6d8c823da261ecc3d075e0ec48878c6ca253149415a510f85263d8a677cf2d0799320601683cd1e5a01da636d10118da30f23fec7fd0f3531b664a8c6d22520ebc1d88c7d190209f40248c07051e33ba870c28f005a1fd43f687710eb601e41a28f5499df00b41d783cb14aa292c3fa833d0ee201e2640d129180e43e46408c7d005a31b464a82870796154c01683af0fea1fb43b8875b223a3d540cc869912d9330e3fa83ca995314842f14c6da256330c29a8cef195231b465ac2c721c132a6895910f1952446465a512b8a6231f288cc305223144a614890b4a24f14842ee5125827e1d52338c5410ce214942ee512386762d42890c5410dfe19c288fc4ad08bd3ebe23d8faea23b014403c511b8d462c5a88cc3ad075e0d8c5798ae3067e0cf458b849d12dd445e2928672a22b004400d8174a2270144888c1a100f1443e1d683af07620bf417d852300360a12886c0ab0569442e04e80c4a2131fac1e551078fe60f2a882c1990d32127a881c5bb016e0ad2880c54b131943fe2d2883ea1fb1e240b350fb969a0cf41a28b82a1f30ebc1d890f78ad601a414250f58032036229ec53d008943ce05285a9081543c604f80c6a1df151c74450ed8c8219c2875c3ad075e43a60a8864d0605439e2d785dc8007000c002829f1d820bc2872c7bd1105257e1d683b1131e259c14d895ea1c70eb41d890cea1c30eb41d890228f5b18d409990e105de1f14095878910d21eb40b250e186820d0c7d6c1651f5a199a86fc54505961e8a86ec37d15f5436e04e80c6a1b306c486a50d78a6a222286ac6b3052d434e29d8676a1a307f474349d993b627641bf89e6a19f02ac15650cd8aa6432e02883dca193154c7aa50c7891a3db2862c63b027e1152861c14702e943062a3803b80760f4285fc6350ccd42f651f833b15fd42ee3208f7ca1731c8439786b6a16f00e42a48260a16b0ebc1d890b380ba09f2858c3a70d82210a857c7490eff09043bf445d88ba1252856c24504862422855c7510b321892323c64b0c8d1bbe36086eea0eb00947cf9074a1533b2c17382a504e614a2853c0f32075420e38d872b0c49409e26586bf0e7a08e4813839d21054296027802d00f23cb41e450a383aa1b6426050858e7a4212850c0f501ee0092747c71d1d1e0b9a826c24308724132781c0ab1e05427e0cb8494a0a707140ff414b829e052c1174fdb935613644a34bf1840a3d740e382b297c70eb40e4822e97b7040c2fc9052927b07241ba492f97b610e449a47e38fc62fc449e843917c51f8e3f1843d08762f823f1c93b086e24ba3d9c605020a10c23d8d06907951c361228fda85830a6c1bd82c10f621ecc78e87e305aa1c341da509ba136248a84ec1c91ed5426e5e6843d17a123fe19988fea133190c33b5041846a10f43a384d72081425e75b8112a12b040413c82e68f331e6408950938486406c08a4f2f89de06047978506a1231504339508f809e09b283fc60520fd42361f58432a1171c8c76e832ea113063c195480b901620da843c14505f5421628190839f461bb2840cf9f05cd41fe08282e6a0fb006c0b7480f8f2e203a83dc71b0e3a41ca83cc5ef04ca21d23c6c78d0f2941de29883caa0eb0a8c765507184de0b8c170872b20e140ce210841f0aa640cc205507384de0b9c838c22506610dae0e0836a8e771dcc3bb883f10b217ac39d8551108541be1508fcb820a3f2a836c0c50ef21fd2835c29f009e))) (q (q (ReplayFast.packedGroup 6 0x1fac3fa87f11d8a1de442e80c722f20b1c62c8f490706450201dc3d50076326c8d18c9e87ab309401d8c9707aa14b46438c9f2326010c15b8453080a0f2c63f43d580760f542118c8688a7152c1e844238b46108c3bc885b1e7e31e2211c09f09ee031c0eb84e2880b168c04f83bf89ee1fd43f78779077d0f5615f8c78877f215c06384e90b9509ae01b8f7b02e9077e2aa804f051a09aa077c9331272112c49b405599a23e8462940538b620aca01dcc9707aa014c61a8c2f007630e461a8c2b0176086c111820100aa30e461a8c2b08ea13dc5da4055827211d42978031079a1fc442e87eb0eae0eec5fa84f909da13dc25184a718660f147988c2704a618d4077869b0d4220fc2d38405108a20940ef8487091201541ed41df89f213ec5ee84cd143904e627c84fb0aaa154c6108fa1185903be31a86630dce30a201dcc97007630cc25183f5186202ec116821b09ee13ec1f483f9185a300409191ac80770efc04f83bb09f213dc7988c271eea118412985230a3e04b400d803b1e720fd46008c2d186200a420c80510eb21fe476d405387aa02ec116821b09ee13ec6498053230a03bc1fa83e907f2048c09c8cdf199a304c20c810f124e24b4264892a82730f54649805301de0fd409c846b19c602ec116821b07d20fe46698123182e1064087892882730f546498053234e03be64b8cdd02721a8c07741398e3e1cb435b40ef99ba461466b846b017608b427c821b09f60fd424f8bed19aa06c4091892e80a7324c1ea8c970e4e1c7c8c28c7f076e14c4018805301de335c66e84690c660f343f58139107e094463284a90e02336c37188b2827313e427d85550aa631247d08cc881df325c2989185191e00c4234912b10020f32029c053230a323a029c5150a1a324c1ea8c7f0062325c29884f909da13ec23483cd0fd61fd44098779119a2fec66e8053182203bc22b800b001204e409e91b70be2108c6248fa108a6077c241810b051e3202241c80f083d077e01881df021a030a229c4350801108e3f5879f051a43848a640ef97f600c42988469079a1fb43ad87eb0f3e1d5c28684f909da13ec36284a501de3b6c6648fa11892013c146914d04d642942bc8c810aee1a042f7817f0d42042c0868f1a81df2fec23484ed176e17c425286c5006214c423483cd0fe221743fa87790fd6204c3ab85150996198c34d86a11086211441887dd01de108c2298485143d03be10580ef0f1a141a229c7dd042213f420f405387aa233466e8bfb192631fc0188c970a6211a41e687f110ba1fac40987570a2e145428683b709da2a7c36284a507e6332402985f1143e114c241848501e22edc26586630d4221141fe821109fa335250fc5150a1a45a23c6c031099a287a029c3f3199206c40368bfb09da13ec1eb83db090a014c1fe8cd5175a268427e878d03492a7e018853108d20f343fa87790fd6204c27b84fb08ae002c0968bab036200dc27b83fd19aa05bc5e281d7143f10e406148cd87aa168c2d488cd19e212a463849b7887203ac84948cd87aa324c63f84690a2a00c464b8531079a128c3f6875b0a1a1c7c39684f7119a3ecc2bc8a1f0d6e13dc1a689b6943f12745f548cd8d46325a457c4f909f615542a98c451f4232e2456c4f909f631547d08cd2910313e427b91888e7704243048446895315141639034889f13e427d85550aa6313c7d08cce87ab325c4668fc31976287c6608031192e14c48c18ce5013e0eec27c84f709f6113c5d98bb5174e22b41e6845108a610143f58755107e01241ea91c2889f47240188c970a62460c672809f0e621c7c27c888119d62a7c254844b089e2efc457873b0c4a2f0239dc5a317fa0eec27684fb0c12183c3a38ce109fe111c41888370212218439d915c953f168c298840b14233b1c8844881a30633948e48a9f0ca202ec10d822309ee16fc550888117922c441028cb3073a284a440c4f90436088c254844b177e2f0c39e86eb110220e467b820514212a868c18ce5045a086c27b84fb0bb22ea42258bc517562a845e34ba9845a13e410d84fb177e2ea45e08aa1886e33841fe8121088d2a7e27c84f71542112c54f4a1f9976027c8b385310062287c1e587f50ef2471c06391c9856e464a8e3c4f709a2471a50fc0bb143d459e8c180bb0e4e086c11184f7197e128c8b38bc509ae08145094cc38062031c3bc8cc299b33f343094cbba30602ec66b8cd9197611a450fc21b044613dc5da8bb7099a081450748cda30602ec116821b044613dc61a8c2f040230cc25191c9143e11a461590c118020fd46188123021e23328e4cc2f186a460c61984a30e4e459c27b91c789ae2f128e2c4a32275470e2a68f39199d470632191bf828a0c028dec549237700e413151b989ee13ec79051b789ee13ec5d55181a1de086c11184f71f8646028dac0570ab20f6a8d9c5231e7124a627c84f709f624a4225892a80bf017c79c51b18e4e1c7c27b870309c132a628d8ca8a35f14dc52751ad821e106449551a38dfe468a8d5c543008946a610d822309ee46028d3c72722cd21f615e887c88cf13e427b84fb081e103400f852508cd46961669192a34713dc27051a189ee13ec05b85bb0829467e3218300a33b13dc27d840f081a004c28e83d0a33710dc4d349b389f626c44d68437136503c607780f10ea946662a487a2a32f) (ReplayFast.packedGroup 6 0xf1462283f92306129a1e2c4f909ee0f147988c4109fa13a42b7853109da460c7ba8c550c5e0c3c7d99105149d13f627c84f7026a04cc626917d188113b6019803a89d313b42b7851109fa13a2289c51f04c113a60aa822909f21cb427b8513188a13a465f451382aa08a427c872d09ee11ec7c58c5509d30f147988f75094e0cbc29184e889fb14442768455230632fc6268531006604e40aa84fd18251446276845508e211b42398c45198e330409c85110a5a468c6624511981a00ac0aa84fd933a3de414781a10d323d9a276c98d0a3e3dd42a384ed0a8646c2276c4ed19da11cc67244ed88f211b467444a98056444a253c71f09f21cb44ce86b7093d122e34c8f7888ab13e427d8c831f4230fa0cfc14502ed03c623883cc80ab15bc2a685550aa603c4254805f007615542a980f1095201546238139033e22b209cc291216d03c62b7803b00da05544ce81a10aa6155424588ad051e129c457802d02721424288851309ee13ec8c18f7908aa1a642388135079a26c44d689af0fd61fd43f680f10efa1dc43ad816100f215f40df84cd009a1d1c44544a78aa6155424588ad0a8e2632245c0550ade0c5401d419f862e32c20cdc199093d04e627c84fb17f23e845fb40c18fde215c2e140558aaa154c28480c1232e04e4254819b033e05540d0899d08aa122c457897707d20152245c13508e244da22ac4f909f631347d08ccc833f15bc01d419b8ade00ec38f872d0ade1adc09c84f902aa267424f41398182129c09c83f9115e465c2a983f3199a146427e813517f21544284850f0a22144c27683cd149e1fac3fa819f0336204c3be845708aa059c24581bf104e1e5c07884fb163514662a9855508e211cc45790c1115913f601983f9115d03062aa8553094e04e427e8c4704521cb4197854d018213a61488f76818315542a984a7027212a40d084e909fa1c7c396856f1ef21adc4bb80558aa6460c666855509521cc4116871f043615bc23888af008e0fd48778fa71996307409180550c46030227ec5550a12153427c84f709f63e8479c83f31882300c1f4801b026606844578a4f08e2118462644e984521cb419785530aaa15344ce83f3188e02547bb44a989f213ec6078fa11805129e2b7802782aa009a252c5250a3e178a243c0ab056112163b887fe88cf11a48b2403b984a009e01d802703fa13dc2714027804e306a1eac2431d710efe0d88f78853b094429690fe80771c9c38f803b0e0e00ec14e8c9b19261ba463c43a7828a3ffc81a429d984a00ec0138c97053a0adc27b84fb1836326c64982c50a5a31e462c83a71e42321a1d3c5a51daa02944298ec51d8e3d242058363094631d48cb8c8e853b40d428e851f1102324c27b84fb081a13dc643829d191d00ee013803a853b128c5e440ef827e18ec3ce403ba1be306a013c02722ee00ec61240c18c1e043c077403b992e0f54013919d053a46148d0803b01820e9c1df8c68874f46843198467077e31c2060d1850e4e088c65f86330c76331c6518375238100ee8c2852d234213dc27d83a718c222bc65f8251013a0af42d283bd00763bc43b98853197a0ff427084e3181a1b6c0eb80290b8a1cec06043a78a5a468401883bf074e1a647bc819903620f2c60287f50d460a3c3b88c71223a01e42a4867718c601248d94467817646921dfc0310a5a0f2c2d282bd013a00c41df43a78a5a02ec1d391a518e1114e8338f54874f461463483b708de0f3c3f8885d0cc61b9462e429da33a325c29691a1053a0e9c6358c61076e46146348469079e1fc43f6885d0eb6119c319845288cf468464b8c7108ce3f141438f5488a71b8c331444fa0ce0f2a1d3d19d18fe325c8ce9185074e119c2d282bd0a5a0edc018844f08a618bc2428ce908d218ec3d48cad06c246fa242c549232a19e2233d1a1192e1cd4398822d04521cb427b84fb0a9a15542a988ad0a92465433c85250c86105400c8f39188e3b2c577445380620edc2d282bd04a2146441f8eef0eea1fac86d84db079d113e1288043192e13dc27d844f19da15248ca86790c5e149428c84150eea007c86d81d702ed0e9e2d282510a5a0e9c1db8485089e339423786331ec20f3a1d3c5a5057a09442968cbf115e114c660429da33a325c29691a10d3246141d3829d18c232fc4578cc1198e094415e85a508a70ef437186331ddd0a768d08403053a31621d3d1950ce90a7601882bd090e119c2d282bd013a00c429684ed09ee13ec444845307961b8436e867d0fd61fd43f78ec50ef2215c8a8829d21b6442c77185c7074e134c26c80e90c162f7c80e903a88cf119c6764487857a00c48c2848519ca18cc2294485876e11d443e8ee7079d119e2d286990a5a222422986db0c5e3ab2229c5a504a214b41db83cb0fd61fbc41f88570ae2171a202c0291ecd0f560138c9707aa14c48ce8cc487ab325c0138c3708ce339c8d08c6f00aa02ec27b84fb081a168428e919d198a00c41ea87eb079a11bc8d28cf087ab09441ea82b72069015627c84fb0aaa154c02a43d5877a3b1441f8f4f0c7618cc1b08cab238233c201dc5a51d8a20fc8a8863b0c660d8465191c1198d009e01d8027006231fa077c4f909ee03ba01dc3d51936309401d82b722f100ee61291ab007631fc8c28c970a5e1012211c419236910166438c8f013e18cc23783cd18f2)) (q (ReplayFast.packedGroup 6 0x33062da82b0997b100424c83e699773dcc1424cb98ab6159414b4cb383e2037a658c4451fe132be4a5815d12f9328e2d98f1498e3007c0b84aa181f6024c5504c6f89962c42635c5c1163131a637f85e298cb090c21c850698c745cc2714c6187fe049262ec5230a4a181a62cc349162d314e392871d0e0929e6791825f007204924e4c9c9138e0df453c49c9871e0de44e44c51865e0cb40c98280989f3b9424f4c4d844a04a2625c3eb092906de0de8383036d121e2da84868ddb42c4360838b10f61bb2624c5ab0bbd13f630084fc988f135c0ac85011f7e06924e5c39d13953116138806a988300f40b84c3f84de0a5a61dc7250e3a1c0a61bc2db052d20be137882e88b7116c2714c358c8219da617c1cb08c930b6083822e984f02440924a6d8cbe196c5364c21815e0ac25eacbd50cbe2c6260ec15b02b2274260ac661162d28fe32d8659147d304683086ee981f137c7f1475d8eba031a605c7430a0d1bc683086f097f702445fd4187830e1222604c73d09aa140a602c44b0911151e12485468eb31da43ac4c03898612f40e78f6898031d1c2834bff8e8e13fa5fec4971f412fee07d84431f6d2fe60a6822e97ef07540e6846497eb065c1984beb8e4a1c743834be78ab245aa58fcfa11e4e0b82479cb1f11e610e45964bdf91f20ce44754bdd815a036a5edc5c117090dde0ea837697af01a41404bc79e5a01f25e1c04f143902ae07e80aa95131d9c03b487d97862a241998a968ecb1d9443e4bc386720d2c5424bc181321042055c0ab05c12ece2aa857682df3b3c0b74bab844a04825d4c605088d2a862218128953f09bc7f64a1d805a287250fcf611dc1287603b89af9e5a20ea4d6ccf90a0d267616d8606931b02ac06d495995522a2c1bf8a8e9273084c10f8120926f0dd449e81d101bd24ce12481fe925b109478a492ba2de0f2a494c5a321ad096e021825a924f092409048cd838a054a077c3bd01dd22d629891369167460c8b647ad862a1eb2457cf51215122b611f8f2e8a4f149c4ac48898a5e44b226ec46909b903c601980f090df14cc437488184823ff22f8c55b0be113b612184ec90fb14c47de48798a6a3b52416c52d22a5209e0808e8e904b090481448158486400a2e2c1930b89203e146914c8d1f17e48b8445d8d1e1172400c23720590f3e1db83ce8ffb0edc43c47bf84a21efa3fcc2951fa11a0601c86808f5311045ed4041808231423cec213043e049a3c6c53110751cee52e843914c11cd625684128dc33b3c0bb46dd89923e6a362c037036205d2350c55b0aba1cda34dc53f052d1086282880b08411a0614a8f2a8cfb072c2604663843a085410045fd8b6610522f8c5ab0a7214a2031c063045d171613a83308b4f092407b822e8ae3191c180454789f603ec11743c1878215ac78c44dd8946471426e882d1029150e2a1854715fe055c4cb454782ba05644b84543928a276c0ad8a008a330de41be89e28a2316ec05b84df082513f62fe852889db03a421e90971e85122e075843b0bda108222bc0b50966104a228c0ab0565101e2f6918c878b33748d08c70866b18d41774167893a19da0b0c56f00760554274816121820fd44ce918f02ce30242b781a10075059e4d98c8a82c315bc01d84e902ce05848c1804108aa32fc09a8139181a00ac0d091130eda1e1c0b28311195d059e0b08c7f050e3d1a0b0c161066a0f141478531008215bc01d84e9006604d40b343c5866a058429880410ade00ec2748033026a0f140b3c3cd0fea1df409c8c0b17fe0c440b343c5805a115429884e919de444a0b3c1e102cd0cd68c18c8e82c3058422a8531008215bc01d84e900660f343fa8771007e152409c826121be0a1c8898c1482c301040b0828f027230220b0c4550a6215bc01d84e900660f343fa87ed0ee21d6c8878c8b22260ff460440418ade00ec2038c5502c218bc0208699053b152433b404189fa0104622853109d2115414e8a4f02c215bc27683cd0fda1d6c1e28c4d09f213dc864833517ce11445f5433584521cb41988335093a262214ec4e908aa0104622856f09da14c41e687ed0eb608a439681990a223de434c90c906620d04574416189d211540208c450ade13b429883cd0fda1d6c27e82290e5a058452781991ef21a648648331050e42f4574416189d20104622856f09da14c41e687eb102613f41e28c4d08ae1fd43be84f70a2205840eb848b053a1394627451189d211540208c450ade13b429883cd0fda1d6c0cc8f790d320d34864429d8db613a40208c450ade13b429883cd0fd6204c27e83c5189a115c2038c550fde215c2458c4f053a1bfc6248c4318a60e6476a448b89d213345db440789d20104622856f09da14c41e687f110ba0f1462684fd0c66101c52786670332122a203c31718850a7622a83b900aa46848bb8c3b053a314a020c3c5189a13f4274815508aa13dc27d851121820fd46018c4b005646746248419080e2f6429684a318a6313c02091a8880f01441dc805509f213dc27d8419116a2f5c5ec8edb08a21ffc3fc800f080e2102288c3c5189a13a422a83b900aa13ec62a852f0c660fd4625919d1892106445a83f91806144476d85a10ff91446015845500a20f1462686330a5e13f427483b900aa13dc27d88b51db62f643ff87f9001e210404c8407082a31221e2c1550ade) (ReplayFast.packedGroup 6 0x47c62c385930a512a2e8f88aa906fe2a2a8f8c39506f62dc2741c5350a6214dc74151ef8a4214742cf4bf9875e063c5fc91ed8d1a0cba8f5d04903fd47a67c88624a3cf00bc0f080c6918708f412088c2a227444c69f81e51a9947965078bbd09b22eda177c555063a0a2c2bc88490f3e04ac136800905dd41b60218f2a905741b441d46f18e7a1bc2410c82b1041180e1d886030e6d478e12480d3040947867c8862a839f074c0e751c1806a47028efc6b10ea547760ab8b22a3b718fc320867c89e7075436a846309e5428e27590a2977f0754279c6d906e513be27984ef177e13bc24c849723b326945e683511625475e1a28b48a3ab08540ff51d38b2e18aa0e7c1cf00493cd61248f34a0230f8430084308dab075480846d18da21b5429451d18bf21e9a8e7c0fb0861473605a841298e3004c63851cb8e9e1c0a8e4c48d095a1cd4292845ea38b14842ef4889862a22228e1c14502e947060568024a36f029c05687a683833b14051829f03821d528d9c63b05dd46c62d1840aa1c3155402787eb21c21e7c84747f7808e1fda8d6c7470a093fa67ec851b1fd146a621e843b1639469e336866f09f946961d7868d0e6d402e2e8900aa34716c42f1515f816e457a8d0c68b0d6d44fe00a913e9d1b3a34142519d8c8e0bf260ac6591829465632486450e6d46465de8b0f0cb62eea8c7c0fd1d9546262b08282902320443f751718c7e18f439b516d8a9219e28b5c6bf099e1baa1dac241072a0ed27e4c0f31f9145a634486870a513c862e98f20a1cb1d447d286870cda1ada85ec2c720e129c62c28a7080fb1d1c03e4a718b223c62389c741087a01f441a883710e6218435387130c2901f6121843d0a0d01ee03e800100f529b62b387368cc329b43304a6b82da05ac1d88f9f045e071c80f4661962e29ac3308a70988b02046224ea984820ed227ac4f5075617cc87282d69ce306340da4e6d9ce211b47364a919c0e38ac23b8d82951b2a447548a7f06f22a32754c38d06f62bda548ca911d522bfa6c3d0bd1c1638fc23d8d86a2cf11dc70450af887642ba8b2ce351c1a11c46c451539c1638cc2388d86a29b1c9438c8624a2831c9438c85830c4944de2c0858d1e312476366891c8b1f3a4c6fb458b8b1615fc78c45838b06163c78c416982c2325a0b1c5990ea218aa002c169000a058a896c74704724642724c135026639224dec37f137944ae8ac893309d5444e0f181e71afd29464df8a5b07162942512c37f1449280e26b84c9140521be017886e933b16d44ce502d83fa40b267bc74319ed303e3668c0e97eb1a5c5fa4bd78ad62f5a496c5b3125911760c8845c890713d42414fdf86a62a3a696cfdf222634b45c1511386760d545a64d2d86862ce21accd2d06b2444c5c1435986aa0d644ca511386a626a2887c03921e944261ff8626a20b2a6c5518437154943fe2d9840c939327245475003972228042668b8e9f6301746834f8996f20e4c507466b8a6e00cc23d8fb10cd53b668018ed91f1143d62a2825ea17b42f46c684751b0142f623c84771c213366222812497ff1d1c66c8bfea15303e409050978aca09fa7f0c7471fc1424e2da82cc948f291c1be89baa10b2974531499d8aca2672525c95514aa0cf45254fdf94ca295419f8a4a94bb298421b8a5c90cf3f7c4338612a0cf11d47894d3b9d623e4a696c95514ca0d5c52a4a4f826a11c45274d078aca0a02681ce4508f6362a680cd2d1a02340c2378d069a5b34b423d84711a7534b669784731a5941863078d22a077125424f502d807a05c280ec7eb1d8e102a801cf8908e611ec70441ef86fa07ba660c74723210b6e16d8cc0978f20ec0168bc69fff00cc23d8f129b6701440278db29dc7193477140ef84a20d8c0774fbd9b820af46ff4e8585723a146e749459f7a2512667c4cd176907be0de81ee928b25146674387870e2d626d1cda308de365a7fecd590d463572309c7490c253b6676c8d849f9b2ffc7e686108c2f1d1c30b4fe199b214027e8c2450e963f827dfc215044a048a7dec945047a08dc4a54b75828e193a513c2a1127927e6513837f072e27e2513ca2706fa2dd27ddc095052d33ae39987310b6a0ad467580af045d3ece32c84d521093e2e1c28b589eef245c1ce88ea9ec33abc84f4f4f80ae09b279cc383070a282a67bc74519ed3cc607580e915b93cbe62e86070ced3cb62d585dc9e4f2c2c19c8b4296bb1afc5ae4c0b8486302a790c5db0a513c5643686ea9de31ccc3988cdd1f760a12620d13118813b8e0a8846497bf0d2c19f8aac95830ccc56048ff91fe2f7c48a48ff91fe0d2c19f88e691ff23fc58b4eb9887a2e02756c83918c923464688391072e2312468c8d1071e23d21f1c3e300d53a3e00890f499f303cc16c4cf78e722e7a608c4d9182133be2a085dc99db0a441984ceb8166336a0b8c14702e133962b183e699c303dc0354cdd80ca32ea4a2c245047208fc4a24cdb8b6a0ad266bc4d11731335612480d302412eae10a8baa99a703dc0c9806a8c0f146c3034b619746281c1c58b6099a3171429349fb86f20e3c1c889fa989b08546264ccf933208cc5024ccd859a0dcc15a479397022dfc21b8b768c0f147430341e98f2607a265dc7330e4a1cc438e8cba999716cc2084cc98c863ab2663c0a9014e08ba39dc73b11a933160088013020d)))) (q (q (ReplayFast.packedGroup 6 0x333e93c84d7199d49e650984c9141d49de292851f0bbd1156027805108a9471e50a91c7176d417e3a7905e830f1a140c35275a1320514753920502e921a631a85330dca169433488691d8a04ac88b420b862a06841054c6f98de2c4a939c5f908824032938c77321b5058e2fc844102c5474e3a891d29d5b20e403e406b9d5a1eea033c229045a01aa031c06700c516462c885850a5149be05b85bb056149b61bd8fd0a4d7091c7c081fea4d3040c0125267848e08740ff92658192033c758526381aa03342f24f6b8c822fdc7b54f71887a090c7b852598c1e37da000c0010012059290dc6cd0e0533e62f98cf8996702a46594ec98afa1892536c6bf0996210c41888b08afb1cac38e86b68af705ac92c45098afa14242bd45638ac629b20e1cec917cd00860e18020802f005c90d4a25802e2892093c017024d488600b92209e43005c790457f802e15fa840c0172101483600b920ca3e3005c8f851c1802e4702368c0170da147a600b91e8839f005c0e751eb802e47aa8f0c01723c1450600b9140a093005c8244583802e160a538c01714e1162e00b858aa1cb005c8725169802e45a2535c01714d5404e00b9012a34f005c8d35137802e44da805c017201534ee00b8d3aa097005c82544fd802e13f22f8c0170be141d600b9074a143005c85048af802e22ba80fc017203d3c0e00b8f029ea3005c7a85063802e418a804c01720113eae00b8faa9f4b005c7d24f91802e3e42443c017110d1c2e00b870a9e77005c79d488d802e2232104c01704113c6600b8f189da3005c7684eb3802e3aca758c0171d61179600b85e4804b005c0124529802e14a28c7c5cd241243fc8c752618e4a18aa91fc221247d1bbe39f86ee982308e4608401d84720072901cc3d2405438614490e0988b040462248c3848a230a7f4c2911fd13e7e00b8f9e98231cf46084c478466311a668c69119a122ce32088b28a4f1a442934f3986f23ce2778c5651de10f8e08183e2963f3f2c58f525f9bf211a46f8525d8e7a141a92dc5730c29219e6f283631b8d20861208866838720840e15259802e092c0b6901f214203240915257802e023c69d51078a6e00b418e8559220e1e923d6c0330a6e1eb292ac6ab0d621cda929c1fd015a3fea060c50d0181494630d862122e1493e591843d11dd493621e88dca4971a242b65249842e087c10151138722286a7ccc02d21ad357e8898f9883c7357c72f81e31b25490611c8237046a2442511c4c5097e1b34275489d913a0e441c78a22913b2c9c1cb89e0912714dc1e6465787fa229a0dbc7511f71008e84584bc80431a14920401d89ae06da00bc89d0cae008c00e8021002e127444952478ea2166435b48a78b3a0a5a44ec8a706922272921c3970d8d287e346833091631cf42814841805a26ba32bc65711391af635e86bb1081195e92188b08ca7195c3298a1ea48b0ff47b74fa39caa11bc7314f9b8e461c12377c6ef1f463e6a7d9c6c1048a3eca3acc75900f1490e1a588a6a483112c0c351918492034c8544f05848646421dac73d076a3c14632479d926624e41fe879c9e2b3c5441948678bda219a760c63b1d8148fe11187369e931a3419647c1863a46cc3e087a10ab13b0609f836305e23b047a450dd83920dba1d4c3a9074a0d6a4fdd0dd13f5060e0c1843d1e1948f62a98452a47714d441d4f4f8a6a0af42e38ee7107526be4d780788ab315647a752398d6e48de3918702a46b090c0894f5999aa0ff47ac52338486185a226c5ed0c2d06160c2844d091148c61218115245f3ad441b807ca45b087410a82029cff39fc2388da89d170414745457f8a36148c2bf91e888bf192422f522b848e2f8a86ec39713b127ee4ec89fb21b948a626d8a149f670dfc7d944b58e6e12d491348118dfa1bdc39b443f902210fa913d19508c91bbe1bf86ee8b5716ac2d68736985b331c61651278a36449a5b9c54116c3190433c4a259ea214a42d88eca824f4124124822f024e032475949f796c228944fb839716e528961be8a24a44b0de45b6521fa0fe332c2e682e29317262c90f833d066e2c1a911c64108c94886336866f0a51267e4cf8385131d487e4bf833313352d961ce8b6493172bb44c58349167d487601883caa4371d448f040538b62014a906c5252419486601983caa42f03ec07a8410a42b033463852138e361cac315511786c6445c14f405380a60abc05782e688a303e417342c98b620b2422845c9831a1722177c63506120bba742ce851a8d114e229878c8eef1ddc8a852119c8a483e6ae82bd1ba148361528886a417152412f5209a2be3f2c20744b3896607cc271520785063d8c0308ecaa40b1a347f64ec38576172c7618f489ec33d8477249f18a3a149433c494f929e025404888d2929f22ec049894e93b327644fd8f3913e1480e0b49170a07b13e481e52018a3e1772433c43b10cd3eb62a085de841718cc09a8fac822f42741b986d30cf10446088820b022d47fe1d4817f0f2d466e4d289a1a336268240dc50308fe206c41950af81d642ba8fec683080147ee28d85230cf147e62f7918b8e8e01f421e918aa3231d1c03e843d206d28fe51f8a4497ab464460a8bd4a3ef3b8c84f4893912600924d4d1f718b226a28fbc34b06ae25ca8d9c13f23653ec63958fb1066147d62d78412a3e7265459c833715f9) (q (ReplayFast.packedGroup 6 0x482a3c5c47b101a1e2c4494755803e05d239bc4a70e6307c402f472d806e05ba393c7270e5a369c23a8d948e5b11a42358d9a8e4f368c6d5471f8d9e1c12385c0b300bd1b86208840f0b6e13021dfc11f077d018e02f904902dd009e01380628ac7009c2b146af804e4942352c02724a91a86013919c82df009c0b74667804e30b22d5c0270b5512d601384b48ca7009c9134647804e48aa316c0271021049e01381268c47009c3164603804e180a2e1c02717f115c601385708b4f009c53544fb804e331a27cc027232913de013917089d3009c74644d9804e4692253c0270dc1115601385a68813009c3504407804e191a1e2c02717c50efe0138f028297009c0a543a9804e418a146c0271e49097e0138984845f009c43b422d804e3dca114c0270e15077e0138f3a8337009c3574169804e3b7a078c0271da103b60138ece80cf009c39b405f804e08ba02ac1cb09be413a020c52f01da199a01dc50d0811009e013822d0075009e1168041192e0a2c01391b922ee100c0788c290066325c83b87ef10ae14c40b4805519e2307c1e2860f1dd5015664b84e9185200cc64b90770fe2217435188890c66009c8bb80f1185200cc64b90770fda1d6c298805500ce15d47ff860f0c6a339a013cc870336009c01c87310e3e03c421a8623185200cc64b90770fde215c3f6875b0a6201540208287076e13ec64d860f105a168c2e18575056e097c28d854900be327c6418653083222da0cdcc290066325c83b87f50ef201041438027190e3e0c8878c1b056e027c8f38c78808330a40198041045a41dc64b4041845a077c0cd87ed0eb61fac0958c29192e0154298857701e2325c3078699004e019c26c8c9304520a4464d8c9f00821bfc8c18cc9191e4a0c63a422989f6297407841df8fda1d6c614822d192e01547aa419b845a1fb43ad8c29192e01543518f5481e330a4013806707fa066c34c80f119be460c8c2919719c608a461840f183361a6401383ff192e01541fe8c2903be338c0b4828b1eaa213c01d87f301e1077e0cd8699004e0ffc61480670c663ffc01d419b9852009c1ff8c970a620ff427c83bf1862066c0ef424f9762248c21c8bcc845b0ffc0134229994e3ffa10dc10f10fd077e0338a4f19be460c8cb8ce3182e32920ddc63b05e1058628f859e81db212c435402784521cb4076802700864a1c29f826106620584033822d09f612741fd859b1f6e06ea0b0c0ed004e14fc021826109f2167424f40ed80ce13641168229043613ec0da824f0ade14fc7bc83fb0b2e1674130803f024603b45918b1b11de101c59240ed81da058494284f909ee093c29f821b045206d47bc859d04c20054230859707f60fdc68081df034211bc615416189f213dc127853f043608a40da8f790b3a098400a84610b2e0fec1fb80ed02c2077a127c0ed094d077e6748c33197e304c66f81a108f626ca076c0ed192e019c116822904361cb427d8f750d661c9c7e2832f0b360fec09481bb91fe322c8d4917c82c3019c27c84f712ee25ec225897881db086c114856f004e06d401d895312a2460c0769101197d03b60b0828d0ade00ec0d08455005601e43b3879f101e0c743b6878704ca019c26c8c9309f213dc09a815f01da075c29684e50dfe32ac946849e81db04d41de81a102c20a3422a802b049e015403384d900f21d9c3b687710f3e1d543c387d310a2203c0ef80ed02be0ea42bc831f067e06ec352888b133125462b7803b004e254c26c89511925254e10d8229036a058402a918309f200cc2988c3918260a2c2388953093d30e6019821b045206d402a84f908aa0a3424f86991eaa213c3b791109853440463f4c25858a1ed260bc5371f5d303629186768ecb1d942ac49538d3241a41e640f18a6203c24a8d1811819088e008907c80cf019c944822318ea1c9c612831118f11c9e29f8043207e49d2111c30518f1019e9448c3904ca31544a8895306120c4c021872d04520cc43fc87270446019c6504953a51225440218c550e5a08a461c826506621fe43938223196e0c146568067828a421c1ba82a7004a0fc403349518e5a08a461c826506624a243fc821b036a310c6148c17250a0a244a8833312a530a618a83131851310e10d822925121fe40da872d187209941988c4298ab1cb41148c3904ca0cc4944853f0ff2086c0bc9035036a310e2ce8eaa98734a2461c8315062630a49438c4298734a2462a9287251e30e2944c03b062a0c449448169196d4a2601d831525124a3e1888cb6a51300ec18383110a9209949448ca1251b1524396822906621cc439382230c8645b417f82fd002a0dd4131826105524884945c29707e6492a944c6770c8632827d7c30f1f5d4a169428c38a50f14fc1498f36a50b068460b5283863a46ca940c337167949fe087882aa2fb13ec4794ce789f213dc655917d19cd49f633485151e7d448e1aa9122a4f743843c651c788722e1a7bac22904361acc7bc83ff0369329e31786330c6a3dd46534bc9906e3ad491a44d9a38e131c10d82230e4e1c7c26c870721be0812509c33d169126a64d48b83132a0d4457e44d989ee134e2658bc5179e133c5db44cb899613542648bc889972ef42658bb4899b13345e78bc509a62852266c4cd1436132c50944cd899a13645e44c6f98de2c6293cc4a308da2ed28e3c4f7238e) (ReplayFast.packedGroup 6 0x2de2884d17b22110be60e682f89df72edc5d3843912350d0e8918b3b06862e4a4facefb13e93ce667b873d17493b5e759832e9da3407c66f4cb1996239be737834b234a2992737ca55069e2e0a658ca3d234a2bf2289c513237d11162368ed11cdd108e2228ed708460344658858d04c13b5e79c8ed6888b111479c910902493ce679c84230bae32c42228fd90249460e5ca839d14012f367b684c4969b0d445c94a5386960d244da4a5194a22b9c5fc8afc94a3284c5a683331705284e1a58339167116665e68b1306962dfa203c5990bb2101a47ec8fd1426269217cc2f906e929360a6805e92af29344ab49f5932a0cec4c3498986a60cec4c449e98ea21ada4e2ca09068627a24dfcdaf051637f24dec9bf137914664e28519160a0e0c5af45198a320e3c57c49c5940a14644fa49bf94a20e5c1be8a52937b27144de89be86e71c2490d84e285f30aa417c83729e730b2c2114b659e722d9283ec2c51e9645b281ecf9120f93e9626a8b849f0b08fc4ca4ecf81660ad2739ce731d9e3e1439346538296194a50dd1e509aa135c50d49cf8e7a3c5428244238846273a2c1c58300cd331e2ea874f1f4a3c6481e457f8b3215fc203922b2305101e3a78cc7080d15fe3a7862b244e189a203d0830afe101c1179220a457099461e874f0baa173c6158cb6a44f17dc872521d9f22019a905c4a5002d460e82a82969d7b1d3c1328c3d23052a6675e806694f31d442bf44238b36108a4e3ca81138e29ea4e7c44514f1272e4e789cb153129e63138a0b0126108e2118a79145925462e4824b10fe254414051e78e9e1c1a84bc5fb212d47861a791a5152d103e05a840ea39721fc14051b98192033c0124a79850e11148dc858d14f146e622282871dae151453c51a5868e0d5458b49c7872e271a8cec6cf2395273e1c8838f139d465e34b849e896312c4270427f84ca09fc116cc3d0459108e15b8cb1084615142228a78a32b08141038037209102e610e80b91d65279e1cd89db072a279a6dbc37b072627ca36cc6d91f2513d607984f494af36dc7158dcb1c46029470c444f8a62113c2ba40178ea2484c00b85410d6d293652b833d1499333e5bc8fd1176d2f166678bc5176e134450a41ef8e8a07ba7dec4010ac632f21f2c69307c93e4e7b484c48847111421186269d0b488438149c3807a129a4ddc9c313760cfc4df46d784b63e4a2d4d0c10d6d082e015820a88471b5c15b8cb120ed02962d480a508321ebc2114d479d0a3ef46a3518580223f9a66ccee512d932c666c90df19612a2e71d86a31c7d0e2615b8a8b16b20e245c2518384ee45f28c0cd59057e3902505d0df024926161cf898487370e341cc839b141545f62e785d51e323c0a8bbc74f0baa47828b8c5310a5a383a87dc6430e9e47a266cc09319b126ce4d990faa2df1a5419751118d2a4002887c47b235d41f62de852898c3086411381b48daf111463046d38dae1b4c2c84ff980fe3fe283bc53f1e45307660e894102ba258a834c0ad0865418e29f9034a04b06a47bc50178b56177a659c03d19653ede7d486b70d1a0a121bbc6d906ed3ebe3a786248d5f150435786789ef313ec06f4f7589f23da27b9cb050cb62e72764c7511d9108ae10c822b02413cee38c92609e4b0ab415780130a3a098a64fc0431d76327a781c69500cd3bae200849719c913663a684d89dbf17ec1d8875122d2019a76ec067045a1a541414ed188ee1c9a767c72708f639ca47ecb0525022662460c90b11820cf447e4ec38b5a1b4c2944ebda07a1a4c2944b3d967a2e72473c8eb11760cf447343e587ca15b2755c43916ed133e2678b989737132426a8b9a9d1b08fc45e4e53a44215f2728c03f131936ae0a58f68936726cc6d3c3451671368e2a291628d2b1a5434885289b37073c261449389263e822dbc5b700cd014e02982e29b2b16c42944d91923223c2678c1531f3d33a62a285e299cf0864115812899c702bc0834cdf848e07fa663c7210e66189265fc5e30d9214a265bd1690d6d32b60d481af00bd32ae4808389122d0bbe351852f05dd18b62d5862d0bc5329e1fd8124994b02d48b04ca18e9e44dc38144078afa42aa194c265187a101c19485ab0a51327e51184e29937394472a8d9124f2394a64bc74d0e0510fe29a843f1075324e39187190d6d323e0fd81f500bd322e9278b24990f12347d04c839f96111a634c54118d130ae2ea874f0d5e1bcc6154c7f8aa624aa0d6c1ad0fd90be617c852898f3144463ac433088d315627b852898870fc4215492b8a6224aa61cc53122de4872619c49707cd30c61168284985b13ec06d4c2b845a14a2614c5410bc5307e824805e983705140124c138dc61ba470048cb9196304c45d815d1171304e0ac815b1189232e46088ef02ae232a4c0c98122152cf619c8b3c94ef21f453b8a7b17f30cfc58b4be38bca12525d8c1cf098118a638d872b0c5112e625c923e94d716947614a5d8da2130a0e8c1d11113073401241ad8eb614220d3c03d034e06b427d888901b207c414649b3867a0d5c5a6498587262c2a091d0a1024525ee10b901692f30ebc0c6805e92a71d442cc8fb883a7007c0e98edd0989254612580f900bd22de15581d1204a3b2a444c4fb007a407c06c487f80ca018402f4877858a4662435c02d24fd20b614784a8902314bc75e480d8072))) (q (q (ReplayFast.packedGroup 6 0x1c0a314c59b0c512cf659e833306962d4a960cd4d1bee043c6894629a43e05e46968fed0d2215748058628a57f1a547f652bd81aa033495dceb11edd4ad65c18a1315f91c2e057870a936b29f4553834b151d082e351852f0415265e4da8997069625da25ac48f0969487e95a921f0ea24aec7a4868d0d6e190c95e92bf002e0fac91352bfa43e4ad495d8f490ea21a3435b86430a9247a295ec2970ea21a3482d86b6a5774ad414b89f4a573109c02f4f158bea17dc7294b4f970a2d3c19e89aa950f2a3c19e8a8691631cf478a88b0a56f2efc27052b58b2e487a959ce011bfe1b8c6fd52b1848622c2834c0a720d1487e90f829706b14abe69f810f1b05487e2cd83589ff702dc90f4f7783fa3fea0e1c1c3236923464688f7711914ab62cd9076a5571c8c80952a98162104a953cee7079502e611280b89957081c54dd1930e11103e7af9173081d24166558395120923765518a9b08722372482c91706f624124acc38912b103061e580c1125528d62808eb7246a41340748a34a54b03540669012a54713ec06c527f9e9227d27e0c4f71f81492e01f8f32a40f283c05f891a98eb0fb463a51f7851e46028f0d1a523c229ea218c43102063f9a8eacfd7151d471e3078508a3071a5419851138846037280bc561240d3e2e34a832c9e47383c6f882bf1a9d3c0e2a48f2297b72f6c5c04e7d8bde185a4fcc0f9184127de0a68374937b13f42154957937a27dc4fc857312ad2dc67c58b8496c70de41c88b7092af255c5b1838b1749227644e918315fd09ee3468f5104f527e64de89f70ae627e273dc90708762dda6b2c90b238e2e42226c4e3088910de21b844c93ab17bc2f689d49a8339f46ec8e7b1d82393213dc27b03bd28260ae815b128d0e761ce8afd13ba0e5c58c439d94122e141ce89fc94130e3c889472d8e5a35940f28d4092af27e4504472d83ce07846cb414b8df21bcc781411d8c0a339204bc21d23a901fe2178fa080b30ffc02c405b839e131202cc3f900b601fc1ac8059012e047485b90b8823b046408e872c812f0d6402d80590232047403f9017216e402485c85c302963b644ab405d8c1e362a02dc05d00b200d404b805b0f170d6450f89f485cb31f46118c9d0f1631ca02ec35900b200d402e80970232047480b90090b860b1417251cfa3ee127a62ec30118ba15c2884cd7f1c020c3c6ef50178f6a0162396c0ed23721cb2739c5e507e61252526c14914992f0680b85e08e4f35fc6f88e010f16377a23cc0ed02e91116739872708f21112446c6f3045a223213dc27b24950d1e1a38bc09b0b16cc20646539b0211a46c244b98972194a7bdc3971fa12f064b9835315f901661fe8058824f16cc209405987f20162062c74d0d6d016601c8f3306b23f642a4857d0a3a0164716917b22e23ba415b8f7b0212354c7038031024e0fcc1e591cf0fea1de45e080c49ef7016470383591ef600e47ec8b41012e147c2a4849700b63da47188a1f1c5211bc4ab405987fe01625e5c6430cf1016602c8bcb1fb215241ac857d07e6473a5e5d109179501661f9927f06b200e47ec80970a9201642be8430a4ff44245d64347869a0d1c4ca45b78cf2317427b45b38b6616da8d4c51d242d2ebe4698a43087a29025d6cbaf1759332e8d48d868787332c1e151a9895a3b627d8c4ad08c1364693f8033006234fa4c0c5a513012ebe48c892108722eba586cb0d162a10dc58948f391e646a46c8426b84923ed2093c3ff06b21a648bd910907f20fcc4fa83af1f622f2c7168d531c0e38548b8803107961fb43ad90c905164a8c6da803704d605cc02e8fe901f2049a951c3f922120fcc85b92a29f6310b421587b3044a3ec2951c3590afa10ac5e58e071c62360c18a847b161d33be4f88cee98b30d5c62c52a18cde077a94fc42d08561ecc10b822519d54a7645f89a7087a269294dc3af0d1a16aa94ccb1511da10f458950a793fe429c4e952978bb632da94ac74d196d4a4e3a687049e070ebc7814d9f9cbe35b40f08d9ea43f487c9465291977e457a947c5cd05990f0e1e180669b5b137c10347ad9b5a38347218d890f5a37aa894c36d22520c0a93cc2a524f13f7e4b08fdf145936c67e58f5b1d1536b61458dad1b6235e43d68dbc9797466c3c9835321092eb648f8bad08762f2a926caa5249a2a8a946d15f177e440a944c72b0e4a193c27e49899c0235fc23d8df082c3148c0b0495792ae262459d8341132d292e35586b10b5633ba4fac9f514954a165db891b087a2ee2941c15121d20a9c0125281843207fa50bca171bed49fe6a7802f1b01471653188d5087a298250bcd531b0607848e24a0d942e283421b8a14a02f150437c9016a38b381c6f28e310f16360a85ac4eb1b0d42ce28d91c485cb42d402e90b301f20b9293cc27b0a51498634a9012a40314949004f7b802a3dea92acbd70ad62c7a884c3fd22110efe08d83be841711cc1054869861a21a22d3c2470b4d272e6358a7c87370e6c4e5478b80661e2a3d6c47b0f59483628e920c8a27010c2894e51858a394245bc0fd116d3f5621d8fd4988b062c6225251811a0214012422d84ca08b2415c02d10553d3e2d28f4e822f072408b41c184a207023bbc2bd0eed493e4838eab16fd48ae5e78b7f06fe2daa913c5d720163e442b64c1196322bd45898c1113b9448e5c18b850cb2) (ReplayFast.packedGroup 6 0x49dc2f085bf0a8a098c3fb85df1e32005416185af1ed23e4c2264317812a49dc2f0897b1f02151413185df1892458c00a85af1ebe4234180831694870bfc17e814d1ebd0b0e4f08a7f11de2c9457f9207046a1d241c982c2945f02fc53e42dd85ba3082433d0df10cd26ee5218b0e804329f472b8a2f00422c5c574833f24da2b8a4aed1bf0cf606343234867811645e4433489d92ba0d5c53d486783ae022c93b85e11b5a151413187f722c60054823872788ca0c0476c8a8d0e4d204635188108d23148c3488c5088d7425413c872b202508164338df681170814900889d056e16fc2a282cb058e17748738f2d0b5a24f44d4808b093205ac8df8f6922aa138474c8e5b211a2eb46e3846a8453099461e8228933f0ec44dd44a389462c5a4bbcb1915fa0dfc57a42058bb6227410282cb058e25dc6c7808b0932010c880899e92ef25dc102408b848e2d447c790530116020c012497786b242f44b64205913a176c2e9897721364a6416582c7208e26a46c78b51230e08148888a129b1f02548bd4c5d8e364a9a4bbd101113a0b1c82382cb0bb6174c2df8d8f04aa39744bb8095093249ac02a82052222317472bca43145d25de82385db0ba6395c58b849f12ee3b642468e619ec225b272ec89d1b1e095416390470596176c2e98e5d012a49ac0b581a9040a3a6c22383fb24d20a5c1328c3d1f4632b46298ea1211939764108e5782ea05140a0916f12d9363e8bd918716a20d6262ecb1715d228bc47f802104860cfc72b420582d605b412391bf210e33441d781c7040a25e437e80ff18b9234e12188ea862f1e9c18b489d913a15141638f4722f6461c6c788210b7e2c4c94c88d3162d363e7e58e5d088e10046c7849906b1397667f8161110d30461449106946745cc8e68f5e91a7234c5fb835514662c1a44ecc11113a05cc4104e5b9e5a439c84687a6913b0b1c24c8c1114a220841d791ab035e2c2412b8255094e3aec0bb821f003e0514293900122220dbc39185d30b5e27645e684eb113a2f147324e599d860dd2608cc11128a294485e92990b7e4b1a608c2c714a2095c12a8c1109322c3c1e88d871db213ac23185d32221304612a82570b7e05dc0a2814322220dbc2e98c109caf2ab473e8aec933f267c7e58b751f424a1c20042f985fe0be417e4dd38086129a6dfc277066120864108d8d06223802410c313062a35fa251d21f06ae258a235ce5f1cc2396472e846b09462082631ce7b1701029672b8e5b1ba602946df4b01927a318a18bcbad062d2b962178bd724a9079674a802483c707940f1402195e62c0c572802116014b3668f810f1aad29768bf81cb14b9470626a881a9d8309c483a4dc78f4e2eb47188de51c4238a46e3830d1d813fde6f78e391ba23b047134ceb99d610ca0e7c1cf147d227644e8bd51c01350e93491c10859024e049809100b127ae4f589fd067a251a0f3c8871fee364a0f2c1e503ce350a965c0111e65391e3888fe097ef2fdc5874d939f3e0b8218bc3171b2639841878e46a593135471f52c79eba2c4a5e4cf210c8218f481d44ff979213fa7aecb151cfa2aca767c2051eba3b3a8b3ce091c2211ac705407f80fe10027e6cfcb22be3a2a5ffd15308da459a519cbff1f9a17bc56a857314654956216842b0206341a52ecf6d22fe148c52e4e4f891a118a6d0d0f70801363e92a92c6862f36846c783171c9d3686185830d1b414b1e4438523163d4af644e89d906e211124e2d241138933c69608cf0a11b42342234cf1856e35346fe8d131b8237c404e853110552fa6170821f044a33c25ecca251263087c10b81fe90432f644988b8f10422fa25bac2e3110e0b8439587251f3e05145ba4c839f3e3b2a5b2c0b122c1267e7e5899f0496111a4cfd0a91905264e4cf83790722264a4ecd2bd13b227ec5b24eb99d72241a422c5ef108910a62148400a4d303fc9344c11a57a3042962cafd13fa0e0c5ac4f9b8e363e6a961c22d1e414ae622b92b89f4707e40f9805e8eab004c3aa4e6ba24e439c51f497792ee39a61ab8afe9a73480424b8f6c8c97192c49e4d3396fe13245be445f8d9a117a27cc4f91ed9343669c8d291a5634347608d329bab392c6ea8e6b1d8239a2732cfa31cc9290e58884c9162525c61238a4292df25bc4c1837f12e10dc68b98ee306e12fde58984d713b90dc61b8836f0c922fda919c49d162d2ebe2b98610899f133c5cf4a43840e3d748df48d3975e290c52088d3146217bc91952bd963227741c58af4a54f1c8c395872f153147362d791cca3c3422c8aa4a29a3c228a28e7d1cf1dc948a680f8f6ea43f2ac456a835112cd409e0fd81f50ccd2ed695385c6941f283c5878bbd176a409c5db4db7a09232b251fc6d1098918a690f849d0c5119863308a3f162d2d4695e926a93df27bc517834b06662d424d7c02d009e26ba59dc2970f69299e7938ba493df28bc59d8339172526ee0b5816d03e63e7c656433b867626ea1c3cdb7070e27f24e2c243119118a6314829719610cee4e28355067627ba4e0ca5514c2299c4e08a5f072e3e52780c91f017e2852743c4411e012cf650d9229179d2bae0538cac8c530fec3144ae9967a2c5c582833f15d524ee8988e8691e323c4488834b127526b63a189ad0e861a9a517cb1715fe0cfc5744a2b815e32b2514ca2b145e0d2c5144b539e32)) (q (ReplayFast.packedGroup 6 0x2bb6741852d0a6639da53fc0b50821295e1328c3d1ce23e0427444bb8976104a507cbd5141d293628d8c0c9497335c5024a3598ba1252519c6431485285e7418a171cee14cc73a4a178a5a14bc73c4a138e424192265c5330b963b9c770439b8736132a4f3c33306962d524e3cbf915d9261601f80de8997132c4e34957862a446a469c39313c5230e8048baa91131ca43814863875a31dc4ab8c948167017c52680b28c3b4024090433b91860cea11dc8c30c3a08ec4884153844a054c93447a9a26e4532357cd1f1c7a382c6ab8f4f1b951a5601f82608d232d8c5b8461d91860cec4cc45d1848628d22ccc6ff01151616137907e899726144f344bf96f210367d28b7e8677090c74643258dc212fa13cc47508d238e2083cd15021e353a053c0a7020d08c604285e082970edc1dc8e6681ff3b5c391805a814b127402c4085814a021407f85410296174c37986f904f242f4528414b81fe02942a085d30de61be40428279029608c46964279a44245a430141e3807a05d20a5c0a501fe176404285d30a82218c33b86431f16440413c814a810b021424e80ff014a021411881e3012a1be42ec85410ca216fc16382cb220219dc7a583250ade0fec52588ff256a284c960837916dd0c967a5829710ce099421a92030bce23fc2cc92b504863f447ae8617244908c637c86f30ba6150488892bf0c864b0a0f1c0a501fe1bfc1658fc5040e357c19d40b9845a0a12042c0a5064a0b2c07f86f90de6174c2ec86ff0a8216fc206859d244245a411688a70172195c0428a170bce469c5d681e302e6465411884bd9316185c47e41e3840e078c4f5440d814a0c9407f85d30a82103453f8293097902e612a82cb058e174c2a0869519da0cb405c818f1466467a206c32501fe02942068fe90a82174c33b84bd8c863e2c4b6440d8df21bcc2e98541052e099461e82090cee019c3218c4f0de61be414b822d21ee33745e44325814a174c2ec80ff0a8209840088f47029701642a08359244216144fa814b234e111c77542f7893a19d2052c0ff014a33ba0bfc17f0649029607f80a50b36165c30e86191f820ec41d78f63022f0ffc31440a58ba203fc2a0869116e619d489a91fb04121d4424e863f0c8649cc76f80a51f8605cc3aa86af022e49442088085011a0ff41f982b505ee073c14284e114ae132c47e40a581fe15042e88675226a18fc76f86910ea249cc321849d04122dcc32882c70596440412a8f4b0d5e02141fe83f31fd20cb444484bd0f52103426689d9014a397a444c5bf098e13ac8f5823111fa2d3c45886f10d820e1457a46af8cea1d449398497052e09947d08c3d0d5e1002348c5d101fe150433a91350ea2127431f864300b23b7c348827f0c511ea60428207245a4124066815324a116464698b0481ff164407f85d90115175e1b79149111112f62608bb1097a02d43d48410889b3b94888849e85ef3acc19782f7201609dc91340ffa20203fc59985d71fb22d046788b5109d60b1c95e844c99e303fc8c3432982d608a207fd10116822ccc2cd8095065203fc5a882c7059613ac95e8cf081ff02542cd84010932484c0d48255052e43e47d080690ad60b1c7e5900b10ce2bbc29382f701fe36dc0bb432996822ccc30d8621012a166c2e885d70b220a5c528911104ee0ca25a0c59106b22ccc2cd859104aa0b1c165910116820a4424f8bf512d92d0659985910b7e18a45a092131e7610042b5900b1ada13ac69c8cf09adb24f424f848d0c9e470c10384c71ad92d061f5849f1cc245cc8e7896c9667164404549c99c6611bc71f46ad96262c3c26a8b188b2327243568d9f0ba616442ce83f707f62ccc317869910424a646c18e071ffe38c2599c5db1e6d1ab659986ad093a0b1c88082cb040e34e42264b33a30e2ccc24e84970b3a15f464986ad13921d540b992011eda19f48fa8255058e0b2c0ba8e99028a1e9c5d68e9b16812cce24e81730eaa16742be8c930d5a27241658e9916651ab64e486ac9adb3b644108d6d164527262eb85d10b2e45a44f446ad89c245646d089c90a7239ac89386d12402167424b849d1f261ab42318015003e3b5c4fa49c99b623684275915909c24804649857d092e3e4c8aa801508c63e9c6e390df0a8a24c472d89c89b8f423416589309b6313ac8ac84e1224e48046d08db10a72125c5364db19926125c7b691549b4315148734b4198de23cc5a04d9f9926363c9494a3b88022f5c3144a39947229141bf8a3a83cb0bcc0f24a4b962e23b458a8713162519c652586709a7305cc95e4b339a72423433e91f4870b264c1c28391066e2cca6c7c5d30dfa4a5a6b6cb2715ee1bbc57f4d33a0fa4662615c3af1a652f362e78c2a90230a2c408440f8b9a103a059c0b3225115fe203857e90d30aec434426b81a609aa16ec5b505b9060e3a3818294db1b445e644f189e229b2699c74f22f9005e00b86268e6f00f439b4c498e9a3a1236cc1d50db130868bb862697ef34cc5bc4b419cbe35b46ec82b91a8129fe29c8a7b8b1214a252eca5d0a3e3db24e4c821139102e605c9182942f0fcc5a0856c93ef0bfc4fb82fc83c7078c6cf49c991e6285a33dc1450cf6192c17d48679b420a5a226c82117ee37ea1c3c38713910c5e05c832e85873f345df8db08117022c8bc808b1fca26a404a8f810116219c18b84992166) (ReplayFast.packedGroup 6 0xa0c5d682b70db64404265449587da054c384818b059a144461d8283092a0fec62144958db60fec29e82b7052a049424a415382a616247518e99040e0fb45f5904503160b342ce829305ce0cc4753909d20ba312a2c4c18b07da054c16684df22be0954402818b0b3a14ec33b8643213a054c1f68283056e1b6c14a82cd07f60fc4092929f092b2eb468d8e2f1c0e38846b1892882a716240c5859d093e062c1f68153208a1674931853b0cee19041f884948227044c91a823a8e6f3ae45bf45898a76062c2c483ed02a6284c06680d50b3a0a0c12380951d6219dc82e91db0c82190c84e88cd004a1cdc114827114ad1cde06680d51d62233401280d31e16025415b83e3088e2eb439b89bb1bee0c146f248cd82d6233239bc0951d62091c7bf92290e6e0fec1f88061188a0f8c8868bad141e397a0a9c18b03fa07d437d80cd01aa16242ce853b05060a4c14a88770cee417410489550c82190c5f48a7101e2054c64792631d62127a538cc6112d9218e33691f08abf3a6466a43ed810a034c0498ca68317062c06980850316157c1f6459f9c0e38bc6c18e21006624a22afc53b0d29157638d923687db062c38481fd0506034c5b98f0923de3c2c61d83f7056e1b6c1fd83f108562eb4265418b8a7e0ffc7a980971ede3d4c1418f33002a062c2ae855f0b3e3c641f6874d10c5062e0c586a984424a020c5c28303161aa410386f50df61bfc0338409212648822aec55d0e9a29c41fd88628abb025c6d682830b3e05842ae8465207503be2d280ee90c7218c0428702989b03541e84283989a44dc7c6858d0b02166c62785290c863ccc9258fd90022025c8b782830c51313e2fa83fb20bd313689b8f8d0b363f12625cecf056a091c3aa4c27949a152462a4c0d8e121c1c52685491e3127261fd82968e0342ec7be86c90e0109e68b3827913912fee9348cac89bb377c6fa8df11bf213746fd44aba1b6410c3e3429b85362bd20dfc1bf09552fe61328c3d25412f8e2d78fac97ab021c7f98bc980b2049251ec0870846466c1a9879292ab0cb43218528868f0d1c52a8955069228f25b9ca71192d0a7e2d2829e96e349fc1ac423d96e22dfc11e89a496e309147c24b6f96fe26941a48b12839f073c2714b418d162f8a573c33d06922b9a550c0931fdd292e75b811094570a4c14a86288c8f3ac43234a2382da05ac01290491455191e15982b11f3e191a163c2c71b4510ce4ac8466858710cc161928c9407312c24f49c39a06383a4e0c51d206925462dc82b091a7034c04381728997381c7108e311b0638bc2d184ca913b196c5f6486791a62c12431c2491f9e07fa2bdca031495129e44e8b16865712446d5426d8dce304c722424b9c7a1b9471f40d18a6614b4721408f8aaa09b2043c24b011e3f1404340918d66062a043c08f010e092c0b68f33011e02441d790b91a59023e0478091044e30f41328087049605ac06891b919c20cac1f68ce68657023c04882e5987a099414b40d1811e0342125c0870122088466f80d303ae02ec880919904ce0b920c5c16121a5048e58986ad01973f5c57e40918122032a06fd09d256d032e043824b01be032c09140df810e092c09180d124ca037a091c24b010e499c0da40df82361cda068c087124e24e407a80f71da1032e0b6816b0af6048c0c5845501a632ca043c091010e339c0438c3d04ca127404880df08460fec630829704560b2c7e28862810f440406f8867010e0cac0688091019634ec1258bfb1ff2129a433c32b184d129e79b8f5316810cae06f809104960cac06580d10236129c69d432b8656219c1fd80870122092c49c812112f63f148c38f370e12146c4a8839d137d219e19580910496021c090897b1f8a461c38489c08657021c048824b127204844bd8f372352327a043d1010122037c1258aa113863fe478b88671fd6021c4bd819f05260caa507ce4d060a3502195c091189a0cac24e8a5090cf219c65e8277052d270e06f824b04aa283c065811b1386495a507c0df07f6095404883f504962a8414382b70332042480c900512723aec0cf8b6f16ca0b1c64f8a23178a283c5b88d291a1a0c146954b71805a01ec5e3876b0a621dd46b9910b1bb52dbe06f83fb04aa024480280f52032067c75d8b09175624e412590a9052e0fd45508287093a06640848b7116de1b845118bc516e60bdc526904515dd2dce7418bc71a3d2dc606f900501ea024412a90191d7624e41258aa116de1b845118bc51c152dbe04880df203224e41258aa1251e327a507ce551c960c146ea44bb9c5a0a2c6da40b5884a02d425d923e92f31bfc6c746d7813e46c206fc09101bd03fe6bf8df908e237c206fc49d141e037c62686d681bf03fc08d8a0f007e092c06f80a912f234b2431c7210e521c0c4314a0f81fe092c5078129228e25ea5b1c03d2049283e1fd824b052e12645508fa1141e1fdc2004a0f81fe00fc125829704ca30f47bc81a9023610d424c803f01be02b41258265187a3de40c6821d23321e8c28d851f09d236ac45b8a2310420082233cdf91bf637c42338df481ff127407f8bab0dad03fe125812101f203dc07a8125086a2eac49c822b07ea0fec0da8297008645e48c9903518363aec28d851d15de13a490b871b0e4603fc64f8701178a0e6c7328a0e96ab01a40124b418a3632f2599cf89199d))))) (q (q (q (ReplayFast.packedGroup 6 0x95c01e88870a462dd432081e705c20b8c93a82cb0c9e17fc4ec82df058a00f4289825716ea0c948388b4e8c9f00f45ba82e3015619d47bb8bea8baf144c16290711f96095c114803d05260a442eb8173218648540fe81f1189a1b844b68fcb17fa2d04223807e8bff03bc78c87211892494c251c5ff0945175e2eb893a85bf1cac39282df1ea2193c86c867489831b4426292530981175e07781f103ee033480f802718890e163598674864b07c40fe803d0a26430c1628fcb019a1b8419290711d4e175c36d822905960adc4c58733052a0ff45d6858f070a31bc50747338a260b14838896d21aa144c162907112da07dc01e80ef08f245b416f863f0d49144e28989f50a260d64289868d007a470c90a8ed68a271ccc01e8145058a144c34a851f05fe05dc46bc03d019a24f419492aa8e6700f4799849d0e523f1411482c5059603bc05d81a9035e13ec399836f11ae3ddc38448d793b20ca47408d2c86df282c1b748779a160a3c6e648719c6e11bc0228e0e90d30c141898dee8e67344c6fe8e01051e1a8c5378a5911ae3a4c3a48881215e28dc7e58a688baf175c0808870845308a4077803d034e1ccc314477581de00f40d382970e670ca43ba4229845214fc2cd8694845308a401e8c41019a0b2c8418ed712da310406681f703e208a4165803d0ea2165c31390831d9206dc3128ed71f8a3bc432b4229828a03bc01e873303621dd411486288e6705140778f4d03e207dc0668229075218a2397ccd106011ca607781a68e4341145f581de83c749a414b815307f60bdc0f147018e361c8c39583168b53051c86840ef81de327489e8721220231f42378701098e02ec13385a9187a0eb41d783b118e631dc62b8c8d06c640b4043831d15762cdc59a84ed11ed1c8638081fd01764404133803d227a1c846398c7718ae21a464c82cb22891c860778c9c8e0344f405d910104ce03bc64887210e521c141d68c9d18e6315c63b830d0dce0d8c57d45a98e661c842d4862b0e0230f4132902e8e031ccc39085a91f0618922d4cc3d04ca045a077d19310ee1c04077919305961c843598675181a054c172d13121a103be8c982cb10ee00f417281b1075e3a9c8618c77187a1c841d7872f12da16a464a8c7318ae326464691710aaa0c1407742e585ca3f12361cc3d075a0ebc6398c77063a291c524436b893a34b2175c6c305d60daa509cb1715e20cfc5854a0b875a084c10f81c91ba527ce13b92be9377010c2a491c3093a4262065c0cb16250b7621582dd0859265e043835892d70fec499c093141519a629b866892530a4c67f41d183a23d7a48eca3d210921c67fa887092331d341b94379a58a24644f9837913b924661be838f15e9239e2a0888d0d491cee127924f06aa1cea446c5ad197d1dd604381af03524a8a380c087084605cc069806319de0b322c9c315221d16260d78b628ac71a3406244dd85264b2c7f344c988460212203c53517690e2e04e8ebf0eea215c8a880c707161f1a1f6c5a50b46375a1f0c87f23110c5e03386a520ba0822117c447045e104217ec09f10f2410c81842f98086430a135c29100b1078e5d68e9a80c70fb40a9831712da1d3491c831712da19b433780630a421b2c17c909d0e9a0fb438384c713ea23f4203898b02a609ac21a91f315ce078c7eb426b8b1e47cc57381e392e60de44c8406387da0c5c4fa896d0b1219b43a68f0f080e262c47e826b0e4a1b3c37a82fd0ac6034c785910d00c6492484687a723e6246457382051321018e18b896d13ea101c1f6858904d61b3c37a856301a623f419d91010e9a3c3c78580d5017619b417e87290cde14a44c587470db6075c88a870103c607dc0f8814109ba018c33380e307c226f421a8507106e3ad4089891d1182239c26483051bd1158e10382cd0eaa0ad2135c31712da1d341f68707098e19bc3368529045a054c4fa8407131623f414b806d04d602ec06983d523e62b9c45f426b862e25b43a6866f0cda14a4116815313ea0a5c1f687070b12101c4c588fd22020adc36d82cd0a22164c13581c70eaa24cc35483fd0ac610b448c859e84d70c5c4b6874d07da1c1c16685110cde19b44fa82090b12101c88082b70db60ad41d6909d0392019c753893309fa09ac444cbad0b3d164e166821f015e24c47538ccc8b1319b433788af01fa3d443a68f0f02a64824251852904e64a2a2c3c3f3052d128e3659014864f128c90f834b069225aa18bc9a902a61d3434686b70cde0c5c37a8f190abe09dc7e283268abf1a349528ea3143d0c9e34a8206862f054c3a6868d0d6e19b433783ed1e1e0ebc38380671f223d4427e90ff0abe2674823831723da467c00d82cd01a6409a18bc327062e03540668ed6862f0c5c02180968abf1a349528a1f1e92025c02192748a7b265c29e8a53169914f67348b1689971d34446929487db0214069879d010a024c04280d307da1bf42af43eda22a02148c880d30492054c2e985db02422eac1158e990dee010c79b91c3052e45bc618426b9f223d44223826b19b50a0e3848fa31d3a22220c5cc3b1f5d054e0c583ed02a61c2414181fd01aa033475883ff1edd062e0c583ed02a60a0c24a855d05264a944b644958e9a161c2c98b5285070fb40a98709059a144461d8283092a24c47ac8c7507da054c61d849512621c2416685110f4e) (q (ReplayFast.packedGroup 6 0x8ac168811902360b046fb81ad1a250b461499076835b37fc6fe8e93051e1fdc8cc8df11c0200b47a086a303590b0615b822b018e00fc850811901f603e408d80f5044a085c10f808708461ed43fb91990f460a4c28d860709d20b042008c8709263b5c8e18ed90a790b068f68c9309b20bcc4ac426782321ed434d87a284570adc08c811b0456099c29f87a284cf0a5c8fe422b856e04641f88b3a845317ec5d44221818e1bfc33842198d463632077c54b1d11031e88080c6808318cc2398040818f30f41d683af018e099c60c8c7301de44f418e8c2318ae0c1c63b836315c5031e0638c3d051615bc1328219044202ec1158297045232748998fc503fe1b0a115c229193a08ac7e28c7d0062031c61e828b0aaa0ebc04a896d055b1a643d8422b987a08a464e913318e60c7405d82190442308c18381ff18ce31da114cc7d0062031c2988c3d05de2044639884f21d644e43f982290799089e1c18900818f089c63e8c3d075a0ebc1d88c7718ae440c64280c72046438c15782ad19323064292801f060631cc18e82bf075a0ebc5418a8506fa0dfc17e40c787620eb48818c8518ee31f461e82b7045603bc60c8031013e19ec0eb80c70ee61de40958ec710b644e465a8c7319320c7418285a323623cfc8d984a1193a42ec646422b98ee0eb41bc86a901a639443544227875a17fc1158c9518ee32643e38c771846089c10c8681180e06d40d0895f07660dec4b08c3d05a231dc1d682b9058226421bdc3ad0762256c1bd89648f8f0b2c3e3422b8bfe44e40778c3d075a0ebc63b8c1918e6326411582b906c60c740428a828bff0a642df882b01de0b346a39193227231dc64e8c7310d217fa415cc2318ee20ac63990eb04ce44cc646886f193920ae88c8c768ff3020404480248f6314c43d847e192da021c47f47d98266057a203c5a5080d1f2632090c68f8f1aa41bc47bf8a823e4435247ab891a31b23d0c309217d1dfe351828f2295157e0d0855e885b49a4216473d9ab6043c71747338d2a0b32398cd5b021e0fec7174691891a1a42397c47b1a9d1c169488f5a89cf2efc78884e68dcf0aec15f8d488dc314d453546919f62007c8e4467d9c62043c6ae43a18fb20e82299c6e50a6649f233dc3ad06f231da18cc2cb0631193e3a7870486330c6404245ff8dca14cc2d287c710a63b140958635222d17f66bf82bb1af50b5e2f782d68bb71d0492d45d7851235e201dc051007516ae2948f190b561c1a2d4d105084623722c4c4df1dc512e60d08942877b088425c41e7877a079a268c0ef0b110efe29a8eec837f13440df43bb81de0efa0c4c18911990cee2df8aec84770cec11d414b8776052a163c423058d07de1328c3d0e9e487206bc03d01ae07dc07787308b2b09144a280871389060e1218182818314b4060427b875e09ea01ac0351a8512d625a8f748973084c25c44f18e7a13c2267cb9b099d157e18a91ae8a271a444bb44cb810a177a260c59514f508ae049822a881b12744fa4385810a0e14206859d082b021c4d4440d810a024c1c280870bb2176c2e98297099626a21c2c08506df021c1a3436981f222ba192cd21021e38b218cc08717910ba6121901b02250b8629882e085cb001c50e403b813e00a4087803b15110b8650e800710550b7e4c9896e84db043c5e1426984ca30f4747806100ca323a125ce4902bd08a68978c2280773b1c3ab8051083200ec1ed41f18bca28d20f4c7250cfa17f20f3c2532249078e7d0832c834f4acc136824a81b739440d3893b03ee07c402290350f6a03bc34d887f01b62bac80f40db808a00f43aa80da834f06c43aa90df008a1ed483180ef07fa189c01e81b1218624ec0f881f7051a0a440fe87f723260ea460d908921ba262c2c78279151902ae6ef83091c01011649d80450a2603bc0558329034e0a5c0a983848157078c055806312ee34cc02241e3808a144c12b822903c6018c0f341e383e203bc01e832902d6069c93a81e31959079e05580451a661a42055c0451f8607f432880ab0a2608a401e80bb1bf637c40f381e904d2430c92f8b7884d303bc19481a7052e2de40a9840c83d30b2c2898287045202ec1a4834b066609a40f48b4b17a2269c0c68329143d09a60fe88bf11f6248c194855e83d31d24199834b0692055475487e10f920c6417481e911022b6c55f8f9d12d107a66ff85351d221fe49438d13135e36ba0f3cab311da2c5457e80e90e924a643bf40458596079c6ff8e0104d2377c184804503fa1c246fd8c131631011601e82c50a26079c134836f1c02377c1848dc104ae08a405d815502ee051c6fc81e908de01146f841e995ee23bc57f8b2513c20da43a48ea9048207a2134c513058a051401e826883cf144c162803d03ce0514134c19f2386033433d88d70e5d079e162836f10d20b2c0f38af715fe0dfc1be8b2713c207f438441e790d2144c12b82c5059609a46e78e451bda21c40f383630b522bec3738e3c84d321a416282cb056e09a46e88def06c60b7c38492530b523fda16fc9d915f607f43748e3e84d321a43728b1903cf0b2c38481fd05c902ae1628fcb059e144c12b8287056e00f42eb8b75241a221c93a82e31b2602ac32082090a46006c0a184c1082a079c6ef8dc11bea36bc3df831d0f561e845f382691be6013c6728e731a25079e2eb82c50a26) (ReplayFast.packedGroup 6 0x8414180c90e120e9e7cd808b0b3a0312010c28300420e9c3a7900e874f00841f7842f074e032436d81d7175a440420484c1216649dc8bc854517b113067108df71c0e38bc6a982bf05f9102601f913f21be39447cf8c3b1d950fbe26f85111f96463a1d3c063133e0a0c031809516a1008626f8283019208a4010815308121a82010c43509be0a0c06484c10e9e1d3483d84471f963f341f783df1ca21b241d3909d0041130606482830452137c26086f70d4215fc2ea85cf11a645e482a90df0d9349ac24f46a1888e0fac7e644c181920a0c114843509be1574381914f20e61b2436591410d42130422380c51f9a0f7c010c0ab004116262c48d868e4f440406481d7007e39445ee87a3227e411c607851f0e4d0ace0b685b685070acc141825a8f3b3f7c24e8a288e5310f45d742b385063f941598247068d0ace61d87290f3a24c4765809705063ed438582b30a3a09723cec2830f691ca614187b50506157482c8d471fbe28a493583ff01890a0e031879d0e520a0c3ce8153075a032422380850f5a1c22394c153019203347bb872906523e6c062882a85071e740b6816b02a60eb4064892724d226c40d48282924f2eb46fb8e2d1c621a8c18992328f3b17942ae8153075a0324062865396a20ff416088212531179606480848b5306342db411997fe194c8a940cf99264a4a064c5a921be032438485a901a64662064c1190b52033c064811b1276179406990df2332021c2ae849f16e603122d4c0870f3a024c493806322f206b46a389c113f106b6043812994fa25841a48a8e82332f5488085a901a604a406790a1035a411c07b81191eae381c09680c9019e272c6c181fd1836051c102827916d1272e7188d1b0b3f11ec2af41ad825203e406785a901a6272c85086db058e27e486785cd035a147484e81451d12167a094c249012604a24e5c249154116a61248aa104922f5406980930b5204a486f81ac8b13162476c49c599b2127a3dfc6f30f7d26fe35286748767190c1d949b197aa0212425c53711263c4c3f6850f109526be0188f4092cb00fc4b249938d822d724aec9f523da0d62323c5e111ba0312059c9cb162901960328275016517c62f88622815f05b40b5909d208e25740578646932300644b746c39d161b0a040c089010216da113c8c9044e23aa1d8c3f10762045a0c8c1912011261e4d891dd1441260e0438b79134625de1a48b0e88f306b4094403d810e11e401b803d024116ae6c686a31b11031e06385aa8f7f031c3df4701818e1c022a3c0c70a8d11e606384788e43031c390470b818e1c2a4b8c0c7184d0c5e063831691cf031c47343e1818e0f82117c0c7045d25be0638a228657031c1954969818e472a059c0c70165259606392a289f3031c27c495f818e3e8a25ac0c70969256e06392b89277031c647491d818e3dd2093c0c7024d0f0e06383c28b67031c2d948f7818e361246ec0c71781235e0638cc691a7031c54c48cd818e3ef245bc0c7195922ce0638bcc90ff031c43f462d818e18b2013c0c7004d1a9606386a48d43031c350416f818e05ba333c0c70ccd15c6063857089f7031c27d44f7818e13da274c0c709d111560638454915f031c45943a9818e0ea2443c0c715dd077e06381de8337031c0cd4169818e05a2078c0c701e103b606380ec80cf031c033405f818e017a438c43d1fa121be0638edc90d3031c38582b490b7290c7884845884624722ebc5d719f920ae14b80d301aa033402292bb06b11f1e69181a11b151ece75892448f5b031c0b5816d03e62fea311c0c70c451b9e11f823314291aa606388e713d114f629e836c8d3702147f846738cde19b41b44237846a08dc319c995010e241a303c9730666261a2eccae723e516de0638247183d160e76090808a7b075c29e89a3141225ca29ec15702b22c3a204c5d92106102225dc4230b3602148414409818e17643a785830c490db60b98d7e85e700541798ed685cf031c2db42e3818e1024146c22d052d06ae29e900113dd053604f85a32039020e3138bac806b0a1c3038059010600d43958fed216e15f46964035850e181c77490b722f600d402c82e305ce309415082a3043e26fc76889d90aba3fb40628d2c806b181c1fc8035050e3ba43034035818e1a6c339860700720a1c02c80870d5212ec14680db0f5a020c01a81b3035613ec333814d004900d602c808701b620841f980590106021c01a81510dcd0a36143860700b226fc01c828d0362020c3198378851b031c35484bb0d3619cc3038039050e016404381b303621eb4410917b059a0db4146904b25061b9e76c8c8a8d87440c67546a987fa181a34dc287216e181a33dc49908c519ce3038039050e016404383fd0c4e021487a4671818e30b2319c24723d5181e303828f051236e2303cd09051634822ffc025054e098a2a5c6430ce63e448554431a1f646721d9c19f12e2470a16ec7b324de0b721d8c5f90f6610c215cc6e71bba0ae46bb41b5810206d21d7c983072e250a1d6c5d903150dee1d283ab15950aa615482a724c10c0e9038a9c85a30eac42241cd854222dc1ba81cd04aa00941388d9284cf234c0638217007e42840a280f7023203ec07c811b043e1fdc3d1906305a2099a055c86901550b4628d84e91dca3ca2160ce2d1c62255c6c1422b9c5a154c70a41ad856e))) (q (q (ReplayFast.packedGroup 6 0x63e0c788c28463166411844c986f237ea24dc79f0256316c847443389363da2204c7af1db50f9e28d852113e50c3e31a830f1ffd084e12a8291202625b20f1c47b1c19035e72286a31c81025e77283e70ace078a00bc9a90042025c00b85250a3e178c2118085012d005e04b8423010a005c04b80211951005e04b84d1002e186c06b90df0812402c354868d07fa0a5c2a28ecd00222f6414240d78042134404b84c90ea2035c4f491a1192615f43448687242613e41fa8545196e365449e85af22aa455c21940d7812e13248c940978812134484180d70426171404b875504aa03f204bc4d10812084c06b8ec90c4e029c01082570a96025c8f6421389a2189c204865709a23b2401087510c4a17d4204914d1f72035c12b854b0c4e029c65d801909f6084c66644fb89a21d4431285f51f7232ec0308cdd01ae189c05383c510d20b3206bc4d10ea218947dc8ec9081213ec2a491bb04c6035c14b44fb89a23b2431380a70812008427d854b23da40d404b44fb89a21524764440989a200841ac875109f6420c53c8ec91f7210244fa44fb884602141ac875109a200844fa868d253630a44f444ef8e963ce2268c59b0b2e0d62253c1811809128e37a86fb00cd06de21180850b2e06da242c441076110c6211869a874f27f41d3834b13b90e9e1d389fd128e0d244ee43a7893a2862194d0e50b9e175429187bf25290abe2318bf51dfd09a61638fdc843b38b41478d1a83f7148c31f825f05090646021916d004205da01ec08702e6092401e40f1884603ec07c80f081af004465d40d5975606540c840cd8652035a057ca4b1815029e86f8431014e166c84183a6814f029c21890df084642ac39285f50bee17e46518497015e44c424e83f5189209342758e51007e25946cd821d08c20dd423340afa1be10c405380cd01aa1d4412b82af2156254c2938cbb0cad029e1fe90df0862166c21184971d1e42ac2fc80af1946254c1fa81fb052e3a3c3928e51127a02bc65180a704d215f44578fe308cd07ee74787251ca224f400d81fb1fc615f463684678a26119a218d0df0b2e06dc3a88a792106189435b8f1507fa18a484b840998a20fbe321916c814f0184053427f8d6e324c346827e874f46649234317a41a4982174c0670da2049a168c02101b9035e0d481af09f6134406b8061203d01960308064859319bc3368f5109b10abe51591e8855723cc3f1834b18c50a0e2ce90d2850308b414041c581d20ba2022cb5100c500963d491e680430114012905b004101160128021008a1bfc8c981c484e313bc168425989de3c6a11dc4ef23fd084627786ec840713bc85841fd89de1e620dac4ef0f290626277821082a713bc3b1412989de1e5a081c4ef0e2d04062778882819313bc42340c589de210a022c045004a00848cc8caa8103360c1158d1b1c2a432c24284a8808b011401086fb0dea152418b40458042011401280812332156c29d872b0252351c14985b510c625544b64045804a00848c98021015e0114321854909f9011601080250a9246ec1318011008a02bc30286010e560a5c04b8886815f0094010919901022fac88080c90106137c395871d11ee008401286db03ae13040948229088e351c2a48f2508624272041c435010502060128021008a464c02ac097126202049354045804a4664010402580c61794880802101921b6c0eb8247093a01140128055040e0b3404b8fb522be1bec82e897110d217ec3028229175a1302012c49d008a00940578ea120ba0082057c2470042080c26f905d1e1500960128021093a2932012c0d5008a00842a480af0a5209841238f8f0c82190c0c480251d6206d2057c0210bca0b142a480c9048e01147c780d51d62440415b86db0a42149436584a3207a16f45f584fd03ea24ec3338103088e2222022c5e5093a0084064905d008a05b40b58021059a3f144dd909d015e407c75882b50202257c5f58582815f26441664053860a0c446f289bb1b0500860648021010a0a0c010806302a60eb412a910101921b6c0eb8709187615740628053059a144405784c1088e1eb415540af975a4a643d6882080a71dd43294021804208ec05780aa8043014c11d81fd004245e481a851d015e42741578d4714f902be81a851f0a3a010c8df80af238508ee02984df04e208ec93b8821161e096423280151d9909663fb8ed8847709c402980c910424a642ae8c3b050608ec29f8259018a0b0422383eb05561c9c253893118f2351a11dc05304e2032401088212532137c8dd87a324d608ec58a8b11161e29f45898ab315fa23b43a390370db90aae3d9809507d641a493542718506166c0c580530506166c880874f00421bdc2a285cf21be3b3482a809700220a5c05c916f0b122084587405380a61c240e2d0df040d014e029870881fb306c76b405380a60a0c06483a680a70a0c3a7859b18a645e4312402180a60fbc1238021050609546298583038a05ac1014053804203f4029870881fb0fbc12380210392411c155871f0406209c80f40538592014c0108c528113091c1008663043e02047c0405387de091c01082830192014c7658271043e089407e85a724520804044867085930fbc12380210b620b245f843ef8042314c010828307de10248a08ef48813008403183ef0e9e1c7c141857f00a609cc46b849e87df) (ReplayFast.packedGroup 6 0x368808e07009a014c0258e31001a010468d8e1500ea0a4c6da8c11055e379203ac04d00a6012c71891011c0e010468d800d050e38b411586a308a5014e0268d83001a01040ec8463091a38542408d1b034200ac143807f0ece02043ab82931df236d2025c1470c820642006c00d00960fdc70380a500a638ac23a8fc51c61014e02580a500a60104026804b07ee029403a8e31028e381c1f88e151a3604bc324864d1bca047424b8597093a188c7d8902d182236d48368ae5133a0b3208ec12f009604740b0412f9c5e029402583f71c0e01340208d1b1eda3df48a1849909423884816923b029a354a08ec04b014a163479b40a580960fdc703800d009a360c23d8e3100eb190435990d2801b012c0068f531b05014e18c906c801b010468d81a10019012e0208e2d1e8e012a006c04d001a19042a48f470cee1acc09a400d8082346c0158e311e8e02943fa87710fd63b1c3ab804b1c5a14fc3f983f11c2a01fc0288075009a38c47038c171bca19340208d1b07e238540288537076e014c3c3885d0056112464483150abe0a24002800d001604c40978db5046a158429485a1023a19a4789879b0e721a742ab813307b203ac12c84830d7e102a099c48108c50476028850f0c62432c1ed848901d6208c0da40a59126381a029c7f10082346c01591010792381a026c04d1c6238a40208d1b00a6360c02191011c0e11bc0258e2d0a7e029401e8d53079e1fc43f7885d10ae04746f291c304c24a1c0cc8287214a36d208ed063056e0c242998df6807b036c133803c814b38bc86f80531b060104880804b1c5a14fc09280852069014e026811d07ee07ba026ce29014a014c6c184710099014e7e18041026626ec6f28fc5050e40fc6da83f11c2a1f040298df6814b02941438e290082346c10e8fc50d660fdc6c18e07034204e432190d282730a1c7e28d831bca0c1c31d8c5f06360d0a052c0a51b063f0c09a86b30a7640fc1604135808204ce0258e2c814b029408e86b321a6190c6f2830b1bed04760208e2d2202012a052ce29026a010468d802b034205943c28769014a38b445a911d0266381a052c04107e201fe0ee8d1a809b4404703404187f201346c18e0707fe38b40208de500fe38c4351830e80ff01346c180410a9200e41308139040901060268d8300fe38c402090b680ff01346c183ff014a38b2026c0930362016414383f91c0e0ffc1f98e2d0456013471880db232615246a987550e0200c41568212809b06c41ff8e2d04d636d417782951bc9012e03f856f0802381c0258d8300860134718847508de38ac714848d028e11842578fb11c9e3794718856f05de36d46439269116e1e9c2be849e809b010c7e287c90a9226ec0ba87011c52007c00d814302823b5c234829721ee38ac026802107821bec0b981af04bd013633c86750c7e125c08e86a4809715bc2008d1b1c0e11ec2388e311c521eac0a8821d1bca0134025831d1b6901fe7038d1b005a15bc10e87fd0fea1df43b8807f1b06068403c84cb000101fe2b784011a36381c3fe90e11b6a15ac03487eb10260874016804305da38c48c987c90a9238a44dd87011bca431489d8481094205d400f8141110e2c7c03f82a5082505d60bb817500420bda176c6a310960c4c6fb4295814a360c0a286c4814b255c02080a4840b0a546da41fd840e0e9a0f7c3ff1c62381c7148471026a157c68d41dda23a38520ecc287052a36d41499101009904ce1f48e14809b38b468d81a11bca0c1c09981551c0e14c445a8c1708e22a447188e290c82012c18d804d1c2a0144420404d990e123487b911f085d012e6f283070266381c45a81551522068460b8e3108e238a43208df708ee00ac644804b02be1e0c3c2812b0ed21f4417684a900f60d741ad837f040a3854084869922421a4472884c0809706840158307026607740ec81e100961d9c3b6812b0fa60bb41ae81ef06b5012e03c807b009601340fe42959bca0c1c0998287063a0a5468d802b0342013c24d876700f10a5614a8e2d1bca16f41778e308b7b15bc13282970b7a379418e82872182381c3b285de8b7b15241488db5052a0a1c8608e0708e238a42f2869921da00847b585bc8bcb381c71685311bca0c742aa85e5109215e22f2c79f0ab2177e1f98e14858329344f7905d0e022552020c29502aa0b040208699052236d414a8e2d0aaa0a1c8608e0700661ec2020c699052236d414a8e2d0aaa0a1c7188315055e010471444cb862237da160c2c10a9242621f3c20719e60e9a045c2690dfe0f9c26585390ac6022a265c3e704d21bf437f84cb2536022a265c3e704d2132a2dec3791bed0f9e1f3859b065226a21f3c3e704d21bf437b86ff097a0254045859b0c5230ac13a861b0bf2440446644bd8b3a158a134c0870846008416386f70dfe16fc4a28933086a0fac1fd8443160216f42ef857d0ac6262c13484bd0bda17bc4c189d514ea2b247cb8adc8bbf021c730849e8b7b24cc1fd83eb010e16f44bc849e8b7b0b1c37b8b01010e125c73045b5a20210022d8c37106f11666043849e8b1316549208a048b07060c03e45718e361c8c395893d0ae1159e18983111b19156e8048fbe85ff118c5fa90e885030a0401a414f829e30ba17dc2fb0c960bfa2a5cd35083234c2293cbd3087a2f3a288c5df088e16bc74544fb99a6)) (q (ReplayFast.packedGroup 6 0x31656883ab018a080c35f8b5f17320ddc74b86d880cb038c32d808700420e2c01182b303520c0424c8cf70696051426a8065121a19fc47f808711ca0eac0b5816d04ea16a4824901f12de49a405889090be6040c375886d0191040e35c86bf0d82243c081890080cb00841c58023056606a418080e309320d2c0a284d50cb619d40b5816d02aa090c95886f1116220d435c881d08fa0c142248def00ca0bec156893d0b52407c4c980b103a5051601080e319ee0acc0d48301071605ac0b6808706f62b645c6890b13de19fc12182750b52412480f896f24d202c46b28b87181617cc41880c509e2080c35c8b8f16b6040e7c98e9706ed038e04380e3010a45e2071cb170046008433a80e280cb091c032896e81c737fc1898e44819b2c8c5f6834b1721008e1c58265056606c4010867505560a1c0b5816d010e06640a2826f04ea033480f896f0b52026493480b101c6040c0f984ef0046094415c8be5127e2e94570839708720c4c44042b98cbe0e5a0f9cb2f173e0d2c5f9402381c6021c0b5816d028a0e2c13a85a924d209bc132802109de008c5f2893f00d62b82011c08700420e2c132814504de05ac0b682750b5249a407184ef04a2040c80f80b1013225bc066818d0cea0aac0aa81d70696197c48b920f0932090c0f9881b098e133c52e802284a32c8447a8ab900d701ac7e44103964e2fbc1a58b9481c7021c1c5814504ea407c0b685a9016205ac9348099036225bc066826f04ca0acc0108675055605540eb825101c613bc0818b170572483c0f982c123822e4c1c882bc85830914121891483e716fc0f942bd925e3f4215ccc150dca1b8c3638b92820705ac0b682750b5249a480f809912de09bc08182b9182a0ef215cc27512de033413a901f01320aac0aa81d705722de40cc84d51036090c31942b98b7e3a0c9088cc2820703342df82ab02aa075c1a5824502062c6c60a84d50d8e206c15c81f39d06330a081c245069609940aa808702060f3c4718c1509aa3ecc604881b106200c478e82c119f1040e06685bf04ca31941da88311e3a3f2456c81f314e5038e043816b02da05141c582750b5249a41378265004223c40718b17163a2c1455a8cf7093217cc7e483a516523c743dc867f0fbe040c36f8ea881c70b4c04388f1004206c4159838b04ca051413780cd04ea25bc80f809902d605b42d492690162094407186750556075c24c82bd17c22e7456f8fc907221cfc78e87df1d510af667b834b115622a45688b89172e19fc15e852b07a20cea15ec3ed0772343c2a582bd1a6e330c1fa8d2e877317cc087887509ea1edc3dd86bf0d7621cc3ee90330d4d0b4e60a8f7316460d2c5f642518cea0aac143819904a20b4c5918c15072d0b4e1cb8c151139094633a82ab050e0554043819909de0f241e78c1505a635a46ba8cfb1a92091485683b90aa614b403d8251122a23943b4869f0d7a13d21e7c8ef126a0d2c48543c98cea055412182d3072e1b943718503107a1f9c7548b93077b196c57f439787da35a46ba8cfb1ad6014429688410812359c1fa8d6e85a7305426a8d691aea33ec40d80510a5a21020a2c38b056606c401086750556055404388ff13de2ba412184ef0666305426a8c09103620c441b83c71e3a3ad420081a9086a0c040a29029010e23fc0748ae913de16fc132839714ee0af41694397817607ce123839703e621fc4b782cc8667284c533833306962d5a1cbcc1525910ace24c838b035205ac0b6806905663e821c5c1b105560a5a159d26905650aae2ce80950b36021c0d483fb07e20c041c582ab00190e2e0d484dd02d605b493483e30b6d0c0662285a6840b20b47b28802814f108c06e803f0846029c95680db0042098c8cc90df0a3e453489f898d190624dc4ac83011b82442410240a78bea4ab48898021014e33a431340a7a3321c942fd8487222624f401092ad0846036c05389591afe37f44ab8e0085a3108c168435b8e12069c55442958a3e0a52066c08701990d0e008846a865714bc3bf4319843e0ef2187c59b090908de119823685e7007c17943078a7e24a2157c225055d0bbe19b81fc83d702fc11a81ea85db0af425542e985760e2a05ac5b301690b0615e8980855f085419542ad85f615c42e24037806e0214766429b853636a46cc84691b490a6e73684771cfd0a56292864322210a4e2a08ca90bc6239c79e425f817e24842e08924845728bc476420595660a6c53e41fd83fa26ac4d28995040a0e9c7ed9242840b08ac102829504920a4c4ca89a504be3f42115c1fd135608ac4ca4295917e269c4ca887113490a4e4d28205086a2a844d0426788f2049212fc1fd135608ae1c88972843b14f41d34205934a26544d181fd135613543638397002e0e9a0fec9a3134a265401083a71f2a0e3c4b941ef87ea00320eed29d21360d5c75c91d883b32cf48f241b586921e4a0c8c8fb169210f45a541658042357c1d341619abe07f20a8c021002e17820a6c3fd001904e6574843d026b04d409c4145828a2f7c5608b16828b2af4558833915a904e659f8b0706722e8209ac9e7138d04ce8f985d90c0d04c676d8e0c825f1094174411d81262eb2052c4fb143d02068ad848280ff00841d340758e8a1d0454a40538b9a16ec4ad404d885610b40a292888083154c307892a801b440400683f10269) (ReplayFast.packedGroup 6 0x74637d867481e343b424f8f3d03e1024635984150122166c0e886b303ba0744359853b02d603c2048c1d107f61acc04883b103a7108c39d41d187f600320e5c5610a7e3c647c685610a7e3c6467f8085192d071e2b0859b0b9213420cdc58b033506fe0118f6e836f15543d841b3888a00420c8c3870d9e0e6a02ac02300a9059e3a684952471058e010821c8023023400881b315b2058c5dc84bb036e3b4c4f7416396f2058c0fe816703221f9441c8bb7010e01f448d41b38022058c0fe809516f202340b381910fca1f7c41c8f1d036610c4314844104ca3f245d341b3976e021c48d807d177106463868bb682cf00440b181fd012a2de40468065074e0e3c587416392ee2de2046cb0f032200440468095048e008c24e8e7113dd02360b38bb922020044096843513063bec2cd81fd02c62eec24f834507be2d1c34784011ec21a5c179808d24d1058e0088167177204b44c181631df5064654e898316f20e345db80dd0606064450d84eb1ac10646096816717721d3c01c4167930604b4304928482ab1104006412d96f22a745998021177a0e546674011802207f452f835316f1004624e8010808b021c0fe4039886a108c77d85f9061e18aa008c19116f100163be800500661f6400884711bce00cc3be87d9037e00140af812d002211ec6f78de9244631b424b854921da137c1d34011807200cc3be815f025a001423881bf0fb605540b3801107de1b6c02286430a92071c33b820703950116731905b233e0adc1b083a2802306cc0b38643007200cc3be815f025a05542a483ef04ba19dc75282610dea011435282c90022250c6839204838f152434a41b382ce00e485b41678efa00140aa83c71db200e4019877d02be002c00287791dc6059c7c187b5058a06cc29a84a108f600cc0aa83c7199637447138a1121e506ce0aa8d0282cf06cc23d8fe502ce39120d9c47b056e40c46ae41679c02357415f9030807300cc3be815f025a001423d87d902aa0f1c0b380391bde3b6432682af05220bfc1b881b303f900e60b380330efa057c096800508e21f641488039038e379c32085490392008433b81cb8c8210cc4a141c98c8245b20e3c54907de3d5c3808ea5233e171415481d0836706cc38587f882cf1dc43be800500661f640af8009050e071c0e4812d08e2152403c81cb07de190c0b380211285072e693864118da125c33b41c988f637bc23d803302aa0f1c03c8d3d1a0214c42318481091a34c42a983dd0eae1fac90c41c7850e00cc3be815f00120014238847b0fb21dc403c83ff1a4a071c69386430505071e3208282837f11dc0024085814a02120cad0611a41064652f8355177505b628e85250b5e26f2078cd2d15d2166c75c909b067e0642067d07105460c5a052c0cf0846029404388dd0d5626a2052c0cf084624cc1f5844312d6024c163808719de1be437980f11e4208b414b816d093e2dc405289f682db08b4211869307ca125c3018f2e81e3033c211893319de174c37c83eb0a82024c04385230c7a19b432080f1093e280c22e821502d9033e0678545058e108c0df912701260b2c49c8e59032a439c90081c723c6076426441c789c229b48954195892e033c0df84230a8a3cb42ee85ad21ce449c04982c70ea6019c1658939091e39648ab84c523c606520dfc385019f25ac21184150bc209a40674195899a13220b6c1950c3905ae14a8166815f02ec03680ae829f08ac1d341458d0618a451d91851e55040e60e8ad881c745cc1bc40db90ea41ac16a40cd887a311c1078f70819306fc38784a6818b1bd4272406b802e01960118b5080c334fc3978d5c804f390c0f18d888047009c030802302d605b4123808704c2036c8c3851d00d606a4032406b80c200840b6802304c2147c28e9187010e036c7a3802702d601ac06281c70396053c16682b5210241fc0f48466818b021c06d904e80d701840b6802304c2147428d9187010e036c013816b048e17247d5805f0b6e071c16682b506860daa032c95f059a3e7c434402780c2021c0428061010e009c06d82cc804f1274010867500c20724011816b048e0a9c80f83a9004e21fc035866100c901ae7a9803480cb06646928dbd1c3e34b4144831b14ca15643d2876f1e8e3d4c612911d1c2200c47fe406184b6008e24e816b02da0084159838b04ca008c0d4830101c633dc03280c500c22ad424c8b290cfe2ba413a85a92092407c4b7926901622c7427a86b90d7e1b045958af906ee0bd47c9406184ca021c0308aff11d616445588c1509aa302407488b110621ae438886bf0d823c745818af305b2072c8284061848a33dc132816b02da021c19f80c9043e49a40308ce300d60f3c60a84d51f6622c482b88e880d7033456c806b163503361228c1509aa3ecc60488b110621ae43888f1d127a21d455740c9835205b412388b70b6e0f140e5827515c631bc37740c580ca00840718cf7056606a4180838b04ca05ac0b68087165e094493485b704ea0cca032c02101c633dc15981a906020e2c132816b02da021c03281f3018a245c56b8f2704ea16a4934806b171503161a580e280cb038c24c865b00ca0d2c066802101c633dc15981a90602008c1c5816b02da2b445cb867f15d209d42d49049203e25bc93480b1171217cc062887b22d62e648f0908b1f26118c292851f2221)))) (q (q (q (ReplayFast.packedGroup 6 0x10d404584010236025401b4039810a035421a8329241500de21180d5086a022c01d8619080200dc38e8039010a17d406e849f0212129408e8c6902c9047676c845b1b0d042621180d5086a022c01d8619080200dc38e80391842424485a403b81aa10d401d900d0e9e108c08e91d3049e166c042829309d60764545403b81aa10d4045803b2202046a01dc085021232a4252917b01aa10d401d8539144a0512084c0d5010a10d43a781090c5500ee06a8435043e085c01d874f026618ac8068581022e30ac1f04133823a035421186190bf63c5466281d30baa035421a808b07a2100404a89a880770214252803b0a8a3e4201dc11d01aa10d48e981d301aa021408e843523a62d94112821f0846037404582870b363cec909824f249e13ac26184cd1aae3864711833f007610645a28ced1a3d047604280d5086a022c2fc816d061e18ac3a78ce881ab05540a681ef001a187c042811d026618a430d862101aa0ca475e8a5081ab15143168723094a178c2d7915709d60354157801f003648a400b4133810a003408e861f0a8a0a1c310861b0c52022c3048133024a05bc26980850a8a18a430d8621026605bc654888d1fc607620b7c6210c3600844598011178a361c13c8fd3028e035418c41338b5e32948ba91610bc61ad400f84b4824b38ec7058d1f005a0492044c089002d049670c8c7f1c1504760428fe4811702140458ca9023a0fcc1f4862900d20fc409284eb07d632f400b41258116129408e8ca907e60fa43148069186642446438423024a09e477d412587d6003208fc59b052d04761f9811f023a1d441ef83eb010a022c2a285e30b5e47444bd849e823f02148bc411d87e20fac779408b8baa1d3c2e7808b0bf20fcc3148069078249cc437408b81160fcc314408b87d2173c3a785d50ad601a424983c103ee3e846438c3311a612642fd802117ae32ec226808b02e6190c0d9411ba2f61002084c59b02f103e608e800c81ef27b419e894a81eb05ec0be875e819f095412b826f019d035638d848f1239019e04980450249014e022800c8093391c4e7404587f6012402280f48093265c022c0530e461c6c0228093010e035414b82e3009209240698cd5232224e407b84e91f6e465a024c41500a61a3404388fd0126035414b804504ae1a1c1b487230e360b8c142822300920fd40528a17050e03e40338109143613ac68f8e0b088a320207cc0530c8a1cac0228087023603e47658451054a15a42948257132e1a344fa411b80a6123c2cc83fb01aa024c02986450e361a2c07a82971f6e006c7b440f580a61a3404389f481ab019c029872b0e4626fa029c06700a615245b0809301aa047c0298939008a04cc66a80f50a92019c27091fb13e21b4408d84c480a7024c022813301aa2eac124811f014a014c022809301aa2eac49c811f026609248c8845519aa03d40b7871900ce108c3a9818f032209540439157218607fa0c8c06712d209f424b852123da118c08d9156831f019c211816f0ea6024c06a8bab010e0cc445389f480a7014c166416f812603545d5808702de063c4ae80931391063e04980d5175605bc1978045026646441248939010e13a47d4896c82df024c022813319aa03d406a89391756115412481f303fd059e4ec8d7e8267047c03384ea823f0354043811f02e6058208fc045012624e45d5806707ea021c21182492322151c10082f9002209e42a491df05cd046e221841081ab0354022811b010e034c08f816f012635fc070c1fd0342344a06ac04501a60e74033c0d5010e0d640b3866f00ce035402280a50126021c21189f5234e063c399899d0f1503164fa872b18a215945b8406782ce1aac043804500c6059c0b9866d0cde1d3406a80a500ce1ccc36586cd0d9e0314070821513e90386886816081ab021c0b38093032203542ce829701c22fe413b813281c3059c06a8045012616740f180870322110c12a82970ce619b403180a5084632e4070899d03ca073c116818f19b9073e3378a330e4217140e7422d810e0644197813283cb0abc63684630036221a0f1c49701ab064404381670a92166406a86770c82280a06ac045012603520c8c167032218f414e41918d56059e0528087032225b40b389f4832302940108919014a1574043804501260d640c7832f14063abc2318ee324361714772825503c9063e0c9818e816b02d453f4045808a00840c8808703fa00441d3834916de3e5c53e41ad83c6261a0c8cb7f010e07f457e804500421054022874d014a06b4263808702e6150c38381911afd06b60d6841502422a3c11f80450db6029421a8087235a20d4418881d1e3a2024116819107020e6464b84d9140219448d382c90a8611fc4ff821d13a6429c3709038845b021c0b985431afd06b62118b808243021c0994045810e06b40228b6f086a021c21181fd026608f41a389a917b62e0434685c51cfa04845634045808a0d2458c808716de06b41ca84351fa10486052809301f241c441787c707760482115d1d51545087673e84371591055e0fe8157074d01d63a48075152d085693c8450837704fc0dd420f8da22ec2103c57d234213e20f9c043183507c67ea880b1e8507a60748f708113008c044418983121eec16b41dfa34e077a0f1ccaf02b2056c4f141dd8cda3d440ef416f808605ba09cc13911fd) (ReplayFast.packedGroup 6 0x14641d582210ef6206442f8825022a11fc30981db017a26bc0ce81690905088678e8809103e20a47a2848b05320f4c8b9837110b62cac84f80c9165101ce337866d09fa3e4458680111ea2179c26386510d3201cc5208353160901ce11981590a021d1c89680cd1062206c03880731e3a28c40db8874833726640908967111e22444c787470335084e37a86a48337060c282416f8cda19bc7c8819b02dd081e01083791fa105be01b816e80af0a2c02b40b58b6602d203ac60900e907ee0118cde83cb41ec0f241eb806e18920f2c0372055077601b895283a700dc8a641b59e0a160a0d9c87f03f5062604a8212825f04bc1e140638a4e018a0bed0dd09cd020e01d808282f7034c006413387560c841918188825b10f49179234821708dc2ca817b04f103ee22580fa81ef10f4918408d884a10a203fc3a7154e02fc0d9403b810a00ec0468021010a037407b810b00fe004426b8f971aae02fc049410b81ee008404280dd006e49dc046825b1aae2f143668b6f093a12646018be31e0e3ff412040f78042021406e803724ee023411086f704621bf4880849d0be2158c085812d002203dc05f8d4f1aba018423782071aa904b608580370462127411e808524ee1bdc2f882210ac61a648808021098e037404686db025a099c2808833106e1e4475a89eb017e07ac6a781331ab904b6263808d00421b1c1c983a68217008401b8231093a021493b86f70be208842b1808d047e042c0c5818f067a05f2085c1b51f2e024a046c021010a00dc2df8aa5139a02340f2823904d2003473e83eb03a6151413b408d8042042c0cc849d025a16fc0428037154a10f403e883710c2184400683eb07fa0fd44e6823103ba135c04641dd9a3e382c70c8051051e14c4420412d810a2a8a085c085006e09a40428aa3010a04b40428037154a00844e682350b7e185c38a874703fa056426b80cd038a042c0ee81e1833a222a0eec021010a27340ed808504550716442820d09fd06b68db898482cf181465d41038c7e324a02ec05d1b11031606284eb0d560fec25191a71e2a034a062c49d0d561ac41f583fb0a9203140818679045213da081c66d04f607747a8856d04e627d2062c167086a12741fd83eb07fa0fd435881730d32152406281030e0e1b345e2416787f61aac0d641038206059a0d6c037010a191a081c23d044a06b42a181030a021d2c41b8fd1038a3ad418881e109721fa20b3c6991b3a365c6828da90aa60a3c22940c582e610d433c8bcb050a190427b81672146031426682871b3a365c682923d1b510a1611281ad0a86040c81088371fa23ad418887e903420eba06ac44101a90a0e2e0804882530eac074812881ab03542cd83b0850312b48a1917f0a4a124422b87352552257c45b8c7080bb017400642419f0e2fb20bdc24102f504e601080dc808b011409c427d808a1cda12fc04504bd09e60228588829f01140a74277808a1442118c0450461071602281c4844f01141134083808a020a114c045045109d6022873a82270114089422f808a08ba134c0452499099e0228eb884bb011494c425b808a3c02128c04511a1093e0228bac849b01148e24249808a493a11fc045118108b60228e50844b01144654223808a241210fc0451319085e0229130842b011484d40d9808a036206ec04501b90806022824c83ff011447441f7808a23d20f9c0451175079602288de83c7011446d41df808a23820e9c04511b1074602288e2839f011447241cb808a24220e3c045122506d6022891e83670114491419f808a23b20c9c0451189064602288f8831f0114464418b808a22e20bec045118d05ee02288ce829301144904121808a22f207dc04512190386022891081a7011422340a5808a240a049c045120d021e022891680c701144924053921e01160318093008a021c05282490042014c0fe803b04ce2a1a029c0a504920dbc0498045010e26a4029868d01f63cd42e285c32371029609080a5010e26a41b7868d097a19bc06981df00a5034e346836f00c6024c0228dbf0f463efa033cdfd051e344a031c06300ce034c052405380a6021c2118b0d036a466a052c093010e0e74070836c80c7021c4d480870e9a014c022806313ea2114346814901f6404457285b32442072c35b4063892e021c03180a5012601142ce82970b6a15ac7d0825712321aac0ef4149812601141968331032605242ad416f8ea247a2047c043011d05b604f90f103ae05a62d187eb0fde3b1c42b840b1dee21e2047c19f0046470a02bc31d00ae023a0b2c15900fd016e01b818a804b016c048802480b7009401b8ca0804b05a41688165086200dc7d7892d0042108c747914d0e9e0094271825704aa47a4320805a82d30eb41684165806e1d3c7dc802108463a3c0b28037229a0a020b2c037084602ec01284c70e9e3ee474380d5086a29842e888d4804b00dc0124155806e420a07bc0f7140905462bd9002828b12c43524133862a19aa08ecb17067e2b8a08dc0371f5d045e1ff83fd01a904260e88101a0ba25c206ac0370c4d022e01b8ff0807700dc2f0403981d2040412c87bd063e21d201bc545010a00dc0108ca9094a035421a888d23463e448e980390b360ffc08b81c702d2405c0df9196807303540429101006e10d40458401023602540a84037a20200ec30c803901aa)) (q (ReplayFast.packedGroup 6 0x23c35a9171098e025c05e8092812f15fc03782870c12142442887d506be0d7405e8ccb0ace1b1c5f640838106035478f81fb002d024e2d586a31a4a081470f408381aa173408b80370c12440427581d90d5d01c6029839a80df03542cd8083029a166c03780371a4235640148e412202383429a83cb0fde215c30480d51e9e37342e68e25077e46046fe406fa202029c2cd80370c120adc1628e0d1c8234846e6802d080d012604b81ec803b01245c1801d0191012600e849d068d0076049801d01aa2ddc5bf80c7048601bc41888371d6a3bf4024806d03fa026c5c18071158e07946d340719e3a01c204dc09316fe031c00e80d516ee090c03788371d6a3bf403688311e3a077456380719f920994314406f81262dfc0638c0b01cd01260cc8287003a03545bb809316fe031c45188a5093a12640088b8316f61d0c605867f136e20d4418883710463c7475a904d0052012456390391f92027402781850eb1012624e801d0b36055454f92b4803b024c5bf80c702f60074037849d170612645bd867f16fe024c0638b810e8e090c283883101c22b1c5c29123097e26b4024860b17b6080c547906f16b10076038806f00221264066801c80e301bc24e8b8300222e040498b7f018e29542b98713017e448a037c34701c22b1c5bf8b810e8e024c06382430a0e20dc41e8eb501ea2e0c2ce80e5041a04540368c3f012607f45bf80c717021d1c1218507106e3ad41a3883d01ea2e0c072820d022a01bc0368113013600a42ce80f316f620d43e5882310620a1c07088a3114a2ce43429007030e0f4c09e875f0f4a2f9c0bf863b066e440420080d3082e01c207ac1fd0d3226cc1a380e1158e024c5bf80c70b0a05ea079c34703fa0384563809316fe031c00680d30b0a2ce41a284971705039e5c1809316fe031c1218c0124ba14045c08b85098e05bc32786cd17ed0396072827d02f503960708ac7082e161414381fd092e2dec0c0809316fe090c5c0827d180220d441188310f1e1e043e680e11146229459c8187200e1a1411d81c301ce03940bf82ef027e18ec0088071034a0444623802f08da0594239875d05062e12038cb7f17021d1c45188a5012601c43af800f00a61f143ff8b8505e20f6c2ab820281c309f45c0809316fe228c45280e103fa036e2f780e90756090c60080f71e0a39f48fc812d106220f403780711e3a3d1443a85a5013a03cc0e080db24e103ce11d8153101e03d43d240db81d2036a070cb810bde024c0748b7f0e8e09f412188a3114a066460080f71e0a39f48fc812d10623c342968f1d0fae3d1443a8555009e038206dc1bd0372036a070c5a5013a00a403c87590ece1dac762883f05d20bac14f40cd84fa053205fc093181620dc4308a550db6228c4528b810ae6176c39487130bd217ac32e86550f363bbc3f982b7004207bc1d380dd09ae02fc1ea883b1a9d032634c8cb0818f3aac06a8266803b2dfc0498afd1146229424e8b83018e2ddc06a8b8100fa20cc95a8791031a06fc1d3801d16b216140da8ac6818f024c21c841716f62bf434c865f181620d441992b5103a1e440c681bf074e00740ae84d716b211f4225840f09e62df2062c6cf039902f64d48a5100e715240b54053804200543a6803b06e5005604891010cde0054130807300a619b43a686ab018e0a34337802100e6005413080c508020f042c3401580761d34029866f0cda004c00a8047008600fc35580c70a9a01cc00880210d321c1c366846505360f9c093828f08a60e9c3968c9a80e701cc35290c100a600440108497093a117c0b9811880e70ff4337866d09fa3e4407c4053893a058c24e8053017a008437380730022056c336866f04263e447a884fd098e194436d80cd071e0e0c3c980e10a0220d44188823103a2024414833708fa11240798ad315862af456481f10916100c1e986d5213e2b3c0648acc81e703a41d58501106e3ad44189235022a076c0ce815281c301cc36d86510042004426382130cde19b427e8f511f2202f402980cd071e2dfa066c6e7141a03341a48a04819b056c2808835106220dc40e88091d6a11fc1a489ff140e274c10e90a7209a3c1417e4053817a01cc336866f04263e447a884fd0bce131c00880210ca2014c1a4818e80a71b9c0ad838f01c2071c3c98227039e072c3a38501066e03cc41a88310322108440e880907a611f420f844908061b5484f80fb00a502f60398021017a062c1c78120817b19b433782131f223d4427e85e7098e008434c919b017a252c4a689411292090c280874703d213b48fc80e908423c340148f670a5a185a05ec073071e19b433782131f22266c11a807307060e641c7866d0cde084c7c884fd23363d44263819a80e719b433782131f223d4427e85e7098e0044010869900e6250c0f9897f12c625d411a80e9087625f43a3918d03d213b48208617084214b420240738cda19bc1098f911ea213f40108073032627944e889df0876278c0108193112e22540da820713b501ce0cf82330cda19bc1098f911ea213f42638b0d00e62cb455b8501075603a441b8eb5160e044c08a874b03b60782039c66f0cda084c27e8f91002200847a885e70ca21a640398287161a08cc0ac84c70db602f43a3912d1fc203340e2881b017e3e642868452817b08cc0ac84c7163a2ad47988867160a) (ReplayFast.packedGroup 6 0x18e02e802116860cdc57e805d86a60d240cc805d00422d3a02ec03500ba018c01d80250042228444f8a4518d62a0406780db1571018e010808880bb008403140358042021c1a481f6804f008433a4009806a009a000d0df2202009401e8003004e003420080690136000468a8d81005606840568e110d46082c18a91c71c12213c4288c870f121dbc3ea807906ba002418d815f02ce075c0d64001804a017404d84010a5a00f405680b10f1a00b43f587f50fda24ac060812b0efa1d6c28785510a9e142439c86a3043220840d08841149e001400080091c72136c108848d08c60bc46f740b199fa349401986a308f60c5442540ad8006466204dc03d000634847068d890a6a068442080090b264664721405d804a00fc01e8003001a065402e860f0342383429a88410012164c7ab8e42804f003414b80ad01361a0c0588f831e0600f4012819500ba183c0d08e0d1b72009c85240b1852e026c34180ad001a00ec012860f1c1a14d4058409b852e02b400680032202026c30780850049026e15b80ad1c1a021404d40b5a2023452059d1011c1902c66908d5904da36e204dc0250a6a003430781951ab20c94172886a808b026c0064017802e0112056c01714c502a600b8aa4814f005c12f40a5802e04d2031c01700c5028e00b80b28143005c183409d802e466a04dc017049d025e00b824c8127005c10a408b802e0522044c0171661020e00b8b1480f7005c5d140738df601cc00a810080e7005c21280d280df183c012406b8122208202fc01704b9015e00b80d280070b14165803d056e009400186db00ae35fc6e085a5220243f46f84057858a017c001805700420de2001c2c500d601bc00180e309c9000e001805f00d607d4270854922da47ec3208a3e80df017c8778011007a35fc6f88471039237e2035c05f002200f4880806a8007017c1f78011059600942a482c5007e00f415b8fc7000601ae0e48118800702b426384e102fa036425084ad03ae03fc037806b00060d8c039406f80de370a039c01716d901ae0398de08007000c037806b06c601ce6f384711af901ae20180bb00d501be6e484711af501ae5b580a503e213b45b38fcb1589000e6e18c7b1b0237847048e490b4a0c2c1b1863b03760e8400187c50f8602443a48789102e3afc8b2824b08b20a7c30780a3014222b4915405780a6152402b405f8022017c88082c5007a262476c83710042144a02fc011058a00f407789890b623b6202dc2730a51015e7a58676808f005c831803b007a003429f83f101220b3402b8307002e010c047824f1ff6011a02bc017093a167400e81fd06a60932026c017008a0032023c42d028e013201bc01707d6034c701841707f604c2012c047004a348c01b81b104d500de0128d2307f2011c01e8d5b1c1e00c46dd81b107fe01647208035036e1a6406b91930a921c043aa8188804b011c01b8fc3008e00dc0258e370a92016c02b86990086383c01286770cea1c0401089c502ee06ac0d481af052a050c23481b30df638f201bc057006e035a012c037006a36ec023803d1ab60094720405780ae016c6f6405780ae391488080371c82383c3c687ed0eb60a3c8648e1d008e00f46ad80290f62143c93d8dbb0fe221748b8804306121e84332906708de1b6c71e8e37028e0fac246917f16aa003439e8fb109e637fc04c822310d5016e047804680af00dc72091011c1e1e343f6875b051e432470e8047007a356c8c982b705c20fac39e403787ee15bc02383f11c3a00dc1438f52808f015c6918047051e390404883f713860042023cd8b00ae348c0d0802b008e383c02d87f50ee2447403c807b1c3a00242cf8e45012239048b883eb0e7a37fc1888a4f000a38dc0eb82170f55011e02383f71c81011e0238d8b00ae348c0d0802b07d2387488e877110a20cac4028e4480af017c02c83f900ad017e1fc8e0f1b160ffc720917100be391404a90b680af0a1c7078d8b07fe39048b882911b760ff41f9800d1c3a015c3d287f300b5015e2aa803300ae15646f6831b1dfe38dc23883cd0fd61fb43ab875b236a2ecc7aa843b06720d144a7405f9dc21fb43ad805f00b20a444088dba80bf066460b8ded062a293c33d8e3680b7383c6c580331dc239140488e4122e20f2a01bce4100a2383c03680911c8a14dc4208a1d0f8e00f439840258aaa00a402791711c1e1ec441d88410fd61e7c1a2880e804712648bf401989ee0404029916c802f005c00c83fb0045005e00b840d1a59008e880811702aa18a400b80230e3a17dc2fd85f518a200941ac827f1ca60fba012c0110cf6023c0398ed8804744040aa8017023607ac3a883590932400423180111992023c76c40198032005c1a3401981aa003400b849d04e9005e00b8019022e01ac0534019802e00942cd81d301ba076427582c5007e036405483750991005e2cd8117052e005c08b81dd04de25b402a8036802f045c2cd81d3023e006401b8021002e02240df8023048e455c157852314ad00de04583f507d6166c1438609006e15fc05e805a806f13ac0ec81248033045c08f859b02aa074c04580d5010600843a7857f045e02d400c80b1017200dc100805f032e127a01bc117023e020c3a7859b03a6055404580d5045e006405c831b016a23dc2bf806f050e00dc304819920020fac24c84632202))) (q (q (ReplayFast.packedGroup 6 0x214c8ae90f11dda172c08681d70c1a1b6c27284a10dae201c3b0800f0f3604ec09b86390c6e096202cc25300a2154c3ab883f03ce43343178e0909023db202ac08f007a010c002803b004a131c02987ed009a1d6c68c8e13005a154c02880551c4e15247e281750e020a1c0a0832f18fe28742bc884103e2475a02ac08f1bc637d4186801880a726bc41d8cf4809b00ec01285a3011e00f400280010fd61fbc3ab885710f21b6c0228cf51a9635441298553219a20fc240862f0c6a18ec8b68f6d1ae101163fa8779006205b201cc03b00dd00d602b800c8033006400840338bde1eec43288750c2a09942b78005052d00660008a7d0072017c5898afd0066006458b803503a20d541938a3100ca02bc02a40358076016c01980350042006458b8b1315fa0cfc0678af11f66047201ac019006601641ac4019807200640e8805303ee017c57e803b00060a840ff837f0245006602980451626020c57e8039102a006455c837f155e12744b18353067a28c4556803b0d1a0bcc2e2804d000500660228b1301062bf440a803300a61a6401d8019019e000c150849d05be00d419e837f15c500660228b1301062bf440a803300a6006451c835305be016600280648033289c38c872500321b4c649403380b22bf458980450106064c40a803913a2017401d803280bb2c5c8d2833f1372033c4eb404580b20e9c01086ac80732c4c01c84d500b2020c02f8afd008a03a412285ef204203dc8c58e7d025a20c4014852d1e3a0bb47a24045808a064a01cc08300b2017c5898afd048a3f5c0cf91ad10623c7441c883d0bde3f84660874709da07a47868f4510ea00a43bb836506ce04a41388039033a1a7c1ae87cf101d016658984d700b22c5c02e8b130472020c02f91ad03ae000457e8fd71ef6014c12888a1113e060c4fd405d95662bf402c8b171626020c26b81d70076017402c8b1700c2014c0fb406195fa2c4c11c808300be135c8d6883d0fce200202ec81500e200ce019805b8542000a02cc69919622bf402d805916261a6411c808300be135c8d6883d0fce075c030806700ba1c32033cafd00ce033c3f0406781062c4c438837d019e03145714061800226d202ec379033e226444d81b51565016e0eb8b1309ae017c1ce80ca80b30cfc57e404d84ae09542ff4045804207da001c003059901060218605020a41fc076887f20e900e62f780e9075604cc01c403f813a0d24124403380a62762015c001015100160158095000a0532017c1fd06920072015c0590056053424e8093069e017a015c0970299004e1ab801c800b07f400e834900bd000615b800123260014880803b004a00f400981b1008a0042009c001007a00ec012807b000a01b40098001056e00ec8c98025011e02ac051401380760094000803d00f6351c15b9193000a440479180d10026010c030855d033206a40d7870b011e3b5c420805101120fac026400580020adc83140018076001401f82b7000214fc1314001800a00bc019802500560aec0008005220208b42fe8dc31a16371429a805103422102019c02500560aec0008005007e0adc1fc83fd001a00bc10f85fd1b8637346e28033008100be143805c8057000401282b71afe37cc6fe855300560fe41fe8df10b1e00cc22780a118fd00ae6fe852d1a26019c02881a1220221046f84001800a0fcc01583eb07e2019c000402b800a009415d83f3007e0adc1f583f10002087c43b4005804a016c048802f01120fcc03d806d034200ac04d8d591a9a14b418883eb07d20034791860f107603043fa839f0009026e01283f300f601b415f8dfd0a5a009403d83eb07d24b045e38f22805f0094048805b056e026c01782bf230233d42a983f907fa3644791800d0c1e31fc2278287101a3ff2017c09b056e35346fe8d13005e154c1fc83fd1e46163c61c844f01430a1c351880d1c01026e012805100da06840508dfd0a5a081492c8841013502860d0806d00a200948c0852d040a183c420800d01370fd479140919afe0afc69f406d80da47dc033405b8026009415b868107e20fdc6c88f230a6a01ec04483cb0fea1dc405083f11b660fec006805b034212a410d82891a8902266a882bf1be5021e61a811880b701b405083fb07e2175c9578db300ed004e04382b71a8e15243588091237a416c131829700260b6c35284f70b72016c4a84087804a440415b849d002201142ce8178808f0fec023407f882e10fa022c5bf00fe0adc6a3807b07e60ff416e804480ff16fc791802d00fe11d4237808700c201b4047804301a202246a68d571aaa05c406f8388811316fc6a382b70e0a0edc15f80a71bea377c6fe89af0b46027c12986350fea1fcc3cd87790aa6030c6f983eb258101fe6ae82bf1c0101ee67a82bf1a25018e087808a80c3018401d82b71536018403d816080c3008403082b701ba00ec2a482630026416c8de8d470df6005482e81010562024461b406180420adc03f80dd02e60fd403180610021018e03182b70042053a043c061057e262203fc00d00be018e031802102ad018e03182b71042466469f8015004207f41a8807e80f70adc09c4063804205ca02ec0030f6900d60108035174a316401ac021006a2e7c1a48b2e806b00d4010805d00c62bf41a68a5b00f610f4006807d10623c741fe859d00f630fc453907915ad) (ReplayFast.packedGroup 5 0x1274015800100ea0024009800f03c6002c0ef401380022a4c0058aaa801f10f47568032801300740048adb00170d2c00c4009893a07f41a48018800f001c005803b034e002400586db0086001402385491f8a27c433a916d02ea082414b80570d62007c00d80fd02ce13da004c00b007a0014004800700760034012806f01164b3437492c08017440401e800500120004005803b001a00948b8806f0116142c08388590fe6014a005c04307d600ec00580572186010c0a392690096001c00081a9035e008c45b84b703aa1b0c001835a801700f402180050012001c000803b004a002c68f8d151a3a33d42348031135e435c3f8851510ba3a7c69283b3003234441828d128017001c01e803b004a0fac02180090002002c70c8e031c2e11a4147878d1f321fc428685150b4221742298e9f0d32387c2a483b3089a27ba005c03b004a0024002803d07d645c4005860b086a01440048553007645c4147800f08a6004c420400f80120a3c0288553007645c401e8025000231ec6a78e090052003c424884f109a1d5c3b788571db6432c03c80770b963b5407581810346145c040400f800e382c004828f007645c4021914b06561a647088549004e293400c8b09041e0d2c0a8400b8002142c42c88550fe61d6c0298d151c060a3c4014009808e023c6f5804700320c146fe4007808e000401d8025000a00f4047800f001a002400380390a5a004400583c700a610043f687ef00d21d6c42b850b0b8e14342ba85770cb20a1c7e280491a4a19f403f400b801644046a7400b800a02d401c8062800f00ec01e800f001a0014023808f004a35646f58325016600f46ac80051a42000429a886b00a6001c00587eb04362874095834d050e0d0419a8fc51c85003e880808f007a001401d8025008e00040078d211c1a35646f5802d0a6a014c02287eb1c4a1d5c1f580570502004470d8417084a38d4237805107b6390c0f3854d0a92042435586b1013204ba007c03b220245c4047803d0086001401283eb001e015c2598281084a109c45b804d1a2a353c01b8df100521fec1748dc322be0b0c9468bbf008207e41bc404d80ae109420b8011007644048b88005004a014c3f587ef0eae013468b8d1d0aa60f5c23784811a4a127c0398144809b015c2128417002200ec8809171004a00b476d8df31c2e3544174846f1b8a387c05b854900e60514078400f807645c401e8005004a052c007805500a61fac02687571a323b6c70940559c0a34546a78e030b46027c204400f829600ec8b8808f007a0014012800100aa31ec7028d151a9e380c6f085a30052027c2a980510836107412980590ee6)) (q (ReplayFast.packedGroup 3 0x40078287000a3eec24e80030036001a001c00300150026001879c800f21f4001c00300320016003806a8007001c00c91010006003400a80090a9219e432081030d4a0014008811922ae023401f8034801b208400c4009893a000e003800f003239bc12b81990006208417b816b0042042c0094003800e003c04280191cde025412b800913de005c00683f50006208400e8109010d002e167800a8013033c004401d986e002200dc26f0011004e00c8e6f050e1f84052801715d203a48fc85ef00fa39f407b812d106214b40148f1d10ea013c2aa80790ece1dc43cf8851101e0ce42bc400f805e0062005c001145a) (ReplayFast.packedGroup 0 0x6000400440038032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26144 : (runProg 6 (evenMask 217) (s26144,get4 s26144 0) p26144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h38 h82 h88 h90 h94 h96 h100 h102 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z719,(R (R Z5141 u96 96) u106 106),Z719,Z719⟩,⟨(R u100 Z1867 100),Z5960,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u127 Z2849 127),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z175,Z3878,Z175,Z175⟩,⟨(R Z966 u81 81),(R Z5339 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2189,(R (R Z6366 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z7839,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4838 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5536 u90 90) u96 96),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2476 u44 44),Z6738,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3224⟩,⟨⟨(R u15 Z519 15),(R Z4977 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1505,(R (R (R Z5722 u38 38) u96 96) u102 102),Z1505,Z1505⟩,⟨(R u100 Z2679 100),(R (R Z7085 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z749 79),(R (R Z5174 u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2002,Z6108,Z2002,Z2002⟩,⟨Z2899,(R (R Z7539 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z206 1),(R Z4419 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1051,(R (R Z5385 u38 38) u102 102),Z1051,Z1051⟩,⟨Z2295,(R Z6408 u94 94),Z2295,Z2295⟩,Z3082⟩,⟨⟨(R Z400 u88 88),(R (R Z4873 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u28 Z1350 28),(R Z5565 u90 90),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u113 Z2530 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u28 Z579 28),(R (R Z5021 u38 38) u102 102),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1521,(R Z5750 u96 96),Z1521,Z1521⟩,⟨Z2700,Z7157,Z2700,Z2700⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z766 15),(R (R Z5231 u90 90) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z2062 100),Z6244,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u113 Z2946 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z268,(R Z4744 u106 106),Z268,Z268⟩,⟨(R Z1100 u24 24),Z5441,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2344,Z6556,Z2344,Z2344⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z434 65),Z4906,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1402 28),(R Z5606 u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u113 Z2572 113),Z6891,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z630 15),(R (R Z5064 u38 38) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5804 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2768,(R (R (R Z7400 u24 24) u88 88) u94 94),Z2768,Z2768⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R (R Z5281 u38 38) u102 102) u112 112),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z2131 u106 106),Z6312,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2984,(R Z7717 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R Z299 u102 102),Z4797,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1176 u88 88),Z5508,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6640,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,Z3191⟩,⟨⟨Z481,(R (R Z4943 u38 38) u102 102),Z481,Z481⟩,⟨Z1447,(R Z5660 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2624 113),(R Z6988 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3326⟩,⟨⟨Z688,(R (R Z5108 u90 90) u106 106),Z688,Z688⟩,⟨(R u100 Z1797 100),(R Z5833 u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2803 u102 102),(R (R Z7491 u24 24) u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z723 u94 94),(R Z5146 u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1894 u38 38),(R (R Z5976 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,(R (R Z7525 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z181,Z3884,Z181,Z181⟩,⟨(R u28 Z978 28),Z5350,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2212 u44 44),(R (R Z6373 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3049 127)⟩,⟨⟨Z353,(R Z4851 u96 96),Z353,Z353⟩,⟨(R u28 Z1292 28),(R (R Z5540 u90 90) u96 96),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u49 Z2509 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u79 Z539 79),(R Z4984 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1509,(R (R Z5728 u96 96) u112 112),Z1509,Z1509⟩,⟨(R u100 Z2683 100),(R (R Z7092 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z753 79),(R Z5194 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2015,(R Z6128 u94 94),Z2015,Z2015⟩,⟨(R Z2909 u88 88),(R (R Z7546 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4537 u96 96) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1058,(R (R Z5389 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2312,Z6438,Z2312,Z2312⟩,Z3099⟩,⟨⟨(R Z404 u88 88),Z4877,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1382,(R (R Z5573 u90 90) u112 112),Z1382,Z1382⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6814,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u108 Z595 108),(R (R Z5027 u38 38) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5790 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z7167,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨(R u79 Z786 79),(R Z5236 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,Z6264,Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z7591,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z275,(R Z4757 u96 96),Z275,Z275⟩,⟨Z1112,(R Z5456 u96 96),Z1112,Z1112⟩,⟨Z2349,Z6572,Z2349,Z2349⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z446 65),Z4913,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1406 28),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6945,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z647 79),Z5076,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5810 u38 38) u102 102),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2777 u38 38),(R (R Z7405 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z938,Z5290,Z938,Z938⟩,⟨Z2141,Z6328,Z2141,Z2141⟩,⟨Z2990,Z7744,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z308 15),(R Z4814 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R (R Z5514 u90 90) u106 106),Z1235,Z1235⟩,⟨(R (R Z2399 u102 102) u106 106),Z6672,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3197⟩,⟨⟨Z485,(R (R Z4957 u38 38) u102 102),Z485,Z485⟩,⟨Z1464,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1464,Z1464⟩,⟨(R u113 Z2635 113),Z7008,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3352⟩,⟨⟨Z692,(R Z5116 u96 96),Z692,Z692⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5844 u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2808 63),(R (R Z7497 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R (R Z5159 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1920 u102 102),Z6000,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2882 u24 24),(R (R Z7530 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4079 u96 96),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u82 Z999 82),(R (R Z5366 u96 96) u106 106),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u108 Z2219 108),(R (R Z6386 u24 24) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z376 u24 24),(R (R Z4855 u96 96) u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u28 Z1300 28),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u49 Z2516 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z4993 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1513,(R (R (R Z5734 u96 96) u106 106) u112 112),Z1513,Z1513⟩,⟨(R u100 Z2687 100),(R Z7118 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z758,(R Z5208 u90 90),Z758,Z758⟩,⟨Z2028,Z6144,Z2028,Z2028⟩,⟨(R u49 Z2914 49),(R (R Z7551 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4616 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1072 u81 81),(R (R Z5420 u90 90) u96 96),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2329,(R Z6500 u94 94),Z2329,Z2329⟩,(R u108 Z3109 108)⟩,⟨⟨(R u1 Z411 1),(R Z4884 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1392 u92 92),(R Z5585 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2544 49),Z6855,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u108 Z606 108),(R (R Z5038 u106 106) u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5794 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2733 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5247 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,Z6284,Z2095,Z2095⟩,⟨Z2965,(R Z7689 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z285,Z4767,Z285,Z285⟩,⟨Z1141,(R (R Z5460 u96 96) u112 112),Z1141,Z1141⟩,⟨Z2355,Z6596,Z2355,Z2355⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z452 65),Z4924,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 Z1410 28),(R Z5636 u106 106),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u49 Z2596 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z658 79),(R Z5088 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5814 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2783,(R (R Z7410 u24 24) u88 88),Z2783,Z2783⟩,Z3582⟩⟩,⟨⟨⟨Z152,Z3854,Z152,Z152⟩,⟨Z949,Z5312,Z949,Z949⟩,⟨Z2145,Z6348,Z2145,Z2145⟩,⟨(R Z3012 u106 106),Z7763,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4822 u90 90) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1260,(R Z5520 u90 90),Z1260,Z1260⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6712,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3203⟩,⟨⟨(R Z507 u106 106),(R (R Z4968 u90 90) u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1495 u94 94),(R (R Z5679 u38 38) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2652,Z7026,Z2652,Z2652⟩,Z3359⟩,⟨⟨Z702,(R Z5127 u96 96),Z702,Z702⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5869 u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u63 Z2820 63),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z745 79),(R (R Z5163 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1978,(R (R Z6046 u24 24) u88 88),Z1978,Z1978⟩,⟨Z2886,(R (R Z7535 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z194,(R (R (R Z4385 u38 38) u90 90) u102 102),Z194,Z194⟩,⟨Z1023,(R Z5372 u96 96),Z1023,Z1023⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6394 u24 24) u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3071⟩,⟨⟨Z380,(R (R Z4868 u38 38) u102 102),Z380,Z380⟩,⟨(R Z1313 u18 18),(R (R (R Z5558 u38 38) u90 90) u102 102),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u49 Z2524 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3248 127)⟩,⟨⟨Z565,(R (R Z5008 u96 96) u112 112),Z565,Z565⟩,⟨Z1517,(R (R Z5743 u96 96) u112 112),Z1517,Z1517⟩,⟨Z2691,Z7134,Z2691,Z2691⟩,Z3464⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3762,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z762 15),(R Z5223 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2039,Z6168,Z2039,Z2039⟩,⟨(R u49 Z2930 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z244,Z4733,Z244,Z244⟩,⟨Z1084,(R Z5430 u90 90),Z1084,Z1084⟩,⟨Z2340,Z6536,Z2340,Z2340⟩,Z3124⟩,⟨⟨(R u1 Z421 1),Z4895,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u28 Z1398 28),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u113 Z2568 113),Z6870,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z619 15),(R Z5059 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z906 82),(R Z5266 u96 96),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2109,(R (R Z6296 u24 24) u88 88),Z2109,Z2109⟩,⟨Z2977,(R Z7705 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R Z295 u102 102),Z4784,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1155,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1155,Z1155⟩,⟨Z2364,Z6616,Z2364,Z2364⟩,(R u127 Z3166 127)⟩,⟨⟨Z472,Z4935,Z472,Z472⟩,⟨(R u28 Z1414 28),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2610 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3319⟩,⟨⟨Z677,(R Z5103 u90 90),Z677,Z677⟩,⟨(R Z1787 u36 36),(R Z5818 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2794,Z7470,Z2794,Z2794⟩,Z3598⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3868,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z960,(R Z5328 u90 90),Z960,Z960⟩,⟨Z2155,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2155,Z2155⟩,⟨(R (R Z3016 u90 90) u106 106),Z7768,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4827 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,(R (R Z5528 u90 90) u112 112),Z1280,Z1280⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6727,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3214⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4973 u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1501,(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),Z1501,Z1501⟩,⟨(R Z2671 u36 36),(R (R Z7054 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3380⟩,⟨⟨Z710,Z5136,Z710,Z710⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5918,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2840 127),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z720 u94 94),(R Z5143 u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1871,Z5968,Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R (R Z7522 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u100 Z176 100),Z3880,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z967 u81 81),Z5340,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2203,(R (R Z6368 u24 24) u88 88),Z2203,Z2203⟩,⟨(R u63 Z3031 63),Z7852,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4840 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1287 u81 81),(R (R Z5537 u90 90) u96 96),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2477 u44 44),Z6742,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u15 Z524 15),(R Z4978 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1506,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1506,Z1506⟩,⟨Z2680,(R (R Z7088 u24 24) u88 88),Z2680,Z2680⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z750 79),(R Z5177 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2003,(R (R Z6114 u24 24) u88 88),Z2003,Z2003⟩,⟨Z2906,(R (R Z7542 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1052,(R (R (R Z5386 u38 38) u102 102) u112 112),Z1052,Z1052⟩,⟨Z2300,Z6412,Z2300,Z2300⟩,(R u28 Z3086 28)⟩,⟨⟨Z401,(R (R Z4874 u38 38) u102 102),Z401,Z401⟩,⟨(R u28 Z1351 28),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u113 Z2531 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u28 Z582 28),(R (R (R Z5022 u38 38) u102 102) u106 106),(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1525,(R Z5751 u96 96),Z1525,Z1525⟩,⟨(R u49 Z2706 49),Z7159,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3769,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z767 15),(R Z5232 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z2063 100),(R Z6252 u94 94),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u113 Z2947 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4747 u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5443 u96 96),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2345,Z6558,Z2345,Z2345⟩,(R u63 Z3137 63)⟩,⟨⟨(R u65 Z437 65),(R Z4907 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1403 28),(R Z5607 u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u113 Z2573 113),Z6894,(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z634 15),Z5071,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5806 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2774 u38 38),(R (R Z7401 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z5282 u38 38) u102 102),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R Z2133 u106 106),Z6316,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2986,(R Z7719 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z300,(R Z4799 u90 90),Z300,Z300⟩,⟨(R Z1177 u88 88),(R Z5509 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6652,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,Z3194⟩,⟨⟨Z482,(R Z4952 u90 90),Z482,Z482⟩,⟨Z1452,(R Z5661 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2632 113),Z6994,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3327⟩,⟨⟨Z689,(R (R Z5111 u90 90) u112 112),Z689,Z689⟩,⟨(R u100 Z1798 100),Z5835,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2804 u102 102),(R (R Z7493 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z728 15),(R Z5147 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),(R Z5988 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2860,(R (R Z7527 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u100 Z182 100),Z3885,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u28 Z979 28),(R (R Z5354 u38 38) u102 102),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2214 u44 44),(R (R Z6376 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3050 127)⟩,⟨⟨Z354,(R (R Z4852 u96 96) u106 106),Z354,Z354⟩,⟨Z1294,(R (R Z5541 u90 90) u96 96),Z1294,Z1294⟩,⟨(R u49 Z2510 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u79 Z543 79),Z4988,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,(R Z5731 u96 96),Z1510,Z1510⟩,⟨Z2684,(R (R Z7093 u24 24) u88 88),Z2684,Z2684⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z754 79),(R Z5197 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2024,Z6132,Z2024,Z2024⟩,⟨(R Z2910 u88 88),(R (R Z7548 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4539 u96 96) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1063,(R Z5413 u112 112),Z1063,Z1063⟩,⟨Z2318,Z6444,Z2318,Z2318⟩,(R u108 Z3100 108)⟩,⟨⟨(R Z405 u88 88),Z4878,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1388 u92 92),(R (R Z5577 u90 90) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2541,(R Z6835 u94 94),Z2541,Z2541⟩,(R u127 Z3257 127)⟩,⟨⟨(R u108 Z600 108),(R (R Z5028 u38 38) u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5791 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),Z7169,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z789 79),(R (R Z5238 u38 38) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2084,Z6268,Z2084,Z2084⟩,⟨(R u113 Z2956 113),Z7593,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z276,(R Z4761 u106 106),Z276,Z276⟩,⟨(R u82 Z1121 82),(R (R Z5457 u96 96) u106 106),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2351,Z6576,Z2351,Z2351⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z447 65),(R Z4917 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 Z1407 28),(R (R Z5622 u38 38) u102 102),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6946 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z648 79),(R Z5077 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5811 u38 38) u102 102) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z7407 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3843,Z139,Z139⟩,⟨Z940,(R Z5296 u106 106),Z940,Z940⟩,⟨Z2142,Z6336,Z2142,Z2142⟩,⟨Z2991,Z7755,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4815 u90 90) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1254,(R (R Z5517 u90 90) u112 112),Z1254,Z1254⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6696,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,Z3198⟩,⟨⟨Z486,Z4964,Z486,Z486⟩,⟨Z1470,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2636 113),Z7015,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3353⟩,⟨⟨Z693,(R (R Z5118 u38 38) u102 102),Z693,Z693⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5845 u106 106),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z2811 63),(R (R Z7498 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R (R Z5160 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1922 u102 102),Z6008,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2883 u24 24),(R (R Z7531 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4088 u38 38) u102 102),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u82 Z1000 82),(R (R Z5369 u96 96) u112 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u108 Z2223 108),(R (R Z6388 u24 24) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z377 u24 24),(R Z4856 u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u28 Z1301 28),(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u49 Z2517 49),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z555 79),Z5001,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1514,(R (R Z5736 u96 96) u106 106),Z1514,Z1514⟩,⟨Z2688,(R Z7121 u94 94),Z2688,Z2688⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z759 15),(R Z5211 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,Z6148,Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R (R Z7553 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4617 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1074 u81 81),(R (R (R Z5422 u38 38) u90 90) u102 102),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2330,(R Z6520 u94 94),Z2330,Z2330⟩,(R u108 Z3111 108)⟩,⟨⟨(R u1 Z414 1),(R Z4886 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1395 28),(R Z5587 u96 96),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u49 Z2546 49),Z6859,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u108 Z609 108),(R Z5039 u106 106),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u28 Z1618 28),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u113 Z2738 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5257,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2096,Z6288,Z2096,Z2096⟩,⟨Z2966,(R Z7691 u94 94),Z2966,Z2966⟩⟩,⟨⟨Z287,(R Z4770 u90 90),Z287,Z287⟩,⟨(R Z1150 u24 24),(R Z5461 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2358,Z6600,Z2358,Z2358⟩,(R u127 Z3163 127)⟩,⟨⟨Z455,(R Z4926 u96 96),Z455,Z455⟩,⟨(R u28 Z1411 28),(R Z5648 u112 112),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u49 Z2597 49),(R (R Z6952 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u79 Z659 79),(R Z5091 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,(R (R Z5815 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2788,(R Z7440 u94 94),Z2788,Z2788⟩,Z3585⟩⟩,⟨⟨⟨Z158,Z3860,Z158,Z158⟩,⟨Z950,(R Z5313 u90 90),Z950,Z950⟩,⟨Z2146,(R (R Z6350 u24 24) u88 88),Z2146,Z2146⟩,⟨(R Z3013 u90 90),Z7765,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4823 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,(R (R Z5521 u90 90) u96 96),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6713,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3208⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R Z4970 u38 38) u90 90) u102 102),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1496 u94 94),Z5706,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2665,Z7031,Z2665,Z2665⟩,Z3372⟩,⟨⟨Z704,(R (R Z5129 u38 38) u102 102),Z704,Z704⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5871 u112 112),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z2826 63),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z746 79),(R (R Z5164 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1989,(R (R Z6048 u24 24) u88 88),Z1989,Z1989⟩,⟨Z2888,(R (R Z7536 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4387 u38 38) u90 90) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1025,(R (R Z5382 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u108 Z2278 108),(R (R Z6396 u24 24) u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3073⟩,⟨⟨Z383,(R (R (R Z4869 u38 38) u102 102) u106 106),Z383,Z383⟩,⟨Z1341,(R (R Z5559 u90 90) u106 106),Z1341,Z1341⟩,⟨(R u113 Z2525 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u28 Z568 28),(R Z5009 u96 96),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1518,(R Z5746 u96 96),Z1518,Z1518⟩,⟨(R u100 Z2692 100),Z7136,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z763 15),(R (R Z5224 u90 90) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2040,Z6236,Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R (R Z7561 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,(R Z4737 u90 90),Z247,Z247⟩,⟨Z1085,Z5431,Z1085,Z1085⟩,⟨Z2341,Z6540,Z2341,Z2341⟩,(R u63 Z3125 63)⟩,⟨⟨(R u1 Z423 1),(R Z4899 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u28 Z1399 28),(R (R Z5601 u96 96) u106 106),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u113 Z2569 113),Z6873,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z620 15),Z5060,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z5267 u96 96),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z2121,(R Z6306 u94 94),Z2121,Z2121⟩,⟨Z2978,(R Z7708 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R Z296 u102 102),(R Z4788 u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1168,(R (R Z5479 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2367,Z6624,Z2367,Z2367⟩,Z3177⟩,⟨⟨Z475,Z4937,Z475,Z475⟩,⟨(R u28 Z1415 28),(R (R Z5656 u96 96) u106 106),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u113 Z2621 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3320⟩,⟨⟨Z679,(R (R Z5104 u90 90) u96 96),Z679,Z679⟩,⟨(R Z1788 u36 36),(R Z5821 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2797,Z7483,Z2797,Z2797⟩,Z3604⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3873,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z961,(R (R Z5329 u90 90) u96 96),Z961,Z961⟩,⟨Z2156,(R (R Z6361 u24 24) u88 88),Z2156,Z2156⟩,⟨(R (R Z3017 u90 90) u106 106),Z7799,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4829 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5531 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6730,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3215⟩,⟨⟨(R u15 Z513 15),(R Z4974 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1502,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1502,Z1502⟩,⟨(R Z2672 u36 36),(R (R Z7068 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3392⟩,⟨⟨Z712,Z5137,Z712,Z712⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5922,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u127 Z2841 127),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z721 u94 94),(R (R Z5144 u96 96) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1885,Z5972,Z1885,Z1885⟩,⟨(R u127 Z2852 127),(R (R Z7523 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u100 Z177 100),Z3881,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z969 u81 81),(R Z5341 u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2204,(R (R Z6370 u24 24) u88 88),Z2204,Z2204⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 Z346 79),Z4848,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u28 Z1289 28),(R (R (R Z5538 u90 90) u96 96) u112 112),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2478,Z6744,Z2478,Z2478⟩,(R Z3226 u94 94)⟩,⟨⟨(R u15 Z525 15),(R Z4980 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1507,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1507,Z1507⟩,⟨(R u100 Z2681 100),(R (R Z7089 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3413⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3722,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z751 79),Z5191,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2006,(R (R Z6116 u24 24) u88 88),Z2006,Z2006⟩,⟨(R Z2907 u88 88),(R (R Z7543 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1053,(R (R Z5387 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2302,Z6424,Z2302,Z2302⟩,(R u28 Z3089 28)⟩,⟨⟨(R Z402 u88 88),(R (R Z4875 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1367,(R (R Z5569 u90 90) u106 106),Z1367,Z1367⟩,⟨(R u113 Z2534 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5025 u38 38) u102 102) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5752 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),Z7160,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z768 15),(R Z5234 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z2075 100),Z6256,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2952 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4754 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u82 Z1108 82),(R (R Z5445 u38 38) u102 102),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2347,Z6564,Z2347,Z2347⟩,(R u63 Z3138 63)⟩,⟨⟨(R u65 Z440 65),(R Z4910 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1404 28),(R (R Z5617 u38 38) u102 102),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6918 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z645 79),Z5072,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2775,(R (R Z7402 u24 24) u88 88),Z2775,Z2775⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z917,(R (R Z5283 u38 38) u102 102),Z917,Z917⟩,⟨(R Z2134 u106 106),Z6320,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2987,(R Z7729 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z302 15),(R Z4802 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1179 u88 88),(R (R Z5510 u90 90) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6660,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3195⟩,⟨⟨Z483,Z4954,Z483,Z483⟩,⟨Z1455,(R Z5662 u96 96),Z1455,Z1455⟩,⟨(R u113 Z2633 113),Z6997,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3328⟩,⟨⟨Z690,(R Z5112 u90 90),Z690,Z690⟩,⟨(R u100 Z1799 100),Z5837,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2805 u102 102),(R (R Z7494 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3686,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u15 Z732 15),(R (R Z5157 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),Z5992,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2870,(R (R Z7528 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u100 Z183 100),Z3886,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z980,(R Z5356 u106 106),Z980,Z980⟩,⟨(R u108 Z2217 108),(R (R Z6378 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3051 127)⟩,⟨⟨Z364,(R Z4853 u96 96),Z364,Z364⟩,⟨Z1295,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1295,Z1295⟩,⟨(R u49 Z2514 49),Z6789,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z544 79),Z4989,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1511,(R (R Z5732 u96 96) u106 106),Z1511,Z1511⟩,⟨(R u100 Z2685 100),(R (R Z7094 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z755 79),(R (R Z5199 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2025,Z6136,Z2025,Z2025⟩,⟨(R Z2911 u88 88),(R (R Z7549 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1070 u81 81),(R Z5418 u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2326,Z6448,Z2326,Z2326⟩,(R u108 Z3105 108)⟩,⟨⟨Z406,(R Z4879 u112 112),Z406,Z406⟩,⟨(R Z1389 u92 92),(R (R Z5581 u90 90) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2542 49),Z6842,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3258 127)⟩,⟨⟨Z602,(R Z5029 u106 106),Z602,Z602⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2731 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3795,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5240 u106 106),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z2087,Z6272,Z2087,Z2087⟩,⟨(R u113 Z2958 113),Z7614,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z281,Z4763,Z281,Z281⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5458 u96 96),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2352,Z6580,Z2352,Z2352⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z449 65),Z4918,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1408 28),(R (R Z5623 u38 38) u102 102),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2594,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2594,Z2594⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5079 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1736 u36 36),(R (R (R Z5812 u38 38) u102 102) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2779 u38 38),(R (R Z7408 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3579⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨Z941,(R Z5297 u106 106),Z941,Z941⟩,⟨Z2143,Z6338,Z2143,Z2143⟩,⟨Z2992,Z7756,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1256,(R Z5518 u90 90),Z1256,Z1256⟩,⟨Z2401,Z6700,Z2401,Z2401⟩,Z3200⟩,⟨⟨Z496,(R Z4966 u90 90),Z496,Z496⟩,⟨Z1490,(R (R Z5677 u38 38) u102 102),Z1490,Z1490⟩,⟨Z2645,Z7018,Z2645,Z2645⟩,Z3355⟩,⟨⟨Z694,(R Z5123 u112 112),Z694,Z694⟩,⟨(R u100 Z1850 100),(R (R Z5848 u106 106) u112 112),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u63 Z2814 63),(R (R Z7499 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z743 79),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,Z6024,Z1923,Z1923⟩,⟨(R Z2884 u24 24),(R (R Z7532 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4133 u90 90),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u82 Z1012 82),(R Z5370 u96 96),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2241,(R (R Z6390 u24 24) u88 88),Z2241,Z2241⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z378 u24 24),(R Z4857 u96 96),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u28 Z1304 28),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u49 Z2518 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3245 63)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5003 u38 38) u96 96) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1515,(R (R Z5737 u96 96) u106 106),Z1515,Z1515⟩,⟨(R u100 Z2689 100),Z7131,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z760 15),Z5214,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2030,Z6156,Z2030,Z2030⟩,⟨(R u49 Z2921 49),(R (R Z7554 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4621 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1075 u81 81),(R (R Z5427 u90 90) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2338,(R Z6522 u94 94),Z2338,Z2338⟩,(R u108 Z3114 108)⟩,⟨⟨(R u1 Z415 1),(R Z4887 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u28 Z1396 28),(R Z5594 u112 112),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u49 Z2547 49),Z6862,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3262 127)⟩,⟨⟨(R Z612 u92 92),(R Z5040 u106 106),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1630 u24 24),(R (R (R Z5797 u38 38) u102 102) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2739 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3811,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z902 82),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2107,Z6292,Z2107,Z2107⟩,⟨Z2968,(R Z7693 u94 94),Z2968,Z2968⟩⟩,⟨⟨Z290,(R (R Z4775 u38 38) u102 102),Z290,Z290⟩,⟨(R Z1153 u24 24),(R Z5462 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2360,Z6604,Z2360,Z2360⟩,(R u127 Z3164 127)⟩,⟨⟨Z459,(R (R Z4928 u38 38) u102 102),Z459,Z459⟩,⟨(R u28 Z1412 28),Z5650,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u49 Z2598 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3317⟩,⟨⟨(R u79 Z660 79),Z5094,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1783,(R (R Z5816 u38 38) u102 102),Z1783,Z1783⟩,⟨Z2790,Z7449,Z2790,Z2790⟩,Z3587⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3861,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z951,Z5319,Z951,Z951⟩,⟨Z2153,(R (R Z6352 u24 24) u88 88),Z2153,Z2153⟩,⟨(R (R Z3014 u90 90) u106 106),Z7766,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4825 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1274,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6717 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3209⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4971 u90 90),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1497 u94 94),Z5707,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2668 u36 36),Z7035,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3375⟩,⟨⟨Z706,(R Z5134 u112 112),Z706,Z706⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5882,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 Z2834 127),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z747 79),Z5166,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1990,Z6068,Z1990,Z1990⟩,⟨Z2896,(R (R Z7537 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1046,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1046,Z1046⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6398 u24 24) u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u28 Z3075 28)⟩,⟨⟨Z390,(R (R Z4871 u38 38) u102 102),Z390,Z390⟩,⟨(R u28 Z1343 28),(R (R Z5562 u90 90) u112 112),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u113 Z2526 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u28 Z573 28),(R Z5010 u96 96),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1519,(R (R Z5748 u96 96) u112 112),Z1519,Z1519⟩,⟨(R u100 Z2693 100),Z7141,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z764 15),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2050,(R (R Z6238 u24 24) u88 88),Z2050,Z2050⟩,⟨(R u113 Z2940 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z249,(R Z4740 u96 96),Z249,Z249⟩,⟨Z1086,(R Z5432 u96 96),Z1086,Z1086⟩,⟨Z2342,Z6544,Z2342,Z2342⟩,(R u63 Z3126 63)⟩,⟨⟨(R u1 Z424 1),Z4901,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u28 Z1400 28),(R (R Z5604 u96 96) u112 112),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u113 Z2570 113),Z6882,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z621 15),Z5061,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R (R Z7319 u24 24) u88 88),Z2750,Z2750⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z5277 u38 38) u102 102),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z2125,(R Z6308 u94 94),Z2125,Z2125⟩,⟨Z2979,(R Z7712 u94 94),Z2979,Z2979⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4790 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1171,(R Z5484 u112 112),Z1171,Z1171⟩,⟨(R Z2373 u38 38),Z6628,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3185⟩,⟨⟨Z478,(R Z4938 u90 90),Z478,Z478⟩,⟨(R u28 Z1418 28),(R Z5658 u96 96),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u113 Z2622 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3321⟩,⟨⟨Z683,(R (R (R Z5106 u38 38) u90 90) u102 102),Z683,Z683⟩,⟨(R Z1789 u36 36),(R Z5824 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2800 u102 102),Z7488,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3613⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3874,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z964 u81 81),(R (R (R Z5331 u38 38) u90 90) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2159 u44 44),(R (R Z6362 u24 24) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3019 63),Z7819,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4831 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2469,(R (R Z6734 u24 24) u88 88),Z2469,Z2469⟩,Z3217⟩,⟨⟨(R u15 Z517 15),(R (R Z4975 u90 90) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1503,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1503,Z1503⟩,⟨(R Z2673 u36 36),(R (R Z7082 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3395⟩,⟨⟨Z715,(R (R (R Z5139 u38 38) u96 96) u102 102),Z715,Z715⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5938,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u127 Z2846 127),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3670,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z722 u94 94),(R Z5145 u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1891,(R (R Z5974 u24 24) u88 88),Z1891,Z1891⟩,⟨Z2855,(R (R Z7524 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z179,Z3882,Z179,Z179⟩,⟨Z970,(R (R Z5343 u38 38) u102 102),Z970,Z970⟩,⟨(R Z2210 u44 44),(R (R Z6372 u24 24) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3045 127)⟩,⟨⟨Z349,(R (R (R Z4850 u38 38) u96 96) u102 102),Z349,Z349⟩,⟨(R u28 Z1291 28),(R (R Z5539 u90 90) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2479 u44 44),Z6747,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u15 Z531 15),(R (R Z4982 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1508,(R (R Z5725 u96 96) u106 106),Z1508,Z1508⟩,⟨Z2682,(R (R Z7091 u24 24) u88 88),Z2682,Z2682⟩,Z3417⟩⟩,⟨⟨⟨Z35,Z3724,Z35,Z35⟩,⟨(R u79 Z752 79),Z5192,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2007,Z6120,Z2007,Z2007⟩,⟨(R Z2908 u88 88),(R (R Z7545 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1057,(R (R Z5388 u38 38) u102 102),Z1057,Z1057⟩,⟨Z2303,Z6428,Z2303,Z2303⟩,(R Z3092 u44 44)⟩,⟨⟨(R Z403 u88 88),(R Z4876 u106 106),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1381,(R (R Z5571 u90 90) u106 106),Z1381,Z1381⟩,⟨(R u113 Z2537 113),Z6812,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3255 127)⟩,⟨⟨Z593,(R (R Z5026 u38 38) u102 102),Z593,Z593⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2712 49),Z7162,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3774,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z785 79),Z5235,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6260,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2953 113),(R Z7581 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4755,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u82 Z1109 82),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2348,Z6568,Z2348,Z2348⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z4912 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 Z1405 28),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u113 Z2575 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z646 79),(R Z5074 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R (R Z5808 u38 38) u102 102),Z1712,Z1712⟩,⟨(R Z2776 u38 38),(R (R Z7404 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z935,(R (R Z5284 u38 38) u102 102),Z935,Z935⟩,⟨Z2135,Z6326,Z2135,Z2135⟩,⟨Z2989,Z7733,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z305 15),(R Z4813 u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1180 u88 88),(R (R (R Z5512 u38 38) u90 90) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6668,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3196⟩,⟨⟨Z484,(R Z4955 u96 96),Z484,Z484⟩,⟨Z1456,(R (R Z5672 u38 38) u102 102),Z1456,Z1456⟩,⟨(R u113 Z2634 113),Z7000,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3351⟩,⟨⟨Z691,(R Z5114 u90 90),Z691,Z691⟩,⟨Z1817,(R Z5841 u106 106),Z1817,Z1817⟩,⟨Z2806,(R (R Z7495 u24 24) u88 88),Z2806,Z2806⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),Z5996,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2871,(R (R Z7529 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z184,(R Z4077 u96 96),Z184,Z184⟩,⟨(R u28 Z990 28),(R (R (R Z5364 u38 38) u96 96) u102 102),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u108 Z2218 108),(R (R Z6380 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3056 127)⟩,⟨⟨Z366,(R Z4854 u96 96),Z366,Z366⟩,⟨Z1298,(R (R (R (R Z5552 u38 38) u90 90) u102 102) u106 106),Z1298,Z1298⟩,⟨(R u49 Z2515 49),Z6792,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z550 79),(R Z4991 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1512,(R (R Z5733 u96 96) u106 106),Z1512,Z1512⟩,⟨Z2686,Z7100,Z2686,Z2686⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z757 79),Z5206,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2027,Z6140,Z2027,Z2027⟩,⟨Z2912,(R (R Z7550 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4597 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1071 u81 81),(R Z5419 u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2328,(R Z6496 u94 94),Z2328,Z2328⟩,Z3108⟩,⟨⟨(R u1 Z408 1),Z4881,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1390 u92 92),(R (R Z5583 u90 90) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2543 49),Z6847,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u108 Z604 108),(R Z5037 u106 106),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5793 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2732 113),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5245,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2089,Z6280,Z2089,Z2089⟩,⟨Z2961,Z7617,Z2961,Z2961⟩⟩,⟨⟨Z284,(R Z4764 u112 112),Z284,Z284⟩,⟨Z1129,(R Z5459 u96 96),Z1129,Z1129⟩,⟨Z2354,Z6588,Z2354,Z2354⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z450 65),(R Z4923 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u28 Z1409 28),(R (R Z5624 u38 38) u102 102),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u49 Z2595 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z657 79),Z5087,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5813 u38 38) u102 102) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2781,(R (R Z7409 u24 24) u88 88),Z2781,Z2781⟩,Z3581⟩⟩,⟨⟨⟨Z146,Z3848,Z146,Z146⟩,⟨Z948,Z5310,Z948,Z948⟩,⟨Z2144,Z6344,Z2144,Z2144⟩,⟨Z3002,Z7758,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4819 u90 90) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1259,(R Z5519 u90 90),Z1259,Z1259⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6702,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3201⟩,⟨⟨(R Z506 u90 90),(R Z4967 u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1494 u94 94),(R (R Z5678 u38 38) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2647,Z7021,Z2647,Z2647⟩,Z3357⟩,⟨⟨Z695,Z5125,Z695,Z695⟩,⟨(R u100 Z1851 100),(R Z5852 u106 106),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2815 63),(R (R Z7500 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),(R (R Z5162 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,Z6028,Z1977,Z1977⟩,⟨(R Z2885 u24 24),(R (R Z7533 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z188,(R Z4135 u90 90),Z188,Z188⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5371 u96 96),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6392 u24 24) u88 88),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z379 u24 24),(R Z4858 u96 96),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1307,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1307,Z1307⟩,⟨(R u49 Z2520 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5005 u96 96) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,(R (R Z5739 u96 96) u112 112),Z1516,Z1516⟩,⟨(R u100 Z2690 100),Z7133,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z761 15),Z5220,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2038,Z6164,Z2038,Z2038⟩,⟨(R u49 Z2927 49),(R (R Z7555 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4637,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1076,(R Z5428 u90 90),Z1076,Z1076⟩,⟨Z2339,(R Z6532 u94 94),Z2339,Z2339⟩,(R Z3119 u92 92)⟩,⟨⟨(R u1 Z420 1),Z4891,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u28 Z1397 28),Z5595,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u49 Z2549 49),Z6868,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3263 127)⟩,⟨⟨Z618,Z5049,Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5798 u38 38) u102 102) u106 106) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z903 82),(R (R Z5261 u96 96) u106 106),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2108,(R (R Z6294 u24 24) u88 88),Z2108,Z2108⟩,⟨Z2976,(R Z7701 u94 94),Z2976,Z2976⟩⟩,⟨⟨Z294,Z4782,Z294,Z294⟩,⟨(R Z1154 u24 24),(R Z5463 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2361,Z6608,Z2361,Z2361⟩,(R u127 Z3165 127)⟩,⟨⟨Z471,(R Z4930 u106 106),Z471,Z471⟩,⟨(R u28 Z1413 28),Z5652,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u49 Z2606 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3318⟩,⟨⟨Z671,(R Z5102 u90 90),Z671,Z671⟩,⟨(R Z1786 u36 36),(R Z5817 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2792,Z7467,Z2792,Z2792⟩,Z3589⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3866,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z952,(R Z5327 u90 90),Z952,Z952⟩,⟨Z2154,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2154,Z2154⟩,⟨(R (R Z3015 u90 90) u106 106),Z7767,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4826,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1277,(R (R Z5525 u90 90) u106 106),Z1277,Z1277⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6720 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3211⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4972 u90 90) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1499,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1499,Z1499⟩,⟨(R Z2670 u36 36),Z7036,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3378⟩,⟨⟨Z708,Z5135,Z708,Z708⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5890,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2837 127),(R (R (R Z7515 u24 24) u88 88) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z748 79),(R Z5173 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2001,Z6100,Z2001,Z2001⟩,⟨Z2897,(R (R Z7538 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z201 1),(R Z4417 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1048,(R (R Z5384 u38 38) u102 102),Z1048,Z1048⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R Z6400 u24 24) u88 88),(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,(R u28 Z3080 28)⟩,⟨⟨Z394,(R (R (R Z4872 u38 38) u102 102) u112 112),Z394,Z394⟩,⟨(R u28 Z1349 28),(R Z5563 u90 90),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u113 Z2527 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u28 Z577 28),(R Z5011 u96 96),(R u28 Z577 28),(R u28 Z577 28)⟩,⟨Z1520,(R (R Z5749 u96 96) u112 112),Z1520,Z1520⟩,⟨Z2695,Z7154,Z2695,Z2695⟩,Z3498⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3765,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z765 15),(R (R Z5228 u90 90) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6240 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z261,(R (R Z4742 u38 38) u102 102),Z261,Z261⟩,⟨Z1096,(R (R Z5434 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2343,Z6548,Z2343,Z2343⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z426 1),Z4903,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u28 Z1401 28),(R Z5605 u96 96),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6887 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z622 15),(R Z5062 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5803 u38 38) u102 102) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,(R Z7349 u94 94),Z2753,Z2753⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R (R Z5278 u38 38) u102 102) u106 106),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R Z2130 u106 106),Z6310,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2981,(R Z7714 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R Z298 u102 102),(R Z4795 u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1174,(R Z5504 u112 112),Z1174,Z1174⟩,⟨Z2384,Z6632,Z2384,Z2384⟩,Z3186⟩,⟨⟨Z480,(R Z4941 u96 96),Z480,Z480⟩,⟨(R u28 Z1419 28),(R (R Z5659 u96 96) u112 112),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u113 Z2623 113),(R Z6985 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3325⟩,⟨⟨Z686,(R Z5107 u90 90),Z686,Z686⟩,⟨(R u100 Z1796 100),(R Z5828 u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2802 u102 102),(R (R (R Z7490 u24 24) u88 88) u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3614⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3875,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z965 u81 81),(R (R Z5333 u90 90) u106 106),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2162 u44 44),(R (R Z6364 u24 24) u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3024 63),Z7837,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4836,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5535 u90 90) u96 96) u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2475 u44 44),(R Z6737 u94 94),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3220⟩,⟨⟨(R u15 Z518 15),(R Z4976 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),Z1504,Z1504⟩,⟨Z2678,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2678,Z2678⟩,Z3397⟩,⟨⟨(R Z718 u94 94),(R Z5140 u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5956,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2847 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26144 ok26144)
