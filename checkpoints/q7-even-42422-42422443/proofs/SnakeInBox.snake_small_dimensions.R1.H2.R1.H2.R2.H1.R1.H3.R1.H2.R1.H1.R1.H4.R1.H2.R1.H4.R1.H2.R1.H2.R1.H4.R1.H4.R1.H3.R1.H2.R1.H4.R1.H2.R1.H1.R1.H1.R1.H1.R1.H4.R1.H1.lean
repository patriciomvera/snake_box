import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s36734 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 8560172032700990390284) (lf 57349)) (node (lf 88255274414891845003001860) (lf 1116999922454822970) (lf 8560280149878373056580) (lf 88255274414891845003001860)) (node (lf 8634058124478159274122) (lf 123156980039726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554371817700) (lf 122606955495466) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9740061028098481635332) (lf 3391821) (lf 115454224334884) (lf 9740061028098481635332)) (node (lf 12886327440) (lf 810727102864588816) (lf 12886327440) (lf 12886327440)) (node (lf 65426915254343) (lf 138554572243056) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781798452) (lf 909834883244310596) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731940489) (lf 3342709) (lf 9002893904764476096550) (lf 9731940489)) (node (lf 35737953558569) (lf 1008911876090232856) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 1117012562409111628) (lf 15101304989) (lf 15101304989)) (node (lf 8255332443) (lf 1062977070374420584) (lf 8255332443) (lf 8255332443))) (node (node (lf 33537051025421) (lf 963877533110681628) (lf 8560172056890246201400) (lf 33537051025421)) (node (lf 96718788228421268288241696) (lf 8043744272225569259548) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 1004403881369075724) (lf 1892455) (lf 1892455)) (node (lf 8658067521) (lf 1044909887320457224) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597573) (lf 3309867) (lf 1044912086343942156) (lf 1597573)) (node (lf 31338833174565) (lf 1008923975214694486) (lf 990902974870650954) (lf 31338833174565)) (node (lf 12322920488879339946054) (lf 12214435894) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040714415) (lf 882803389875388466) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 3211609) (lf 1098987168514752548) (lf 13624369291)) (node (lf 133603213615283) (lf 810733698323546136) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332287348761) (lf 963869282075770932) (lf 53332287348761) (lf 53332287348761)) (node (lf 9298276040563618513076) (lf 1004413780866187334) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161207443) (lf 3473791) (lf 882798991359115306) (lf 14161207443)) (node (lf 106115288719541) (lf 1008926169741606936) (lf 106115288719541) (lf 106115288719541)) (node (lf 106390194929471084095537184) (lf 9298239994716249522262) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 68727329366077) (lf 8707493781512778776584) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778273) (lf 11678277678) (lf 9003002001051137835064) (lf 778273)) (node (lf 1459221259950268482) (lf 14362001448) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 9076870068535266164902) (lf 1062926485121916940) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248821441) (lf 8560280116893024223240) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 990883183660941348) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 1135043458626453624) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1974497) (lf 117660629778496) (lf 1974497) (lf 1974497)) (node (lf 1974511) (lf 882806688410271800) (lf 1974511) (lf 1974511))) (node (node (lf 85771370446980) (lf 3440993) (lf 1062970465587003428) (lf 85771370446980)) (node (lf 64325255864357) (lf 138546786926616) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003542139083) (lf 9298023804341949300790) (lf 138003542139083) (lf 138003542139083)) (node (lf 2039929) (lf 122609103208522) (lf 2039929) (lf 2039929))) (node (node (lf 5838659591) (lf 1135014318145765392) (lf 7748515314347014651954) (lf 5838659591)) (node (lf 102816351084699) (lf 1134992876326158364) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 747672311309844488) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975708) (lf 747672308961034248) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564823) (lf 15033983072) (lf 1098987168514752572) (lf 1564823)) (node (lf 15503843527) (lf 864791188308672552) (lf 15503843527) (lf 15503843527)) (node (lf 1117024664621465828) (lf 111057050353700) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293449) (lf 6567788564747913576460) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 990889780730806308) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 79169937801232) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 131955220676686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 108856349286460) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 3244397) (lf 7453313359374526644262) (lf 11745222791)) (node (lf 135802102669491) (lf 1116988373152940056) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 8265069192104676802624) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775554745) (lf 1062972121699680338) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1946378259) (lf 117658683621400) (lf 8707908135768241799218) (lf 1946378259)) (node (lf 68723839311925) (lf 8264952078723155656732) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852597349) (lf 990866691188293640) (lf 7852597349) (lf 7852597349)) (node (lf 2105567) (lf 8707664918298619166728) (lf 2105567) (lf 2105567))) (node (node (lf 15100813469) (lf 1008913530995081268) (lf 7748524331441874059332) (lf 15100813469)) (node (lf 50033081294923) (lf 1008919572671741992) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 1004400584578973734) (lf 15772246187) (lf 15772246187)) (node (lf 3408153) (lf 8707691942095406694412) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548869) (lf 3326245) (lf 891789697939456012) (lf 548869)) (node (lf 56628003282983) (lf 119859854393420) (lf 9003074065242245660740) (lf 56628003282983)) (node (lf 59929625469003) (lf 100067638165556) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211047) (lf 1004411579963850794) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812045835) (lf 3457359) (lf 129749620326436) (lf 1812045835)) (node (lf 131954281660560) (lf 963849490866470928) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215151126) (lf 9150512897748741242926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641320629) (lf 1004418178778546244) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187977) (lf 3449251) (lf 8560280133385698639910) (lf 1187977)) (node (lf 66524279136297) (lf 117653516156952) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 8043744299713359953998) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 1099008066416705644) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164998020239958042) (lf 1116999920441557020) (lf 8707755016679445807160) (lf 10478164998020239958042)) (node (lf 17248559289) (lf 9150593952646429409308) (lf 17248559289) (lf 17248559289)) (node (lf 7047274535) (lf 891789698409218060) (lf 7047274535) (lf 7047274535)) (node (lf 8657969249) (lf 8117450172732132589576) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597575) (lf 3506479) (lf 8707854071681992327180) (lf 1597575)) (node (lf 57728185999399) (lf 1117010368419266646) (lf 8707854105766852788298) (lf 57728185999399)) (node (lf 13893198023) (lf 131953610063926) (lf 13893198023) (lf 13893198023)) (node (lf 70926084186217) (lf 1004418177570586674) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 42332338626571) (lf 3359067) (lf 1044946171204288548) (lf 42332338626571)) (node (lf 8929043885775664726162) (lf 981870486713761816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549291054346977304) (lf 7896134304032744914996) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 7986896951) (lf 122608834773062) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147990675) (lf 107212047581200) (lf 828760191998033970) (lf 12147990675)) (node (lf 105565532897460) (lf 1135030259721961496) (lf 105565532897460) (lf 105565532897460)) (node (lf 1153045214564941984) (lf 9298167939321234718810) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792889672658419772) (lf 828737101985251336) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 516111) (lf 12483584058) (lf 891820483057057852) (lf 516111)) (node (lf 11953940561512599404548) (lf 16643981352) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642341) (lf 122606686879780) (lf 66528037642341) (lf 66528037642341)) (node (lf 3252619) (lf 801717702841630732) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155205) (lf 3440955) (lf 93462515236900) (lf 1155205)) (node (lf 102816082649227) (lf 864770297587499024) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429406352) (lf 136352327729216) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974509) (lf 1004413779926663224) (lf 1974509) (lf 1974509))) (node (node (lf 1140973575) (lf 3539297) (lf 1099008059235991588) (lf 1140973575)) (node (lf 134702591025331) (lf 12482723864) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407790235) (lf 8265006138411358617658) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528306077785) (lf 1044957722653294666) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159239) (lf 1335320) (lf 8707746006181656166450) (lf 12282159239)) (node (lf 855786745484361882) (lf 105563585773596) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 1004403881100640264) (lf 1925351) (lf 1925351)) (node (lf 1056891) (lf 8560036922513145774088) (lf 1056891) (lf 1056891))) (node (node (lf 2214830105) (lf 16644595832) (lf 1062960569982206012) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 1135009369000722472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 6376063012) (lf 7315742763) (lf 7315742763)) (node (lf 3244301) (lf 7453232280287582666764) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 882806686598234148) (lf 11208417415)) (node (lf 11745452175) (lf 95667175669776) (lf 11745452175) (lf 11745452175)) (node (lf 16443400389) (lf 123159664394326) (lf 16443400389) (lf 16443400389)) (node (lf 16577880275) (lf 115455096930364) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 3285391) (lf 8707691956389057855526) (lf 1187857)) (node (lf 100617327796375) (lf 963869282075574296) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718491165) (lf 9298122889031309770816) (lf 68725718491165) (lf 68725718491165)) (node (lf 136905641238713) (lf 122610311200856) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107389979) (lf 123158389325848) (lf 909828284765143096) (lf 6107389979)) (node (lf 11658900736126696718364) (lf 8264979100320919928860) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7315693637) (lf 1062924286098661384) (lf 7315693637) (lf 7315693637)) (node (lf 2056415) (lf 7453313342881852227592) (lf 2056415) (lf 2056415))) (node (node (lf 1008911880453062800) (lf 107214598144054) (lf 909834882774548548) (lf 1008911880453062800)) (node (lf 99740291233317385855918146) (lf 1135024762163740712) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722712141) (lf 1004410480183771174) (lf 62129722712141) (lf 62129722712141)) (node (lf 3391773) (lf 909804095509331980) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 909804096448970764) (lf 155659)) (node (lf 88859811120682653817520134) (lf 138551552344140) (lf 9002956972751445442630) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 113261777895476) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194347) (lf 1004423674591936554) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 3195219) (lf 945863679390810148) (lf 5033517067)) (node (lf 30240126951443) (lf 8265105194513416765456) (lf 30240126951443) (lf 30240126951443)) (node (lf 118211661586583) (lf 7084369478396991160372) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028021) (lf 1004423676336767044) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570256915) (lf 3219847) (lf 8560090984400371990570) (lf 5570256915)) (node (lf 66524816023605) (lf 138546787221528) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 8855446074954330406990) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 6567671468958578475016) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361549) (lf 548904) (lf 945857082723811384) (lf 10537361549)) (node (lf 581699) (lf 9298275991627431346204) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 945832893937762316) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 891787498916200456) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3326259) (lf 765703198936973348) (lf 1335443)) (node (lf 57727112224777) (lf 1117012567442522202) (lf 8560280157574954451026) (lf 57727112224777)) (node (lf 13893165199) (lf 12482871354) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200723052) (lf 1044957721042681906) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887797105876965343236) (lf 3539291) (lf 1044950569250865188) (lf 9887797105876965343236)) (node (lf 33538930286643) (lf 327704) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 8265105214304626065460) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130775) (lf 1044957722384859206) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286277) (lf 878297594512916496) (lf 882803388063383602) (lf 1286277)) (node (lf 136352328261814) (lf 819740897712603164) (lf 136352328261814) (lf 136352328261814)) (node (lf 876647) (lf 14965792804) (lf 876647) (lf 876647)) (node (lf 139105067245789) (lf 74772696563720) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319063) (lf 1597516) (lf 990899676335603772) (lf 1319063)) (node (lf 56630687948871) (lf 837768490630152232) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757368004648) (lf 101161445556260) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3318163) (lf 891789696731217932) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1062942977795899428) (lf 1543577607)) (node (lf 1053944579064422562) (lf 1116971880478343184) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12470512453668972421186) (lf 14630469708) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1990771) (lf 1004423675531460664) (lf 1990771) (lf 1990771))) (node (node (lf 5301723143) (lf 3309923) (lf 801731997163995174) (lf 5301723143)) (node (lf 1499191) (lf 14362001432) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 8855401027962940342330) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66527500640313) (lf 1099000918181838922) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48930482233353) (lf 107214463729688) (lf 9002920932959310135346) (lf 48930482233353)) (node (lf 9224227823600260169882) (lf 119857237147676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 1004410478170505224) (lf 1990891) (lf 1990891)) (node (lf 1056831) (lf 765686707470549000) (lf 1056831) (lf 1056831))) (node (node (lf 2214797329) (lf 107214061273134) (lf 127550328864828) (lf 2214797329)) (node (lf 1630345) (lf 1116998268757737512) (lf 1630345) (lf 1630345)) (node (lf 16040960235) (lf 127550328922148) (lf 16040960235) (lf 16040960235)) (node (lf 3408145) (lf 7231925394598193938444) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122313) (lf 3260743) (lf 101160975794212) (lf 1122313)) (node (lf 96218744414351) (lf 9664299024) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810629) (lf 123159932829786) (lf 1810629) (lf 1810629)) (node (lf 16309182643) (lf 127550328922172) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035172900632860393480) (lf 3482023) (lf 91265371176998) (lf 10035172900632860393480)) (node (lf 9076653869361651925142) (lf 864791188308672536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492372788972978204) (lf 963883575726948428) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1153058410315284664) (lf 129757338239064) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698127515) (lf 138551552344088) (lf 1044936275599523896) (lf 14698127515)) (node (lf 516143) (lf 8043645193033766928412) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 76972189581324) (lf 6778560549) (lf 6778560549)) (node (lf 2023615) (lf 8707691939896383438856) (lf 2023615) (lf 2023615))) (node (node (lf 417827) (lf 1116992774085738550) (lf 9002920942854914785348) (lf 417827)) (node (lf 99740291233317385788735498) (lf 1135030259721961512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788191944845590604) (lf 122606687289382) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3522845) (lf 1044912086343712780) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 9002920912068589207564) (lf 1106053)) (node (lf 1035927981531652258) (lf 1080977173353726030) (lf 1098987168514900038) (lf 1035927981531652258)) (node (lf 12249124504285601103884) (lf 131953475846196) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943823) (lf 1098971775352168490) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 3359063) (lf 1062957271447273508) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 9150593946049359642640) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951382) (lf 864790089602433076) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 1062972120760156228) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269907) (lf 3359103) (lf 7453313361573549899818) (lf 1269907)) (node (lf 35737953443865) (lf 1117005965339246616) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 9150566962934502342742) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 7305541231908302716936) (lf 2072701) (lf 2072701))) (node (node (lf 14832345229) (lf 117658683621416) (lf 1062950674377670712) (lf 14832345229)) (node (lf 1630403) (lf 12482723880) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 122604942458892) (lf 16040911015) (lf 16040911015)) (node (lf 17249018081) (lf 990866690986934280) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 872488965) (lf 3359031) (lf 882796790993436708) (lf 872488965)) (node (lf 10920940896786378424328) (lf 1117015863829921888) (lf 1099005860212703320) (lf 10920940896786378424328)) (node (lf 1695889) (lf 136351925076026) (lf 1695889) (lf 1695889)) (node (lf 16175194349) (lf 1098976173398679602) (lf 16175194349) (lf 16175194349))) (node (node (lf 702640716170477700) (lf 3342685) (lf 127550328864804) (lf 702640716170477700)) (node (lf 64325524299827) (lf 5100601368) (lf 64325524299827) (lf 64325524299827)) (node (lf 104575551798932480008470554) (lf 9298167918430513791028) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577781975) (lf 1099000917913403462) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 963877532305375248) (lf 1044932977064640562) (lf 1237015)) (node (lf 67624059232299) (lf 927827290380107804) (lf 67624059232299) (lf 67624059232299)) (node (lf 942187) (lf 630578720997998600) (lf 942187) (lf 942187)) (node (lf 141304224653533) (lf 1098953083654012936) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269903) (lf 14362894422) (lf 909835981346619452) (lf 1269903)) (node (lf 12027736546106338197510) (lf 963869282075574312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803301) (lf 107758515421220) (lf 136905372803301) (lf 136905372803301)) (node (lf 3383707) (lf 990868890009763852) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 891810587452260388) (lf 4764917767)) (node (lf 1433647) (lf 8264843985735028801552) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 16912449612) (lf 14698602707) (lf 14698602707)) (node (lf 7986896979) (lf 1098979471933562936) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745239183) (lf 3260777) (lf 8707664934791293583398) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 16643981336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 981890277923455040) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643491687329514818043960) (lf 1004423677276291154) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10330573028833030774806) (lf 107215269134360) (lf 1044932977064869938) (lf 10330573028833030774806)) (node (lf 33539064504349) (lf 138548935098396) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 1004413776705437704) (lf 1990819) (lf 1990819)) (node (lf 115457138689183988937637950) (lf 6789203534629336137736) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830161) (lf 1008913530592428078) (lf 1098999263142838332) (lf 6509830161)) (node (lf 15637979273) (lf 119852807847976) (lf 15637979273) (lf 15637979273)) (node (lf 16040943819) (lf 129757338239012) (lf 16040943819) (lf 16040943819)) (node (lf 3522833) (lf 7453313345080875483148) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541129293829) (lf 3195211) (lf 1098979471933243428) (lf 22541129293829)) (node (lf 12953444497) (lf 123154966773776) (lf 12953444497) (lf 12953444497)) (node (lf 1761367) (lf 131956428636256) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 134148203995196) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1224996691971768328) (lf 3195253) (lf 1098969576328626214) (lf 1224996691971768328)) (node (lf 35737953558581) (lf 1135009369000722456) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353243) (lf 1008923970718318668) (lf 16980353243) (lf 16980353243)) (node (lf 2056315) (lf 1062970465587028060) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 13087506460) (lf 7453367412465659838520) (lf 14698111115)) (node (lf 1564847) (lf 981870486714155036) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 765688908842614796) (lf 16443613413) (lf 16443613413)) (node (lf 9445859000902036996286) (lf 909801896486076424) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 29139809902597) (lf 963877535123947578) (lf 9002956971651933814852) (lf 29139809902597)) (node (lf 1053962173398212802) (lf 100067235512366) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399416036) (lf 1062972118746890278) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473695) (lf 7453367388276404027404) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 8707745985290935238668) (lf 90117)) (node (lf 10773348927598900822020) (lf 1116999922857476160) (lf 8707854102468317904964) (lf 10773348927598900822020)) (node (lf 51132458688581) (lf 131953073193006) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554573168868) (lf 882798991828877354) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9731907719) (lf 3359055) (lf 5906071588) (lf 9731907719)) (node (lf 16107700398) (lf 7896017190651223769104) (lf 16107700398) (lf 16107700398)) (node (lf 48934106488855) (lf 138555109113976) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936103172250566708) (lf 1004413780731969604) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10805715085) (lf 3252619) (lf 891803991590617126) (lf 10805715085)) (node (lf 35737953558553) (lf 1080969471201902616) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218653) (lf 1135026961187029068) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255135803) (lf 1099005860212703327) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537319477261) (lf 981891931620196380) (lf 8707746009480191049784) (lf 33537319477261)) (node (lf 11806492703664705601568) (lf 8265105201110486532124) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 122604942229516) (lf 7449944167) (lf 7449944167)) (node (lf 8658034801) (lf 1062924286098374664) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1138823) (lf 3326251) (lf 1062926485121859596) (lf 1138823)) (node (lf 22542605918217) (lf 1008923977362178134) (lf 1044946171204403274) (lf 22542605918217)) (node (lf 12322848423038629232654) (lf 113261912113206) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8855513644349823500462) (lf 1004410480989077554) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 3277145) (lf 945866977925742628) (lf 13624500363)) (node (lf 133603213631667) (lf 864776894657298456) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882073) (lf 981883680853688372) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023543) (lf 945864779774967878) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 3506559) (lf 8560172049193664806954) (lf 12013756563)) (node (lf 136901614297269) (lf 1117012562409111576) (lf 136901614297269) (lf 136901614297269)) (node (lf 12987084341976450695200) (lf 9298276023513268551766) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329235005) (lf 747672307484622856) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221207) (lf 13087653934) (lf 8707908139066776682552) (lf 221207)) (node (lf 1459208065340948484) (lf 14630469672) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1908841) (lf 1062972117002059788) (lf 1908841) (lf 1908841)) (node (lf 3162371) (lf 8707908112678497615880) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 1044926379994693668) (lf 4630814725)) (node (lf 10994736881380318601250) (lf 702640708586242064) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1843345) (lf 119859653066816) (lf 1843345) (lf 1843345)) (node (lf 16175177961) (lf 1004410481391730744) (lf 16175177961) (lf 16175177961))) (node (node (lf 85771571798148) (lf 3473761) (lf 1098999263142838308) (lf 85771571798148)) (node (lf 64325524299813) (lf 11677319192) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733373595) (lf 8855401025763917086774) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440393833) (lf 990902975072010314) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838921751) (lf 107212852920344) (lf 882803389405626418) (lf 5838921751)) (node (lf 138001260109995) (lf 95667980976156) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 1004393985495842824) (lf 1990885) (lf 1990885)) (node (lf 1153060609606910172) (lf 7231871349203642138632) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1826967) (lf 16107462768) (lf 945866977925742652) (lf 1826967)) (node (lf 13893165191) (lf 100060658843688) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 122609103093796) (lf 1925227) (lf 1925227)) (node (lf 3326217) (lf 6789149493632830849036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 1044932977064558628) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 1008885487810969616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832787653) (lf 136353267253326) (lf 14832787653) (lf 14832787653)) (node (lf 16846332147) (lf 122608834625596) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 3260781) (lf 828753596807315494) (lf 13892706439)) (node (lf 101717107859607) (lf 819754091852234776) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057741) (lf 8265105220901695832128) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905775456441) (lf 1098993765584617535) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959660571) (lf 117660831105048) (lf 9003056040948131495986) (lf 3959660571)) (node (lf 68723839311901) (lf 8855247889082935050268) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 1004423672310235144) (lf 7047258181) (lf 7047258181)) (node (lf 2105535) (lf 9002812823478508863496) (lf 2105535) (lf 2105535))) (node (node (lf 12953329809) (lf 1135006070465912884) (lf 8707755023276515573828) (lf 12953329809)) (node (lf 58829174317131) (lf 1135020364117164072) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224444023324234301610) (lf 1004403883113906214) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424537) (lf 9002839847275296391180) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 90119) (lf 3162407) (lf 8707754992490189996044) (lf 90119)) (node (lf 88858040197222780681601030) (lf 123158389325900) (lf 909835982286176326) (lf 88858040197222780681601030)) (node (lf 51132458688525) (lf 102266661453876) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 1004418177033715754) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 3490127) (lf 134148203708452) (lf 2885787659)) (node (lf 16107700368) (lf 981863889644388368) (lf 16107700368) (lf 16107700368)) (node (lf 103367511432038939215052822) (lf 8265105211006091182126) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549875) (lf 107758515585092) (lf 16980549875) (lf 16980549875))) (node (node (lf 1319057) (lf 3506553) (lf 8707908129171172032550) (lf 1319057)) (node (lf 66524279136281) (lf 119852807847960) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 8265105228598277226574) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 630578717038575624) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 1135014318951071772) (lf 909828285704781880) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 9298167905236374257692) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449927751) (lf 1004411577950584844) (lf 7449927751) (lf 7449927751)) (node (lf 8657969217) (lf 8560172030501967134728) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1204363) (lf 3522863) (lf 8707908114877520871436) (lf 1204363)) (node (lf 57727112241161) (lf 1135024766928781398) (lf 8707908148962381332554) (lf 57727112241161)) (node (lf 16040714443) (lf 136351656640566) (lf 16040714443) (lf 16040714443)) (node (lf 13577380161132323242088) (lf 122607492595762) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42332338626565) (lf 3391835) (lf 1062960569982205988) (lf 42332338626565)) (node (lf 8929061900174174208146) (lf 1008892084880637976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549304248486510616) (lf 8265069185507607035956) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 7986667575) (lf 990900776048754758) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286291) (lf 878287698908119056) (lf 7231952437086679138354) (lf 1286291)) (node (lf 1116998273120780468) (lf 1135043453861691416) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 843877) (lf 9298276025712291807322) (lf 843877) (lf 843877)) (node (lf 114852675792889672658288700) (lf 74770817515528) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778255) (lf 12886237248) (lf 909834881834975292) (lf 778255)) (node (lf 1876165) (lf 16912449576) (lf 1876165) (lf 1876165)) (node (lf 66528037642281) (lf 122606955348004) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260675) (lf 828739301008506892) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 882798990016725028) (lf 13221601413)) (node (lf 129205167055019) (lf 79169937670160) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 138551351017536) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 1004418177973239864) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154255887) (lf 3162467) (lf 765703200144965670) (lf 3154255887)) (node (lf 16443154611) (lf 12885426200) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029675210) (lf 1008908577555447866) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528306077753) (lf 1062960569982378058) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 548888) (lf 9002893911361545863218) (lf 14429642887)) (node (lf 1126004372998078634) (lf 10469605404) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 74771019038728) (lf 1990887) (lf 1990887)) (node (lf 1056887) (lf 8707610875103090622472) (lf 1056887) (lf 1056887))) (node (node (lf 2214830097) (lf 16912769148) (lf 1098989367538040892) (lf 2214830097)) (node (lf 1630405) (lf 105558217064488) (lf 1630405) (lf 1630405)) (node (lf 7449960523) (lf 14965997604) (lf 7449960523) (lf 7449960523)) (node (lf 3293453) (lf 8560036924712169029644) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 891813885987192868) (lf 13355901063)) (node (lf 16040452267) (lf 98965710602256) (lf 16040452267) (lf 16040452267)) (node (lf 1728709) (lf 131955757547606) (lf 1728709) (lf 1728709)) (node (lf 16577880243) (lf 122609640030268) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 3375473) (lf 9002839861568947552294) (lf 9346855575561)) (node (lf 135801968320663) (lf 981883680853491736) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492374438441861196) (lf 8855446067257749012544) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 141303956185273) (lf 127550328922200) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361555) (lf 131954482479128) (lf 945857082320977976) (lf 10537361555)) (node (lf 532543) (lf 8855274910680699322396) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 1062972116733624328) (lf 7315693605) (lf 7315693605)) (node (lf 2056383) (lf 828737104132898824) (lf 2056383) (lf 2056383))) (node (node (lf 303139) (lf 963877534855512118) (lf 8117477227315245695044) (lf 303139)) (node (lf 99739700883462732043010058) (lf 1008926169741606952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930637) (lf 1004411579695415334) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440925) (lf 945832893065166860) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 8117477196528920117260) (lf 286739)) (node (lf 100617059360903) (lf 963883583041880142) (lf 990900775847395398) (lf 100617059360903)) (node (lf 59928551661581) (lf 117659824472116) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 1044928579018416170) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 3277139) (lf 107758045659172) (lf 9597722763)) (node (lf 32439150206995) (lf 9150548910053085855760) (lf 32439150206995) (lf 32439150206995)) (node (lf 135804116066455) (lf 819754093328646196) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114405) (lf 1044942872669577284) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570453523) (lf 3391869) (lf 9002812842170206535722) (lf 5570453523)) (node (lf 31339638497305) (lf 963883575726948376) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843423) (lf 9150593980134220103758) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 6789032397843495747592) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832345243) (lf 100066497314856) (lf 8707809059874974351416) (lf 14832345243)) (node (lf 614467) (lf 11677319208) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 1004418175020449804) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 909801897425715208) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3375413) (lf 801731996492808228) (lf 1597587)) (node (lf 57728185999369) (lf 1135026965952036954) (lf 1044956066809086040) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 113262180548666) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723048) (lf 1062972119552196658) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887797112474035109892) (lf 3178845) (lf 1062964968028782628) (lf 9887797112474035109892)) (node (lf 31339638579237) (lf 98959536488472) (lf 31339638579237) (lf 31339638579237)) (node (lf 50033349713947) (lf 8855401024664405458996) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130743) (lf 1062958370959122502) (lf 16712130743) (lf 16712130743))) (node (node (lf 1482909) (lf 878301992559493136) (lf 909824986230259762) (lf 1482909)) (node (lf 136352328261812) (lf 837755296490520604) (lf 136352328261812) (lf 136352328261812)) (node (lf 942183) (lf 122606687084582) (lf 942183) (lf 942183)) (node (lf 139105067180253) (lf 990866690986508296) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319055) (lf 13825761358) (lf 1044942872669356092) (lf 1319055)) (node (lf 47834057990151) (lf 864790088797028392) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 122607894986788) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326211) (lf 909804095509135372) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 828760191729549348) (lf 2617319431)) (node (lf 1053937981793255562) (lf 702640709391581200) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470404365078690807826) (lf 15033172044) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255348851) (lf 1044936275599810616) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301985295) (lf 3342691) (lf 7231925408891845099558) (lf 5301985295)) (node (lf 31339772796967) (lf 14630469656) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 9298122885732774887482) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950943320) (lf 115455096979538) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 48932092846089) (lf 107214597963800) (lf 8117513246216660074546) (lf 48932092846089)) (node (lf 35738222026805) (lf 123155772080156) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925315) (lf 891787499385962504) (lf 1925315) (lf 1925315)) (node (lf 1007727) (lf 7231889363602151653384) (lf 1007727) (lf 1007727))) (node (node (lf 4362346521) (lf 927848737299611694) (lf 134148203937852) (lf 4362346521)) (node (lf 15637995657) (lf 1135012667535654952) (lf 15637995657) (lf 15637995657)) (node (lf 16846266603) (lf 127558314950692) (lf 16846266603) (lf 16846266603)) (node (lf 3440913) (lf 8560090967907697573900) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13745036271623) (lf 3293511) (lf 990893079265738788) (lf 13745036271623)) (node (lf 131403384971407) (lf 113259361976336) (lf 131403384971407) (lf 131403384971407)) (node (lf 2007261) (lf 131956025983066) (lf 2007261) (lf 2007261)) (node (lf 9224480056519836713138) (lf 127558314950716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224988445433233416) (lf 3506545) (lf 990883183661121574) (lf 1224988445433233416)) (node (lf 9076653869361651826838) (lf 100060658843672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441746460) (lf 981897974504865868) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1121531563521933496) (lf 134155384815704) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550627475) (lf 10469269532) (lf 1062950674377441336) (lf 12550627475)) (node (lf 1581247) (lf 8265006121918684200988) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 122604942032908) (lf 15906709733) (lf 15906709733)) (node (lf 1958111) (lf 9002839845076273135624) (lf 1958111) (lf 1958111))) (node (node (lf 1368227) (lf 1116999922186387510) (lf 945863679793578052) (lf 1368227)) (node (lf 129207314800843) (lf 1135039055815114792) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314358860) (lf 1004423674323501094) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359007) (lf 1062926485121630220) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 8707809035685718540300) (lf 1138821)) (node (lf 1035923583015338118) (lf 1117005970372755534) (lf 8560235117180634153034) (lf 1035923583015338118)) (node (lf 1695823) (lf 136351522422836) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1099000916034355242) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3424599) (lf 1098986069003108388) (lf 11476787339)) (node (lf 102816619602099) (lf 9298167898639304491024) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553853078) (lf 7896071253637961613364) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664461493) (lf 1098986069003329604) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1466515) (lf 3383707) (lf 828755795830571050) (lf 1466515)) (node (lf 66524816023593) (lf 1135020364117164056) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 9298140915524447191126) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 7453115184498247565320) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990879889489084556) (lf 117660831105064) (lf 1098979471933505592) (lf 990879889489084556)) (node (lf 1663171) (lf 12885426216) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 990868890211549196) (lf 16577781959) (lf 16577781959)) (node (lf 17249018049) (lf 1044909887320686600) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 891803990382395428) (lf 2483101701)) (node (lf 1400875) (lf 1117015865977405536) (lf 1099008059235991640) (lf 1400875)) (node (lf 16175079631) (lf 138550948364346) (lf 16175079631) (lf 16175079631)) (node (lf 16175194349) (lf 1099000916571226162) (lf 16175194349) (lf 16175194349))) (node (node (lf 702640716170477700) (lf 3318163) (lf 129749620555812) (lf 702640716170477700)) (node (lf 64324987412517) (lf 117653515862040) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357961242) (lf 8855274924974350483510) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 945866978798223434) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 981891930814890000) (lf 1098976173398392882) (lf 3691192343)) (node (lf 32439015923739) (lf 981870486713860124) (lf 32439015923739) (lf 32439015923739)) (node (lf 876579) (lf 1004379691844468744) (lf 876579) (lf 876579)) (node (lf 139104664527069) (lf 6272640657369000624136) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564827) (lf 14631067738) (lf 108857557303356) (lf 1564827)) (node (lf 12027736550504384708614) (lf 981883680853491752) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145189) (lf 122608700391460) (lf 16175145189) (lf 16175145189)) (node (lf 3178761) (lf 1044912086343516172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 909824986230177828) (lf 4765048839)) (node (lf 25841409253391) (lf 9297861653864642740240) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 117661569302606) (lf 16309215443) (lf 16309215443)) (node (lf 7986896947) (lf 1099000916973879352) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 3309929) (lf 9002812839971183280166) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 16912449560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 1116998268757835840) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445145505848) (lf 1044950569250971730) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210760) (lf 10939367448) (lf 1098976173398622258) (lf 84628054252200188107210760)) (node (lf 68723570860085) (lf 7084360458003596869660) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 945830694914506760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105595) (lf 801715504489578504) (lf 2105595) (lf 2105595))) (node (node (lf 6510092321) (lf 1116999921649516590) (lf 1062977062656868412) (lf 6510092321)) (node (lf 1908873) (lf 123151745384488) (lf 1908873) (lf 1908873)) (node (lf 16040943787) (lf 134148203995172) (lf 16040943787) (lf 16040943787)) (node (lf 3391763) (lf 828739303156154380) (lf 3391763) (lf 3391763)))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 107756703416356) (lf 22541666230281)) (node (lf 16174817455) (lf 131951059927056) (lf 16174817455) (lf 16174817455)) (node (lf 48934106587207) (lf 136354475212896) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250681444) (lf 134155384815676) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956877) (lf 3228021) (lf 7453367402570055188518) (lf 9731956877)) (node (lf 31339772813353) (lf 105558217064472) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853149) (lf 1117010363385823308) (lf 14832853149) (lf 14832853149)) (node (lf 8389615731) (lf 1062972122370768988) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698373275) (lf 878301993364799516) (lf 7748515317645549535288) (lf 14698373275)) (node (lf 1581121) (lf 1008892084881031196) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 801717705861644300) (lf 15906676933) (lf 15906676933)) (node (lf 8658067577) (lf 945830694041911304) (lf 8658067577) (lf 8658067577))) (node (node (lf 55528894308389) (lf 981891933633462330) (lf 990899676335767620) (lf 55528894308389)) (node (lf 981897982089117834) (lf 11677564974) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399416036) (lf 1098969576328912934) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490079) (lf 7748515293456293724172) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 9002893890470824935436) (lf 155653)) (node (lf 1368103) (lf 113262784528460) (lf 8707908145663846449220) (lf 1368103)) (node (lf 59928551710789) (lf 136351119769646) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 1004410480452206634) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 3408207) (lf 120952453562404) (lf 79174032212100)) (node (lf 16107552912) (lf 8265006115321614434320) (lf 16107552912) (lf 16107552912)) (node (lf 65426915254295) (lf 810743595539005486) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028083) (lf 945863679390810175) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187981) (lf 3375481) (lf 8707773021182350671910) (lf 1187981)) (node (lf 66524816023607) (lf 1116998268757737496) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353181) (lf 1117015860944044108) (lf 16980353181) (lf 16980353181)) (node (lf 16980599027) (lf 1099005867393450088) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569869) (lf 1008913529384468508) (lf 9002893914660080746552) (lf 51131384569869)) (node (lf 11806492703664705568800) (lf 8265123215508996046876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 882782499154460684) (lf 7986815079) (lf 7986815079)) (node (lf 8658034785) (lf 1098953083654209544) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204359) (lf 3359023) (lf 1098955282677694476) (lf 1204359)) (node (lf 57727112241189) (lf 1080981571400237142) (lf 1062960569982320714) (lf 57727112241189)) (node (lf 12322920488879339945998) (lf 117659958689846) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 1004411580500721714) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 111056580591652) (lf 7453250302387237781643)) (node (lf 6863008549520194945170) (lf 85767007469592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769369) (lf 1008905279020564532) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147479) (lf 1004418178912763974) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 3539327) (lf 8707746001783609655338) (lf 14161240211)) (node (lf 136902151184567) (lf 1135026961187029016) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450662432) (lf 8855446081551400173658) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 68726792364093) (lf 765686706262540296) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221199) (lf 12080930868) (lf 9003056044246666379320) (lf 221199)) (node (lf 11953940561512599404548) (lf 15033172008) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642343) (lf 1098955282677751820) (lf 66528037642343) (lf 66528037642343)) (node (lf 3187075) (lf 9003056017858387312648) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 1062940778772611108) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 79167521751056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1974417) (lf 123158187999296) (lf 1974417) (lf 1974417)) (node (lf 16175177961) (lf 891813887665029176) (lf 16175177961) (lf 16175177961))) (node (node (lf 1171471) (lf 3490145) (lf 1062977062656868388) (lf 1171471)) (node (lf 11363716799950966136882) (lf 12080021528) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003407855819) (lf 9298276005921082507318) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528440295513) (lf 1004423676739420234) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12282159251) (lf 10939072536) (lf 8117450195821876772914) (lf 12282159251)) (node (lf 138001260109979) (lf 98966515908636) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 1004396184519131144) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703836) (lf 747672310840082440) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1826959) (lf 16107724912) (lf 111056580591676) (lf 1826959)) (node (lf 15503909063) (lf 1116992771199516712) (lf 15503909063) (lf 15503909063)) (node (lf 8255283307) (lf 115455096930340) (lf 8255283307) (lf 8255283307)) (node (lf 3178765) (lf 747674507984289804) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 1098976173398310948) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 1116971880478474256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443482323) (lf 138552290541646) (lf 16443482323) (lf 16443482323)) (node (lf 16443662547) (lf 111057050353724) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 3309933) (lf 8117396146029278461990) (lf 13892968591)) (node (lf 135802102669479) (lf 864790088797028376) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555702301) (lf 8855401031261475225664) (lf 53332555702301) (lf 53332555702301)) (node (lf 141303956283625) (lf 1099000918718709842) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107144219) (lf 119859854393368) (lf 9003074055346641010738) (lf 6107144219)) (node (lf 68723570810909) (lf 8855256896282189807644) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258149) (lf 1044909887320743944) (lf 7047258149) (lf 7047258149)) (node (lf 2056439) (lf 828737102253850632) (lf 2056439) (lf 2056439))) (node (node (lf 15100813457) (lf 837769597188259894) (lf 9002902928456405270596) (lf 15100813457)) (node (lf 43435877294091) (lf 1008923970718318632) (lf 43435877294091) (lf 43435877294091)) (node (lf 1941613) (lf 122606687060006) (lf 1941613) (lf 1941613)) (node (lf 3490073) (lf 882782497342455820) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3211559) (lf 9002902897670079692812) (lf 155655)) (node (lf 88859811120685952419553314) (lf 131954482479180) (lf 8707773038774536716358) (lf 88859811120685952419553314)) (node (lf 59928551710733) (lf 105565196386356) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 93464864423978) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 3539279) (lf 891820483057057828) (lf 5033271307)) (node (lf 1466419) (lf 1008885487811264528) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 9150548926545760272430) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028069) (lf 122608700555332) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 3539321) (lf 9003056034351061729318) (lf 1204243)) (node (lf 35737953542185) (lf 123151745384472) (lf 35737953542185) (lf 35737953542185)) (node (lf 778331) (lf 9150548944137946316878) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 6124949611188743929864) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478164998020038606860) (lf 327715) (lf 8117477220718175928376) (lf 10478164998020038606860)) (node (lf 1597507) (lf 9150666010240467468316) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 909804096918732812) (lf 6912794663) (lf 6912794663)) (node (lf 8657838145) (lf 8707745983091911983112) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335435) (lf 3162419) (lf 9003056020057410568204) (lf 1335435)) (node (lf 31338833158153) (lf 1008926176385433690) (lf 9003056054142271029322) (lf 31338833158153)) (node (lf 13893197967) (lf 138550679928886) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161132323242088) (lf 1004423675128807474) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42333143965709) (lf 3473755) (lf 1098989367538040868) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 1116978477548142616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900407449987498008) (lf 9298086853637220974644) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16712130803) (lf 1004423676470984774) (lf 16712130803) (lf 16712130803))) (node (node (lf 1482899) (lf 10939924496) (lf 828760193877082162) (lf 1482899)) (node (lf 1116998273120780468) (lf 10469310492) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876645) (lf 9150666047623862812768) (lf 876645) (lf 876645)) (node (lf 114852675792889672121417788) (lf 882780298319003656) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 13087801408) (lf 945863679390810172) (lf 86441664369572614215221262)) (node (lf 1613957) (lf 810743593928343592) (lf 1613957) (lf 1613957)) (node (lf 13282196226605860044900) (lf 97862910623780) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3285391) (lf 76969840771084) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1613957) (lf 3277117) (lf 93464394285092) (lf 1613957)) (node (lf 129204361715851) (lf 963849490866044944) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618214931) (lf 13825065036) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974505) (lf 105015709204536) (lf 1974505) (lf 1974505))) (node (node (lf 5301739535) (lf 3195235) (lf 7231889380094826070054) (lf 5301739535)) (node (lf 16443187381) (lf 622616) (lf 16443187381) (lf 16443187381)) (node (lf 8191345281055680184474) (lf 1116994970222952506) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528305946681) (lf 1062972121162809418) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429905047) (lf 1597464) (lf 8117459203021131530290) (lf 14429905047)) (node (lf 1126004372998078618) (lf 113260167282716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 122604673794056) (lf 1892547) (lf 1892547)) (node (lf 1056879) (lf 9002758780282980319240) (lf 1056879) (lf 1056879))) (node (node (lf 4362346525) (lf 16913031292) (lf 1044950569250865212) (lf 4362346525)) (node (lf 13356277897) (lf 963875879145439272) (lf 13356277897) (lf 13356277897)) (node (lf 8255266891) (lf 120952655151140) (lf 8255266891) (lf 8255266891)) (node (lf 3326221) (lf 8707610877302113878028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 909828284765110308) (lf 13356032135)) (node (lf 11745419407) (lf 100065222246416) (lf 11745419407) (lf 11745419407)) (node (lf 2007251) (lf 136353804124246) (lf 2007251) (lf 2007251)) (node (lf 16846315731) (lf 14965997628) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143082815497) (lf 3441009) (lf 882796790993616934) (lf 18143082815497)) (node (lf 7010591510958326464662) (lf 1008905279020367896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839366271999406604316) (lf 9150593972437638709312) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1153058410315284712) (lf 127558314950744) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537361547) (lf 136350381572120) (lf 101160975827000) (lf 10537361547)) (node (lf 516155) (lf 9150422815860589019164) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 1098953083654496264) (lf 7852564549) (lf 7852564549)) (node (lf 2023663) (lf 8117396129536604045320) (lf 2023663) (lf 2023663))) (node (node (lf 319523) (lf 1008913531129298998) (lf 8560199085085080240196) (lf 319523)) (node (lf 99740291179273090748661770) (lf 1135026961187029032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429734148749317144652) (lf 1004413778718703654) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3473693) (lf 76971720015884) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548883) (lf 3424553) (lf 8560199054298754662412) (lf 548883)) (node (lf 127005875364007) (lf 981897981551394894) (lf 1044943972181147718) (lf 127005875364007)) (node (lf 59929625468941) (lf 119858847760436) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194319) (lf 1044957720505810986) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 3293523) (lf 990899676335603748) (lf 10403029131)) (node (lf 63225878454323) (lf 8265123208911926280208) (lf 63225878454323) (lf 63225878454323)) (node (lf 1108007568553951430) (lf 7896026217641687826484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641205941) (lf 1044957722250641476) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10109185075051814371347) (lf 3416479) (lf 828755793951522858) (lf 10109185075051814371347)) (node (lf 66524279119913) (lf 981897974504865816) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827035) (lf 8265123247394833252438) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 630578718649188360) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805813389) (lf 102265520603176) (lf 990893079266000952) (lf 10805813389)) (node (lf 680003) (lf 12080021544) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 76971720040460) (lf 15638257831) (lf 15638257831)) (node (lf 17249050817) (lf 8560199052099731406856) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 828753594659684388) (lf 7158066364012550996100)) (node (lf 10920940896786378440740) (lf 1080987068958376032) (lf 1062970465587003480) (lf 10920940896786378440740)) (node (lf 1843407) (lf 123157785346106) (lf 1843407) (lf 1843407)) (node (lf 1657395039200706664) (lf 1098976173398417458) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 86321394720907) (lf 3244381) (lf 1098993765584617508) (lf 86321394720907)) (node (lf 64325255864371) (lf 100059182333976) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626072694811) (lf 8265123228703135580212) (lf 67626072694811) (lf 67626072694811)) (node (lf 16577880279) (lf 1062972120894373958) (lf 16577880279) (lf 16577880279))) (node (node (lf 1482885) (lf 107212048007184) (lf 97862440943666) (lf 1482885)) (node (lf 1531963) (lf 864776894657396764) (lf 1531963) (lf 1531963)) (node (lf 843843) (lf 14965792828) (lf 843843) (lf 843843)) (node (lf 141304224719085) (lf 1044909887320260616) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826977) (lf 13826023502) (lf 1062957271447273532) (lf 1826977)) (node (lf 12027736550504854511682) (lf 98961147199528) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145191) (lf 14965768228) (lf 16175145191) (lf 16175145191)) (node (lf 3350935) (lf 945832893064970252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 97860561813540) (lf 4764803079)) (node (lf 1053944578863022218) (lf 85771570872336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512451469747699730) (lf 16107044940) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679251) (lf 1044957721445335096) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 3178857) (lf 7453286337776762372134) (lf 9731956875)) (node (lf 30239992635415) (lf 15033171992) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 9298167921729048674362) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 122609640079442) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330428900450345598984) (lf 102265520603160) (lf 9002956961756329164850) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 131951865233436) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 1004411577682149384) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 765686709349597192) (lf 974959) (lf 974959))) (node (node (lf 6509830169) (lf 963877534318641198) (lf 1044956066809086012) (lf 6509830169)) (node (lf 1908933) (lf 113254932774952) (lf 1908933) (lf 1908933)) (node (lf 15906726091) (lf 129755190755364) (lf 15906726091) (lf 15906726091)) (node (lf 3457297) (lf 9002812825677532119052) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541129293831) (lf 3342663) (lf 1044936275599491108) (lf 22541129293831)) (node (lf 131403384938639) (lf 117657408552976) (lf 131403384938639) (lf 131403384938639)) (node (lf 2007237) (lf 136354072559706) (lf 2007237) (lf 2007237)) (node (lf 2007157) (lf 129749620613180) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784716) (lf 3539313) (lf 1044926379994873894) (lf 1224996691971784716)) (node (lf 9076653868811560468630) (lf 1116992771199516696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 1008919572671742028) (lf 15101305051) (lf 15101305051)) (node (lf 1153058410315186360) (lf 1044956066809110620) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698111123) (lf 10940022812) (lf 1098979471933276216) (lf 14698111123)) (node (lf 1564859) (lf 9150449837458353291292) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 747674510333100044) (lf 16443580645) (lf 16443580645)) (node (lf 1958079) (lf 882780298319200264) (lf 1958079) (lf 1958079))) (node (node (lf 1400995) (lf 1135014320695902262) (lf 8560235113882099269700) (lf 1400995)) (node (lf 120410416439435) (lf 1135043453861691432) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091627) (lf 1044926379995160614) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408159) (lf 1098955282677465100) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 9002956940865608237068) (lf 1204357)) (node (lf 1035927981061849222) (lf 1135020368882270286) (lf 8707809069770579001418) (lf 1035927981061849222)) (node (lf 61028197556295) (lf 138550545711156) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 122607492366386) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 3490135) (lf 909835981346619428) (lf 13624270987)) (node (lf 100617462112403) (lf 85764591550488) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 8265006135112823734324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 1099000917779185732) (lf 16980549813) (lf 16980549813))) (node (node (lf 1728659) (lf 3408255) (lf 93464394432554) (lf 1728659)) (node (lf 66524816023577) (lf 981902372551442456) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695256) (lf 9150593984532266614870) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727732084797) (lf 630578720528236552) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270363) (lf 136350381572136) (lf 8560280143281303289912) (lf 270363)) (node (lf 1728707) (lf 622632) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1004423672578670604) (lf 16577781927) (lf 16577781927)) (node (lf 17248952545) (lf 1062924286098604040) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 909818389160312868) (lf 4630585349)) (node (lf 32438747488267) (lf 1135030264486920288) (lf 9003056064037875679324) (lf 32438747488267)) (node (lf 15101190289) (lf 12885524544) (lf 15101190289) (lf 15101190289)) (node (lf 16175194345) (lf 122607895019576) (lf 16175194345) (lf 16175194345))) (node (node (lf 79174300680324) (lf 3375457) (lf 134148203937828) (lf 79174300680324)) (node (lf 33538930286629) (lf 123151745089560) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357895706) (lf 864791189114060854) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 1004418179181199434) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 1008913528579162128) (lf 7305793456577180106802) (lf 5838675991)) (node (lf 67623924949035) (lf 1008892084880736284) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 74773166325768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131228) (lf 6567788562548890320904) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826971) (lf 14631329882) (lf 990900775847247932) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 1008905279020367912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016101) (lf 108858027065380) (lf 16712016101) (lf 16712016101)) (node (lf 3211529) (lf 1062926485121433612) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 945853783786012708) (lf 9597689991)) (node (lf 61026049810471) (lf 9664004112) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 119860592590926) (lf 14430134419) (lf 14430134419)) (node (lf 8255332403) (lf 107758515421244) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222795) (lf 3342697) (lf 828753594928267302) (lf 11745222795)) (node (lf 101717107957927) (lf 963865983540641816) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605901) (lf 1135012667535753280) (lf 68725718605901) (lf 68725718605901)) (node (lf 113643749955257345633878072) (lf 1044957723190165586) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10330573028833030774792) (lf 13086851096) (lf 8560280139982768406578) (lf 10330573028833030774792)) (node (lf 68723570860061) (lf 810733699934355484) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 74773166751752) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 7231925392399170682888) (lf 2105591) (lf 2105591))) (node (node (lf 10805813393) (lf 1135014320159031342) (lf 1099005860212703292) (lf 10805813393)) (node (lf 127556637982856) (lf 136347495530536) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846250187) (lf 134155384815652) (lf 16846250187) (lf 16846250187)) (node (lf 3424531) (lf 8117396131735627300876) (lf 3424531) (lf 3424531)))) (node (node (node (lf 9739988966106397196292) (lf 3293515) (lf 108856349261860) (lf 9739988966106397196292)) (node (lf 16174669969) (lf 136349106503696) (lf 16174669969) (lf 16174669969)) (node (lf 65426915254355) (lf 138553498501216) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724936103172250681396) (lf 891820484734795844) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1187983) (lf 3277173) (lf 8560172046994641551398) (lf 1187983)) (node (lf 31339772813337) (lf 927847081589604376) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766813) (lf 1135024762163740748) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615707) (lf 1099000919389798492) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 107212853313564) (lf 882806687940509752) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 1116978477548535836) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 1004400582834143244) (lf 16443547845) (lf 16443547845)) (node (lf 8658067569) (lf 74772696760328) (lf 8658067569) (lf 8658067569))) (node (node (lf 10773348927599102173218) (lf 1008913531397734458) (lf 1062957271447437380) (lf 10773348927599102173218)) (node (lf 1053955576127045770) (lf 113261375242286) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131957302051044) (lf 1099000915765919782) (lf 131957302051044) (lf 131957302051044)) (node (lf 3522847) (lf 882782498684698636) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 7453376395475658784780) (lf 286725)) (node (lf 30239724216359) (lf 117660831105100) (lf 9003056050843736145988) (lf 30239724216359)) (node (lf 42336231399437) (lf 138550143057966) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 891806191083634730) (lf 7584211051) (lf 7584211051))) (node (node (lf 1138699) (lf 3440975) (lf 127550328635428) (lf 1138699)) (node (lf 131954281660560) (lf 9150449830861283524624) (lf 131954281660560) (lf 131954281660560)) (node (lf 47834326425623) (lf 7896017207143898185774) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114419) (lf 945863680263340100) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805715081) (lf 3424633) (lf 1044926379995103270) (lf 10805715081)) (node (lf 31339772715033) (lf 1135012667535654936) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135030266232520860) (lf 1135030259721961548) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599019) (lf 1099008059235991647) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164982626875817996) (lf 1080971123422527516) (lf 891813887195267128) (lf 10478164982626875817996)) (node (lf 12953526433) (lf 9150566931048665137180) (lf 12953526433) (lf 12953526433)) (node (lf 7047274567) (lf 1004410478438940684) (lf 7047274567) (lf 7047274567)) (node (lf 8658034753) (lf 7453367386077380771848) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335431) (lf 3457327) (lf 8560280119092047478796) (lf 1335431)) (node (lf 31338833174537) (lf 1117010366271782998) (lf 8560280153176907939914) (lf 31338833174537)) (node (lf 12322920488879339913230) (lf 123157516910646) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 1004413779524010034) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 3342681) (lf 990902974870536228) (lf 1155085)) (node (lf 8929061901273753084066) (lf 963856087935844376) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1549304248956297302) (lf 1080962874132234292) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8121147447) (lf 108858027212870) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 1335363) (lf 1044928579018358826) (lf 14161436819)) (node (lf 136902151184565) (lf 1117015860944044056) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101304993) (lf 9150593986731289870426) (lf 15101304993) (lf 15101304993)) (node (lf 114852675792889672658419804) (lf 801715503818375176) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 188431) (lf 12215148598) (lf 9003074058645175894072) (lf 188431)) (node (lf 1459221259480481796) (lf 16107044904) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129454243881) (lf 1099000914021089292) (lf 62129454243881) (lf 62129454243881)) (node (lf 3219847) (lf 747674506507878412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122437) (lf 3391803) (lf 1098969576328445988) (lf 1122437)) (node (lf 10994736881380117200906) (lf 9663873040) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16175079569) (lf 131954281152576) (lf 16175079569) (lf 16175079569)) (node (lf 17248952557) (lf 1004411580903374904) (lf 17248952557) (lf 17248952557))) (node (node (lf 1140973579) (lf 3514795) (lf 1099005860212703268) (lf 1140973579)) (node (lf 12416622771) (lf 12214255640) (lf 12416622771) (lf 12416622771)) (node (lf 120410684874907) (lf 864793388137316410) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926621122665) (lf 1044946171204460618) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642899) (lf 286744) (lf 8560172053591711318066) (lf 14429642899)) (node (lf 138001260044443) (lf 100066027552796) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 801715506838388744) (lf 1876131) (lf 1876131)) (node (lf 1153060609204256988) (lf 8117315064743311228936) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 8191210140627507527822) (lf 16644333688) (lf 1044946171204288572) (lf 8191210140627507527822)) (node (lf 14430036103) (lf 1135007169977434152) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 122609640030244) (lf 7315742795) (lf 7315742795)) (node (lf 3195149) (lf 7231871351402665394188) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 101159096746020) (lf 13355835527)) (node (lf 11745452199) (lf 1134986279256391696) (lf 11745452199) (lf 11745452199)) (node (lf 1810643) (lf 119861129461846) (lf 1810643) (lf 1810643)) (node (lf 16443662515) (lf 122609103093820) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 3342701) (lf 8560118003799113007142) (lf 7600842263877932630150)) (node (lf 135802102669463) (lf 98961147199512) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057693) (lf 9150548936441364922432) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283577) (lf 120952655151192) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959644179) (lf 123156241842200) (lf 882806686598266936) (lf 3959644179)) (node (lf 11658900736126696767540) (lf 837755297698627612) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7852630117) (lf 1044957718224109576) (lf 7852630117) (lf 7852630117)) (node (lf 2056431) (lf 7231952413996934955016) (lf 2056431) (lf 2056431))) (node (node (lf 15101075617) (lf 878307492667850806) (lf 7748542345840383574084) (lf 15101075617)) (node (lf 58829979639883) (lf 1117010363385823272) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930667) (lf 882796792805621798) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375389) (lf 891789696731414540) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286727) (lf 3227943) (lf 7748542315054057996300) (lf 286727)) (node (lf 88859811084653856798556166) (lf 136352529055820) (lf 9002920943954426413126) (lf 88859811084653856798556166)) (node (lf 59929625468997) (lf 12080218164) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 122606955724842) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3162451) (lf 909834881834975268) (lf 2885902347)) (node (lf 32439284441139) (lf 1134986279256686608) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 9150593962542034059310) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980582645) (lf 990899676537126980) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570224147) (lf 3187075) (lf 7231925411090868355114) (lf 5570224147)) (node (lf 35737953542169) (lf 136347495530520) (lf 35737953542169) (lf 35737953542169)) (node (lf 778327) (lf 8265123242996786741326) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 6272523563778688778248) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164998020239958028) (lf 1335336) (lf 8707773031077955321912) (lf 10478164998020239958028)) (node (lf 565315) (lf 9298239962830412316700) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1004413776973873164) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 9002893888271801679880) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597579) (lf 3227955) (lf 9003074034455920082956) (lf 1597579)) (node (lf 57728185999397) (lf 1080983770423492698) (lf 9003074068540780544074) (lf 57728185999397)) (node (lf 16040714439) (lf 105565599039546) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662171752) (lf 1044932977064927282) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887580933094851559428) (lf 3490139) (lf 115454627168292) (lf 9887580933094851559428)) (node (lf 1482805) (lf 1134992876326060056) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 8043744285419708792884) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 1044943972181205062) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147990661) (lf 13087408144) (lf 9002839868166017318962) (lf 12147990661)) (node (lf 136351858475188) (lf 810733698323644444) (lf 136351858475188) (lf 136351858475188)) (node (lf 942181) (lf 9298276029010826690656) (lf 942181) (lf 942181)) (node (lf 139105067245805) (lf 909801896485879816) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319067) (lf 1335372) (lf 107758045659196) (lf 1319067)) (node (lf 1630279) (lf 819754091852234792) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 122607492284452) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293443) (lf 882782497342259212) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1044928579017981988) (lf 1105927)) (node (lf 837765199679471754) (lf 1008885487810838544) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63228026183699) (lf 14362001484) (lf 63228026183699) (lf 63228026183699)) (node (lf 2105585) (lf 122607895248952) (lf 2105585) (lf 2105585))) (node (node (lf 5301723147) (lf 3228003) (lf 8560054953404329705510) (lf 5301723147)) (node (lf 134152768102578) (lf 13825064984) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956933029675162) (lf 1135009369000869946) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621024345) (lf 1098989367538212938) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 963870385950048390) (lf 107214061027352) (lf 9002902918560800620594) (lf 963870385950048390)) (node (lf 1126004372998013082) (lf 117658213859356) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892515) (lf 882780300131205128) (lf 1892515) (lf 1892515)) (node (lf 1056863) (lf 6789167505832317108232) (lf 1056863) (lf 1056863))) (node (node (lf 6509830173) (lf 878301994572759086) (lf 1098993765584617532) (lf 6509830173)) (node (lf 1908935) (lf 1008911876090232872) (lf 1908935) (lf 1908935)) (node (lf 7181262891) (lf 122610311200804) (lf 7181262891) (lf 7181262891)) (node (lf 3375377) (lf 801717703512834060) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 945857082320945188) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 105562780467216) (lf 16040452263) (lf 16040452263)) (node (lf 16443482309) (lf 138552827412566) (lf 16443482309) (lf 16443482309)) (node (lf 16846315699) (lf 122610311200828) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 3457393) (lf 909818389160493094) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 1116991671687872536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861148) (lf 9298167925027583557696) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445854497302812360888) (lf 129749620613208) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643867) (lf 136352529055768) (lf 990893079265771576) (lf 12550643867)) (node (lf 516151) (lf 864776895462899740) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1099000913752653832) (lf 7852564517) (lf 7852564517)) (node (lf 2023647) (lf 8560117987306438590472) (lf 2023647) (lf 2023647))) (node (node (lf 352291) (lf 1080971125167358006) (lf 8707773037675025088580) (lf 352291)) (node (lf 99740291233316286277107722) (lf 1117015860944044072) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314408012) (lf 1004418176765280294) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3490077) (lf 990868890009960460) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 8707773006888699510796) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1008919579315667022) (lf 1062958370959065158) (lf 819750800901554310)) (node (lf 12249124504285601153036) (lf 123157382692916) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194287) (lf 1062972119015325738) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 3342675) (lf 1044942872669356068) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 9298140877041540218896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917328870719638) (lf 9150404814656219037748) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712114357) (lf 1062957271447494724) (lf 16712114357) (lf 16712114357))) (node (node (lf 1237139) (lf 3506557) (lf 7231952432688632627242) (lf 1237139)) (node (lf 66524279119897) (lf 1008919572671741976) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827031) (lf 8855419057754612645974) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 7231754255613330292744) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14832378013) (lf 113260637044776) (lf 1044936275599753272) (lf 14832378013)) (node (lf 1614019) (lf 12214255656) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 76972190007308) (lf 16040911047) (lf 16040911047)) (node (lf 17249018097) (lf 8707773004689676255240) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1089541) (lf 3424565) (lf 91263491948580) (lf 1089541)) (node (lf 10920940896786378440712) (lf 1117015860944044067) (lf 1062977062656868440) (lf 10920940896786378440712)) (node (lf 1974479) (lf 131953878499386) (lf 1974479) (lf 1974479)) (node (lf 132507192107241) (lf 1098983324385181746) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321394720901) (lf 3277149) (lf 120952453791780) (lf 86321394720901)) (node (lf 33538661834789) (lf 105557411561496) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357961290) (lf 9298140896832749518900) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577880247) (lf 1098987168514957382) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966516678788) (lf 927848735286345744) (lf 990889780730888242) (lf 98966516678788)) (node (lf 33539064487979) (lf 85767007567900) (lf 33539064487979) (lf 33539064487979)) (node (lf 843811) (lf 134155384815679) (lf 843811) (lf 843811)) (node (lf 141304224719069) (lf 1062924286098178056) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269911) (lf 14362632278) (lf 1098986069003108412) (lf 1269911)) (node (lf 12027664488512300269574) (lf 927840484519739432) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016103) (lf 107764957872164) (lf 16712016103) (lf 16712016103)) (node (lf 3482023) (lf 76971719819276) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 882803388063301668) (lf 4764852231)) (node (lf 8633913991695749628042) (lf 702640711807500304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668770955282) (lf 16643981388) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7852679219) (lf 1062972119954849848) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 3211625) (lf 8560090982201348735014) (lf 9731956871)) (node (lf 65424633258023) (lf 16107044888) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817037) (lf 9298276008120105762874) (lf 53332555817037) (lf 53332555817037)) (node (lf 113643749955258445950812216) (lf 990907373118521426) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573015638421454856) (lf 107214866432024) (lf 990889780731117618) (lf 10330573015638421454856)) (node (lf 68723839311931) (lf 136349911810076) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 909801897895477256) (lf 1990851) (lf 1990851)) (node (lf 909407) (lf 8560054936911655288840) (lf 909407) (lf 909407))) (node (node (lf 4362346513) (lf 981891932828155950) (lf 1062970465587003452) (lf 4362346513)) (node (lf 1613961) (lf 117653516156968) (lf 1613961) (lf 1613961)) (node (lf 15906726059) (lf 129749620613156) (lf 15906726059) (lf 15906726059)) (node (lf 3490065) (lf 7231952416195958210572) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271621) (lf 3162443) (lf 1062950674377408548) (lf 13745036271621)) (node (lf 8781505959233624260750) (lf 119856431841296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134155184259268) (lf 138553095848026) (lf 134155184259268) (lf 134155184259268)) (node (lf 68727329415221) (lf 129757338239036) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1224996691971784712) (lf 3178869) (lf 1062940778772791334) (lf 1224996691971784712)) (node (lf 1515577) (lf 1135007169977434136) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 981902372551442508) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410180968632) (lf 1044957723861254236) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12550627467) (lf 10469531676) (lf 7305793459875714990136) (lf 12550627467)) (node (lf 1564855) (lf 963856087936237596) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 1004393985764278284) (lf 15638241477) (lf 15638241477)) (node (lf 1827007) (lf 891787497708158984) (lf 1827007) (lf 1827007))) (node (node (lf 1466531) (lf 864793393975787578) (lf 8707809066472044118084) (lf 1466531)) (node (lf 129207314768011) (lf 98967723868206) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104396091621) (lf 1044957720237375526) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440927) (lf 7305793435686459179020) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 990868890010189836) (lf 1335429)) (node (lf 8486322024707295297670) (lf 981902379597906006) (lf 9002956974950468698186) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 105565330604086) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 882803388063408178) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3178841) (lf 945864778902454308) (lf 11476885643)) (node (lf 133602945179827) (lf 10469212184) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526963769431) (lf 9150449850652492824628) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547829) (lf 909835982755938374) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 3441023) (lf 1044928579018129450) (lf 12013723795)) (node (lf 66524279021593) (lf 1135024762163740696) (lf 66524279021593) (lf 66524279021593)) (node (lf 12986944728738600517664) (lf 9298167937122211463254) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 68727329366109) (lf 8559919828922833928200) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270351) (lf 138549404860456) (lf 8707854095871248138296) (lf 270351)) (node (lf 1613893) (lf 13825065000) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1044957718492545036) (lf 15503777959) (lf 15503777959)) (node (lf 17248952513) (lf 1098953083654438920) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 3473719) (lf 91265370996772) (lf 2483134469)) (node (lf 58827831894059) (lf 1117024662070427760) (lf 9003074085033454960744) (lf 58827831894059)) (node (lf 16174932113) (lf 113262583201856) (lf 16174932113) (lf 16174932113)) (node (lf 16175194345) (lf 882806686598291512) (lf 16175194345) (lf 16175194345))) (node (node (lf 85771571798154) (lf 3408225) (lf 1044956066809085988) (lf 85771571798154)) (node (lf 64325524332597) (lf 136347495235608) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439179) (lf 9150449851752004452406) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 111057050468426) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175955) (lf 1116999919636250640) (lf 7453367409167124955186) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 1080949679992406044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 122604673597448) (lf 1892581) (lf 1892581)) (node (lf 1153060609606975724) (lf 6789149491433807593480) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1237135) (lf 15033720928) (lf 1044943972181000252) (lf 1237135)) (node (lf 14430101703) (lf 1135006070465789992) (lf 14430101703) (lf 14430101703)) (node (lf 16712081641) (lf 122608834625572) (lf 16712081641) (lf 16712081641)) (node (lf 3227913) (lf 1098955282677268492) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 97862440861732) (lf 10134560903)) (node (lf 61026049810447) (lf 819734300642836496) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309248211) (lf 123159127523406) (lf 16309248211) (lf 16309248211)) (node (lf 7718199347) (lf 122608700391484) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 3178861) (lf 7231952430489609371686) (lf 13892706443)) (node (lf 101717107957911) (lf 1008901980485435416) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398229021) (lf 7896134310629814681664) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905775554793) (lf 1062964968028889170) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269787) (lf 113262784528408) (lf 9003001997752602951730) (lf 1269787)) (node (lf 35738221977629) (lf 8043591149838238384156) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315726437) (lf 122604674023432) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 8560090965708674318344) (lf 2105583) (lf 2105583))) (node (node (lf 12953329821) (lf 963877534721294388) (lf 7453376426261984362564) (lf 12953329821)) (node (lf 1663051) (lf 138546787221544) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 1004396186532397094) (lf 16846250155) (lf 16846250155)) (node (lf 3375385) (lf 8560117989505461846028) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740061023700435124228) (lf 3342667) (lf 111055640952868) (lf 9740061023700435124228)) (node (lf 16174817425) (lf 138548129792016) (lf 16174817425) (lf 16174817425)) (node (lf 48934106587159) (lf 136355548954736) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724918087124272316468) (lf 1004411581708681284) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731940489) (lf 3309941) (lf 8707745999584586399782) (lf 9731940489)) (node (lf 66524279136309) (lf 963875879145439256) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 1008926169741606988) (lf 16980386013) (lf 16980386013)) (node (lf 8389615675) (lf 1062977062656868447) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 927848736091652124) (lf 8117450199120411656248) (lf 1286173)) (node (lf 11806492703664705601592) (lf 1134992876326453276) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008067021611204) (lf 828739303625916428) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067553) (lf 990866690986704904) (lf 8658067553) (lf 8658067553))) (node (node (lf 10773348921001831055364) (lf 1116994973108994106) (lf 1098986069003272260) (lf 10773348921001831055364)) (node (lf 1053962173196812426) (lf 117659421818926) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554573168874) (lf 1004400584847409194) (lf 138554573168874) (lf 138554573168874)) (node (lf 3178789) (lf 8117450174931155845132) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p36734 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49bc7b5917d0f521e948c583930aba4a3c9378f6b20e208c40f587a9020e466c2ae92688def1c2c3bc46f38dee1d7437947a9807641c23d2c7a90a8a15043d28391230e10a41fe47a58f5249bc7b5855d0a8a1504838823107fa07fc3ff87a510d649ea952d28710051f7e44c891b0fbd1ea69378f6b0aba02647ed80390f5245f41c783a724de3dac04c8fdb0072157443387b1100e41c4470c23103fd1ea69378f6b01323f6c01c80a3223607bc083919b0aba15ec8389199046217240ff87ff10061e943d488cb11c24a8c8ca846323220e5432a853d0b0e0f2c8c352a38e3e10542f852a1a502217a947c8070f62219c1d3526fa5424664838928f020e466c2ae916d252e201c3d88867254246642bd917d071e4a3c93743a1871e0e82950c5e5020e168c1eb857e83fb07ac0fe529f83d600fc101529d8b8e17b294dcfdb080e462a938c04524e14a668b6929783d64a561618202a5270e3c1d452918b9217b2947c57b20e2010c8be528d817206440ca81c6a5170e942f8928990c64a1e48188e0a4ef18941425269a4d20802938c0ff017942ce16187210d01041e93b927120e215f48be80430aba151c29f8e4d1c9e07fc112823121c63dac030821b04da041a40cd0b31031041e2a38545008e00d40048107010949c6838857d22fa010c1c785792332157493f83a520e215e48cc8087004615f48be804303d615742a3853f10be219c3d287b11032201c0ff822521c6086c133825924e2446a93fc4050826462c04c8fdaa4f7106c21491870b0e01541dc5277900e1ec443390710afa45f4021838f24df15741d3526d8f5a23f43405269858645b2933c24710321e9442f83a8a1831af40a682f090ef21dc859c90f10bd42c643b890f0ffd414633787150555412e35e814d093137560e781ad0a421fcc48d88bc8fa303342f885ed0efa1cac07b8913122a1f426dbc1ad115624543fa4b158dbe1b943bc490b827a1a940ad86db11af1f94463890a90171c2426741178736045a2f9c59505c601a410e45ef8be614b42f742eb801204da08cc5c7081217c208bc5e101460ff203cc09704ce094a004c119022e071a003c0c501d2033403b80790196002446b82eb007600dc06180bd004600b404a809701322c54003880b017a0264061847503320f2c32485ff0bfa174c2e887410ec21e4c2198448901737648558475033211ac86490890e8a430485984cd0e4612c45924007807614fc2ae857b0afa37646ea9051215643240ca8199038e173c85d908921821b243918007101641dc9369044962b36dc825819908d60f541e586491ba642a485f90b10bfa133425885d108662c52825c3d5218936de2bb857b21890bae46b803d007600dc6dd8db72132192406180bd0bfe06440ca8199004600b404b80990e32071c825908f0b9e499c84b92690bfa15242e985d124de1cd43bc927705d6087293bc03d007636dc13b8284a4df19242fe85d30bfe1d043ca828aa4d300f401d853f0aba15e484d92692072001c834926d85c60872003c6cb000e000c93687a510320912934c03d0076202c3649092a4cf19242ff803d007636dc6dd85730bfa15242e985d124ce1cd43bc86df0b81499e32485730bfa174c2a485ff0e821e3c2e0480b8b1249fc2d8927b1015235e01e803b0072499c7d7847507963efc7db8fb10ac21b242c3927711ad00260658077019a03a4062926f001200dc05e809907962b3c56187478a32188421947458e8a1d6c3a3524b83ee0b2c9254009807a00ec01b80c3017a066404b8099212a412c847840924e621f4004481391aa16c2004c009000649a23dac7b5102521ce45d8872a4eb099c142526f80f2033401e803b00723ebc93a926f24cd4a1648d88eaa507243c43b52818f4a21aa93fc00700021624107527d90d649ee48788d4a4f3243c40c527790e616c43d888daa4eb11d47df487990da21e2937c55f007600e401e8faf001200041e584711f623edc7dc858707721b2438f926f10d549ce003800324e31724122526f8f4a49b646a88f724d5224e3d6889291af0024000858707711e9e3d388d6a4d716c4299867a90db1e9c43652698b8e0fb243ec87d1041499e01e803b00723ebc1ea8fbaa4cb17c443b890f11bd498e3be863290fb1ec443e480d901a244440d5261921e202a417c82f24bf240c40e525d8b1216c292dc0f924b3230c92bc8f10fa9180e0a3814b006917fe30185410bfd49560a481450069494e3848171099d494606580f68f7301b410e438386d60e0a3dbc60d0f12143406581d90a4622f446187b90f6e22a43ea88ef097a03d42068630a49f0b1c08d82a8a49b4934927831705fe2bc2927d24d197e0bf4582524d86220be41878af4a497046c33382a8a49306c40db819aa31b49248bf840723194926205841122f1491e5878d05094233ea8ebc16d02e20ffa8c7d1d7231e104c8bc51d7881a101c8c151ab882646aa829c1b30372066a7e7d1a1058641ca159c2b31fe610448eb42b38826103c7f741ff83d607fa158c2b10566491a15acfcf1f5a0aec7fa42b3856a422c159913a8563414c15f82b1057a419215ac2b505824152923d24720a7492415c82c320a5492683c82b7225d491e8339129057645d2922c06500d2071a1d1c38f0745490e9219023082248d2921c413081e407a920c1db0701) (ReplayFast.packedGroup 6 0x24543f49342a52b07ac2b39294867f0db419f44bb8a1a12ea244c50f09111236287848c8917143c24544238a22108a210c5110841109e288842687d70e4c1f543ef87260fba1f4c39307d1115e1ca84568a43142c290451d8a16147228fc50b0a3d4d460fa9350a69f14549a7534983b64d2299ec3752679202e28a880aa62f0dcc98b531d83e64c72992c1f526494c661ba9318a6d3076497d52b18f1a4ac2981c5cf26054b6e1cd92daa5bb0e6c96e52e18ce24b8295dc39b25754d9e2b5929ea54f0784953505183ee4142956c36d25594b1e1cd92c6a4d30e44934525389fa494a13bc37904ed10ce28c8432849f07d4127425383ea094a128c1f504a1132e28a84ca88030e6c20043fb87360fea1fcc39b07f1493e0fb924e85df0ddc17742f386ee0bca17ac37705e90d461ba835086970dd41a5434986ea0d2210ec1f3043908660f98218843f07cc10f425583ea0952152c1f705490aa60fb82a888c30e74230421783e6085a24ec5170939126e28b849a8933145c24c42ed86ee0bb2178c37705e10ab60fb82ac854f07dc15342ab83ee0aaa12bc1f504ad0f261cc83c887fb0e6c1fe43ff87360ffa24ac5170929125e28b849687170dcc1c545298a2614a2269c51509a5133e28a84ce899b145426644d18a2a13428ebc39b23ad4d2e1cc934aa61b07d4986504b8a2e412a93dc1f724f543061bb90c08be707cc2f95365808e4c7c09b53638aea1a829b0c15926bf23043f1c9090fc54d763dc821d0b2a0f723fac7f503594d6e2ba85c126b3152c35048159212205244ec8c7113920f6484883ca6af19fc9aac3a726a7219c47f535184d2026c129534f82f2202a9a6c06100da0f7213ac77904ea071a9a5c06d0b3e0f22070c0e101ba00d21d3c38f074d4d26285878d0a414d1e27f8528a68b1c2427e8740a687058c0c4534182f203540e3533f839e23240c487f190ba1fc2993c1db264d4cf6385834aa677092c1a545258a16149299cc6130c22156a99bc8c1120f24244835335a66a4cdc55b830515694cde18e830b17814cd618f830906362bc2999c5950b814cc6030804701094cbe1338250a65b09bc31f8282a03310142099018978b1d743b2873c95eb2f1457a4cbf997e2d5a995c5170d720f1424d532987ba10a41e453278a161e3429092b507054c961cd85e10ab532fe624835518710d361ba834c97a31724045853d048a234c411c84f10452f165e8831906062f125e8cbd1060e32fa57acaf5157e0c045825323804200a40425321a6364c7298fc02501094c76030821ca63716742cc8778852f07c414b53198e160d32954c79125514c5e3ca838a8f8322ec3e0531583e6165410c528581960dbc3068789257a18cc412d28510494c4e0658264869f0dd41a7531186ea1c2c1a7530f82de066a986c5e10146095264bc08b0b9202bc64b9016a617158c2d850298c3e186c2ad44ab88f612aa80bc1ef0116091a7ffc3dd085e0f2264fcc9f202e3ffc2029028a02f327c80b8403200549362b183a6a02f102464f50138856100264fd0172026103c7fc4c97a4f21f12577d24d15de327c648831d192d327e181830b193d2bbe9268aef15c60c1457253098eca1d6c37a53078efa1caa901c40b080e480a982c04107514c0e0f78091048d0ea62b483a8a4cf104c2b485c9071e07bc045804124cd219e45d8866a60315242a587168f73167c3dc481d8ae61654965480f86e61e840f3838a8fab1e543a146a983b21e24285860d06e2032c19a88bd1186246c47887f3104a24643ea88ef25fe099407a80f70c6218cc11d858900a6022c01c85c90abe091c410881d1176240c3d788cf101e005c29e8211027e1aa40d6875902be1be41a752ff8c1a0dc40658262a5fb1e041c052fb8a161e2429152f98ace00ec94b52f78ace1c842f852f58ad617240f7808b253e0914979d2790ffd4bc6965878f0ef14bbe1cc85190a2e0f22976c6e30dd61de2975c277013a03941fe52e981220912416c90f10594b9e62985eb18f94b96972822d044e40e2972d0df044641a2971d2e30ade15ac90452e3a132159c84d52e1824e118216cc36f05b11ea63d48860a5630dac95843a5807a0e9296fc39900ce03941e452dd81320fea96dc17102da0fea96cc5170c0600d40b581c6a5af246c41252d58a16148c0c392d3917e4b4648a87e8a59f1a9c95752cda50a220a965c7070e0a156a964c4db18a1030e2ec8622817f02fc00d80c2843707cc10d52c781320ff23dcc1f30f714b162ee83fd07f200b4386855aa58715d437485c097ff29d413c8bfea583059425e52bf8c1a18ca95ec60d040e099295dc09907fd4ae62b985d50bf94ade28581db2562148c95ac859118b231c46252b386de0c04958c1db07094abe1b782070c1a09940d382daa55b1c0c0b4833ea5570dd438992a98c221de2953c5130a0214a294cc51506ea1c543bc528f8b6e1bb293fc68f0e8149ee3388127055132f618c8307197949be2b28200a4d3163402d83ba90d7088c3dec1ff0f6301fc3d6c8010f5324443de41078aba041c8cb85770aea41c48be919b00864a648b688070f62219c40287ad11fa041c8cb857722fa0e3c83880430aba0ea408391970aea466c2bb917d0ae64664838855d0a8a1504202927f081e462c8ca83ff216612fc32a91908f4b041405e41078756)) (q (ReplayFast.packedGroup 6 0x4dbc2915459873a0e6c2665457834e03daa2ac6ab05b1514e0128136a897512c0ad54518fe62232a27c07101ed51369c080f690971fbc425544b8fc61f723f4c4e70fd1512622c904aa88f02c4a22c7cd10d1510e3d78820a8831e9c430540786ea501aa1fc047265200d2a1ec04728774ca4042423b869e034c11d9404a8731f8c42a8384a86f213c0b286fd035a11fc25d54359f0643dc1119088a86711d43a241e58f260792a18c89b118150be30580cd27eb4fd421253f38a4649649f9542d915622faa15d3a7256150a60e8807b01ed062e1c1818b284f1fbc42c5425819a03d2a11d3df074d508630580cd25f9507e2f593f6a83b2264a0dc8bd0a49506605b92d8a82f183495e88250c6105ae0b5816d006950560b8819a85d3071c17482768fef495c3fb5413915622120aec52526be0572a08c877074d1ede0b487030f6d503e3ae87650e85239e3e688e6a68b11b49a2540d8d6a1de2a05c3e12813183c21254078e1e0d34335c66b0ef150163078262a807077c98754018f4e20029ffc85927fb231429253fb8bbe095a9fcc70909ee1d0a920c79324814fde065860d25f94ef61b193bca7eb4e0407a53cd86ba4f329f9c0cb01e94fc63b68276a7df139c9f6c77f0a454fae46188ef24ae22f496b80cb0c1a4afc48d822b01ed4f4e1b193d2a7d3175c128472d87061cb447ec8fd10a51f1e3d387c6a6bb076c9ae53e7a71a18c29f2c52526be056a9f1c7e30fa54f860d293c8a7bf202443453dda4b214929edd2d70f9d4f6638183e109794f5e92a82f2a7ab034c21353d3839a139c9ae53d18e2a134a0b0c16103114f3e92b80f4a79b058c273933ea73b182c9ce53cb809202ea9e4c383274e03d29e3d3910c614ece2f5877d09d2059437e83e10e5a4ecc25e53c582d212f29e1c06104354dc69b88522a783165410d53bf827a056a9dec78107054eee0b884d0a773182c21253b782ca13849dac6fd09794ece4278916a7634a942f8463582f61c54268462f8c6a1d3431753af839e148a9d6c1cd275549060f39240a7571e2c1c153a981ee4e9e3eb8858a74b140c9c553a38f1a0e0a9d0c523273f2314414535d8f1a4d729cec0cd08494dae066936aa737495c07b53998f12182c9c68632a72f23bc3195395813203029c9c70909a14e4642d88f4a71f4b443f041e583ca49029c6d3830a494e2e0f08528a7131f9442c53878c1618ca9c2c52327072314479538191061f3a9bfc60f04c94df62ca931ca6f703dc3ec8632a6f3224c43253778dfa12ea9bac5ad26e7189414553718e5a4dbe47e88bea6db4da49b5d25901ed4d769a08382a68f0e049a0c859118a148a99dc8670ff14cd641187faa65f04f40ac532980ba017c0e353218f5e1fe2989c5730b81496e92d9368a60b06b446852fd81ea18c43ecc7d911e94bae02280b925d3008c04252d58ada4d5a967c6fd121d4b1606680f6a583139c29052b7824e19c415546a986ea1aa213ac37904e94a36024928ca5670e6c9944bd183de2f42809c39b202537562858dd4a5170e3c945526b8ac249aa3dbc4d70f6d4aa60f9935ca54707cc9905297839e4b52947c39b25d549fe18492ce90d700ec435490b8946242a859c56f216549be2b392a2a49b0dac95b52418a264d1a901c51526812bd61bc933a924b1034901492388264c12490c03d2499247e38392a8923b07cc997491b86e24c4a48ad33515e920760f9881c92270dac97e43a9871e0ea21d2c38f074924462e792e8921f143496049098ade4a5a481c1eb24dd23c63c692b2918f0e6c96248bb8d5e4a3a457c78f24fd01e60fa8078870b0dac1c2426386e2098a121c1ef0485091e0f78246848b07bc12243f187260fc2291c50b0a450ed61c883b487770e441dd42db86de0b6a108c1ed042108360f6820c841f07b4107420b83da082a132c37104c90fb61c983ec84c30dc4130420183d60802120c1ef0481080e0f58202853307c414c485d86d649021c0c36b07010dfe1b5837e86fb0dac1be4455872a11521dbc391076d0ee61c883b8877b0e441de4451872a1142229c39508a512e628684b8897b143425e44258a22109225bc50d096d1fce42e87f290b7217442d484390ba210a415c85d10551f6642e87d8835b231c0d647ef918e1fba445c8c71115213e46388ae8faf231c3eb47e5918e1f9200bc84f002d202642788088f9b213c3e647c3909e1f0a418c84f10611ebe45d87ae914b22ec45247cb91761f2a44ac8bb112923be47888ee911323c4444482791e2209a40bc8f1102d04564848114906f242441b489b9212226a3d9c9150f6523f648a8912915724544554881922a2202423c915108d20d648a8834919b246c46647db92361f6a454c91b1151226648d88989107246c44148459236211241cc91b107123a647488fc916f23a445b48a391d2228a426c8e9109922d648188b490f7240c43d47c992061f22450c91111411ff648787fc8f47243c3d1488f921e223a3acc9210eb12466492875891a724743ac48d192461d62467c91f0eb1233648c87588a7b233c29e48cb919a14f23fec8cb0a791fee469853c8ff3234429e41ad8ff606b23fbc7f903591fce3fe81ac8fbb1fdc0d647db8fe606b208ac7dd02291ece3ed8114802f1ecc00b47af8f5e005a3d5c7ab002d1e8e3d180168fd3073c2858523117e) (q (ReplayFast.packedGroup 6 0x4d5caf7c0431ae557b628b85150ca219546c995eb823a1182af4cc1b1b060b0c6b955e78b5a18942fd4cb1894632c2af2c39d25c1578e0849330a84321843d388690f86217c94085872b5a01542d7942100fd57866c5934b1aed577e28a851929ef17541fc525d8ac6145c28c94f71b164d2c92e8d76a7c3100c2088d8ea74b1e4c9d2418b89d202b40e5877d06c64f840c555dd8e2a05ec1a7472d8f021bf4396556f8b8e52662b4956e95532aa4a4c8aaaabb71e5c37a46f78f221bdaaecd4410b5d575e2b195d58da208a42d84a9195222a4aae9c05b041d57462ca95a8ab9f19242ff555d811a102caae55cd8aa20952ae5c4552b9300341dd55c7aa521142ae2c6c9094d570e2eb8600ab83175c2fe55bf84ce51eaadec6490bf956ee2ea83fcab7319ec2f585acab6f1b242d655b584a656ce2a4821aab6317841ff55af811a10340584089872a044404487a287db02342e383ecab5b161cad5c055077156a616e821cab4f1c2c39f55a58b1251b2ad1c5870b610fb620683ecab430b74154559f88264a4aacec69b0e7d526e35e949aab37010c1015265811a171c206926507d9566601f803b1e2d565e9bc9292ab2b15c4a8855938ade195c1008297105a1ffaac8c1cd0315563e08280beab1b044c32f8456ab1710142e385f0ab13004414c558786ae3032486c85b121956161bb83730651238e47488e2ab070a6441887faab031e1c1c2557f881e0ea2abec4bf07f555ee32285fca8870244a218910aaf349841075577803a00ac05e5575804602f2ab9c17f017d55c600e802b017555be94992890bd955b685994f1252955ae1d3937908a955a62878454aacf17242f8835d260555962a185510c01558e2f592fcaac3007401581050175557e2e4926eaabb12c41f752a5a54a17b2aadc5870b5d54eea9d82008f5300f41d387a900fd556643987f8aaaf4a04aaac85f074d554e40c9292aaa31524300552186ea0ddc1bc82512a42093a3eec83d0fb9553e3248282aa9b14fc2a485fcaa9704f4a4a88d702b1552631285ae975f17549634ab395662ebaaa3c055010155162a886a0aa830dd41bb83792a82085aaa1c04328460802aa0c025055a152c10c553f854e0a942a58025043d54f604580b09767010c5d9553b900e219c94955398086508c0ff55378bc2028c12b553580760aec4815533a80216baa98c5c90ff90496a978cf9024a2c22a97c479248e127c2518b0ca7fb4ff4420552d894a3452a95c3bb08aa54a6449887091b315842d888d911d219ec27184dd1a4d2a662508d269523128c2528a9095272a4c52884a115311eb63d681feaa4f144406981acaa4b1a5c37655238b7e1bb2a90c5490046087aa8fc5d52575547601180ba97674a4c5d98868aa37509c0c4551982a60202a8bc08d100e1f2c05955158852045aa89c5652a23010ca118202aa1f161c1da550d8122173c1f7550b811a02caa84c1270ce20ab2a83c5d50bf149b69368804a9ff53fc058400380060014123882f053153ee1ba837929f54fa61ba837927d1541604580b2aa070cdca80c5c9202d53fe3e48802a9fb1b2460d54fb812e093aa7cc58700aa0eeaa7bc587261553d602194aca9e7197c0898454a9e323a440254ef86f20dcca76c281088a0a0aa75c6570cfd53a62b7865729cf19fc4808bb39012080a559cab306020c1c5724ab395660c0c5d954e586ee0de40308216a967128ca5954e386c2244aa70c36d0dfe2332a6fc35702861aac14782f905b2244c41c8850a7931e2c0eb93c8a9bb010ca6dc3a127be07fa335c66f0cd5513e2d1944f07b950260699408a9b3516c393545f918a213c291819d09794fbe26c86fd0efe073c9f7836528bd51a60ec80cd28d21492a6bc03b045a15bc16094d581021eb410054d380a600f404087a90745534609e8785299f0754a66c1590fc6532e4608524a99305ec38a84cea98f1e3c34786f0a8c31dfca3054c58f321bc206ac0d501ae00d2a61c50129831e649c554bfa74e0e12a5ec1630dfe0cfaa5dc77f09b2148aa5cc1d9284952de0ec8524a96b1aac0a182daa96704f43528488a96320f442454af90121feaa56c571074d348e25284a11a450a7692a8035053a0bc2a55c60b0c6152a647787eca94f1a9c18586d4a94b4b9c63c5229861648a2a51c30b02761a9c16d54a188ca134aa4fc5ab234548fea4f91a30d9a48faa4fc6c90da2469aa4ed49d18ee136c5ac549d89b2139c5a853878b564e1aa4dc14d09394f960ea93e4a9331364557549783aa056aa4ac6a50dad524e09d813d184948a609d9484a3d7327c49291eb082648a2092c4a5248d04860928121038d2a9e24f8aa6a9234894811840723f9523e2f58c82a91b2b6c2f58ad6a917116424a5489a6be0552a43c19b261e05b412a5243a48647eaa42c78503aa12949f2548383a60d843c0830f070152061ba816f038d51fe0b7834ea8ab050ca2a547d812e51ee2eb8252a747076c9d153c58e064f12a3cc16f263151de0e5877d015a507aa3ac0ad03964fbca39d25901e951c60a186ab035a210416c47f78fee03d2a37c459093151b60298210a8d7073c9f7484b90960622a34c42528cf2224461536f827a06b2956c28f25594c1e9b79306a8cb046c1525463829a126aa30c52128bf4dbc395545d90862462a10c1d128414dc63bf9370a8b7) (ReplayFast.packedGroup 6 0x579c6ec48db91fa13b428b85151d8a3bf404685611dba236c7488ef71db20e749708e2d1dd2195c36493570576373a77bcec511fa02342768efd1dba236cb0e4a9981d2189422448db89da3bf42b087610ede11ac76c86ed1dd21b2474a83930a26145c28a85191dda11ec756934b079a37cc6b181ed00a608ac2d888d511b61e8c3e0844d15320202776c5170a2a146468c8d0d07c233ea76ece950002001402080391d22358c23583cd1db23ba4756865508f654aa74ac5170a3216242c38e279be64d2c7564e1581da1fca6e9c565253d367e258958c9a6b199c08d82cb055523f623a84ed11fa36ec6e78dc30ac6010420894d3011a21a43e68db5030a02ca47ec4ed08ea11b405381b5037a14540cd88fd1d123a0c7488e5f096206145a848fd807e15941d3803f0aca217c4349283111e1f34404959b03fe08bc11282311b3e101c04680b3016203a469a8e6f1cd612c447e4d9f9cce0adc6cf48fd8cea563447e8d9f9bda39247138d6785ba492a47ed58d080e02341f580b307de02c429c80e90396033422b810f022223f469ac1851ac64cc46f948fd8a1234d416288350fe913b66e98d9f1ace13b4239961f1ded13b670a952d1d2a374c6cf80411ace23f423684731dba3bdc77695ff0746217c4348865111e1f3445b80b309da004425084529d9315c4acd4e159c2a3bdc2398d669cab007498f4e159c2a359c25896249c2b3b246b38e551ba6367ca968e95008257fc1d188690f9a57fc6e98d9f2bd23854045952d1d2a0104b104eb1aa0a51141d44dd39ba63bb2739c5150a324b726e9cd671ba639562398ef69c634a04447845508a614cc1f083b49ba7359c28a85192bfe374c42f888f2c1e39cc23680491dba11ec72a8eb11c6204da739c8fd2c1e1284aff8dd310ca22dc0bf84ed09e6359c28a846d1dba39cc25887251d92547c780560fabfe374c42f888f2506359c28a846d1dba583ca8f8ec90962114c22880112c6314e41f74e559ace070c3b081b50ede0b2c16686971caa0e2c1788914ac1f3c0426a87690ec2145c73987430e4a31ba6e9d52d1d2a0e8c0218dd2abff54b474a84032c1d56960808084aa5b11d46b34f0580b616341dc4d67aa5a3a54b1d8d67007a58c4aff8ec9080e367c2018ef71e0a15b447e85130a2a119c0cc8eed1dba141c32a8719074e2194474867b09461294ad2563baa5a3a54b1895ff1d92101c6cf84031dee58e60809600aa5b1464b1885152c76367c96e8ec92a5a58e2b1dd63b1d92102cb1c563babbe3c0420a963988e23bdab1bc4a51a191eae44987aaaa5b54b4258846b1db958d60ea87850a4258ce99b86daac6358c447e85130a2e3bb425184a519f158c63b085130a2e1dbc77686ed248d54b647e87610a26145c3b785151dda1bb4a968a991a3154b628985170a2a128ca96562f827a0754250877f26c21482b16c31f121558ae250831729a158a603192eeaaa310141d04ca38a7e55425aecca516ba136c6515627ac2e11dab12c46d1db9588e2039292ac4302ccb0fc1851ce558762258476ac3703a414056198a2e145428c83fb07f200acb09c55108c157ee239873eabd3145428c80a30bc21002592c66705552aa620f841d260923f647e95e9164a11cc5544b259dda23f4afd95df1d9211cc5924df78a2614646fb4b25abd21d84289876f0a322c92afdc8fd1e0257ecaff84051d912c963768b2507c237de58b849f16312c962898515164257a43b0876f1dda1bb46fb4aa98ec2144c3b78eed0dda54ba47ec5130a2a3bdc55488fd164a584c59448fdac323bda394c8fd0e515866289961909b22b52b0cc51515a5585e28b85152bc938c6015802502364bbc71885492b1a10042588ec8ac2b136c58554d388224a4a554cef72bd21da43b08513036a06f428a87410e862aa40cd951f1d9211b476e868f09623bb45908df7893e2c8a554cb0d0ed21d843a08aa91dee57a40e185170ede1464776868f08da11d476e8e9508f63ac49a58df702360bd41974df78a32145c9a58df7026e01240238dd31b3e359c208822329a52c363b4876115d71a743a04aa98ed21d8455487411dee144c575961516521374586561589b2584e26b8b1095d73bdc289851516422c942718b0a95533bdc28985152c262bacb0a869d1552585c59084e71649585e26d84e116515856b09813315d73bdc289851515da2bac26b8ae6ac2739546e982bd1ce558463b487610e81583eaff8ec8ac1b034ca0255a58a2e14542898d150a32342c67c92dd2b49582e28b851519ee136467e5609839e581eafa8522ac0b12a4b01c8a110c158060cc80beabff145428c92dd2bbe367c2098f00abfb059494b55fb88e23a529cbd397070957e63c493692beb4e0c31955ef8f160dfaaf4c51715a14e5e9cb8856ab4b0f84764542183b61e3437e84d906c2538c9f0c8fd0e55497628b85190bca367c2b18d992bd257d492e86c10da21b3c6c082cd2bde0e9c42f886924c220246b98201284234ec9f08d8b269635dcad295f785a20cba9f0c8690f864f82a10c2cd008e50846be82b71b0550860da81bd023604dc239819aa7c35084aa3525dabd257d46cf856324ba236c43383a12bbe4f842398d9cabeb367c6b98225046235dcaf18d3aabe7011caf8c109010957a66cc8d9f0ac61d843b78da70dda1b24af482af2bda)))) (q (q (ReplayFast.packedGroup 6 0x145428c83f90a0e170c238871925163812700c415082638442388e049bff05fc01f95e9014e1da40da81bd03360d3c7009405100e4d9c94a82b71c3634d46ff54058f9657a428a851907f6021c0598471082638126a2c03f0aca07fc47082251a8a578c6ef4e67abbe0502698c11b026d240ea2083a68fa3144c28a850702fe1b1694994450165050636285130a320504698947b1cce1034aa784710fa236eca02956f1a7e189408484488fa334c42e3947b09da157c23385170a3207acaae81ff11c21f4411289031a8555761c987ff100e219cb118e891d3a343432a87fc8fa301c40f58d31081a171c046839328f613b42af84d503fe4d9c112926d074e55bc42f886910c6169c94187fd0f9a4a1c94583ed07de56bc05986fd0cee072c1b287d0a80b1b140a08e67280a36eaaa7c4730d8949b66a895e31bd1399ea3d8d311b8611cc2768ed11cce119c75e86550abe1c8494a82c324d9501627686c5028234c420685c7011a01c4a3d855f09aa0e94945885f10d2218c93c926125061f3494383ed07de56bc05985ed02ca03b4075862708e60f741d78427110a2234968882b03121c84ab38f01280a536e2c480530456083aa3dc03f008211c46dd4d319a6200fc6ec4d319d9a02342338ee109da11c42398d311d323c24778886910ca158c20386550d921f3447480b30cfe19ec1b28e7691c315944704d3189da11c474c891d8ac60e9a47eceb5269637e20a0c6c508e213b448e88fd0282158c6dd48fd808236ea0a0c6c5123a11c46dd8141080e370a0a0c6c5123a51ec434847111fa217c6dd886511d2223c27687cd08e60e3c23384d50a1236bc6ee8dc71a62370c0f881130cbe563404684b3002e115405980b1019205040e587db1b961f9c3648189057219faa3dc91d08e20e9c6dd491d88ce11cc01f84ed0aca11c448e8ed11d3a023420383a710d21f3440480b103fe03a411282311bfa4cc46b7491d807e13b42b288fd123a0e9c43488091ba633ee16182bb1c39247601f84ed0aca07ac47e84710ec21dbc7418e891a1a388c1c981130cbe0aec6e987ff100e20b43fe88670532170c2e783351c0a24746f4822519f54cbe2c48587137b36a49a58dbe91fb23f4239847109da1d843b786ed1b7637746e18dcb080e1b2462b48fd807e13b42b2811b08e223f44de82c7265e08941188de91bda350c203808d008e588c09b886902fe1f34059532f88e611c42768565007e07fc40388670ec21dbc67dc6ed19f54c7e0ed878d070a4ad49a44cfb8a2e2e842898ba51752127c74696231d8126f601f84ed0aca070c3b0876f05e6492c37789bd1c8639246f18407044a536a4dec761036a08bc5cb8ba9060a0e2c5cd48fd807e15940f5811b2c2e07dc23880a7038a145c0de85150a324d2c47e80a519f608bc118932f1c86392c7248e471a920e3c203808d008e0184949803510be26f44da931f13714cbe1638769037a0b74682c34f28c933ee01f856503fe201c4338cfb074e3a0a67dc515174614645cf83e1173923f63b081b504ce51ec011821705ba0e2caa7444f8f46113c3fe48db96fa136c68246c591fa236c3628cfb265e102c23587610ede1bb4aae959b8a26145c923555d8816145476a84b11a014cbe46d88fd0d8a33ec205846b09da145c28a955d2b361b243638ed50962572caf38cf70a4a1454af382f711821f8c9978b0aabcf075458555cb8a26145467f559b8a2614547798ee5096233fc28b8515093e33daaaed55d0d961b24727555d9de61b4472d4cfb89da3b44aae8cfb0d923b02aaec7610ede1bb267dcec108d63af428985170a2a0f2c750847b1a32347426b8cfaaa5b145c28c85890b0e37b49a58ea0a8a3514421253dd8a7214c4ae5531f889a0ecc3d14df7819a076469bd3dd01ed343628b85190b12161c591cde9269639fa362c8db11fa13b43b0876f0dda1b147418e9d1d1a1b2469b8de91a1a2c8c7464d0d8b1207b43648561072612c4744952b1a1a194446587a70b6208946dd4d379d3a3a3436485610726145c28a8519269639fc2c38b2309623a241ce92e12a56388c686865103e21ff447b867f057636ea591c5130a2e145468c8d2709422c8a481d34b07b91b163b788fd0ec21bb446d84ed0ac60104a69886910121b1469b86c91bee372c11289030576589c7154df78a2e14646f8934b2ab934de020856329a621843d3952d1bed2c8628b85191be24d2c75446c589da1b142c485871e011b162768ef30082158ca69885f25063b4498f88610f4e21a43e19281071e1dbc3b086ed0a2e14546fb86cf0d8a11dca95854b1a6e0e7497083af1c7607c43fe8b211bfa5576af183dc9643144c28a92691e0a127c25183e7164134de69b926109da14247808eb903da1ff42e785cb0b9a246441592ef07a2013c6b7822b0b5e01fc97f820eaa5b158c29985890b0e3c0402085170a32534c43288e90cf61c8c6f2934b1cc53c0628b85191bfa4d2c75c4df7882201042b1838f0a2e14547808ed11de6534c42f9283263e11dc1ce92e11c7607c43fe8d011a1b144c28b851907ce344c68684a11bed54ae28b85152bd54c7e28b85150a721944aae95eb1dc93c06020856329a621944748edd08ed3bde08d82aa9dbb158c28b8515073a4b8408e84610ca215442a1867b0cfe1c6438f8edd0576579c7194edd8ac6) (ReplayFast.packedGroup 6 0x161c65686c70ede168c3b08cb70dda3c0436485830ed214540a0820d265e04cc2998d0d08e239cc74a87412a5a12c4acd8b8709d234aa299c6c90a5614cc46c4cad8b0e162465b8f010d9214ac299932f08d632b265bc4751a1a544c9974cad9a1a236602193568fa338949a58de08d8f145c28c8def26963a922c2c5170a3235549a58d428b0719d42c385890ec21dbc2d186ed29fa2c8229bce630a2e14649a58de4821f145c28c8e472696378a001c5152a3e000c08788e50ed206f429b85d7012e160a29bc4ed1e02158428b85190a6e4d2c3638dbf1d42389470481eb0726195c2e787fb1012161407f8d548a6f13b478085370ac236a46f68deb1bc2377c0f5839325de0aec2e7854b2a5637bc3e883371bc91b1e2b085170a324d2c6df8ea11c4a38240f583930cae173c3fd88090b0a4cc46aa4585846254d229bc5610a2e14642c2934b00c236fc7508e251c1235540f583930cae173c11885368b0b15846d48ded1bd637846ef81eb0726018c32b85cf195a350c29bc7fb101254d2001c10f11ca050427685150b0214dc29a852b0b12161c9978f01041a547ca9680031bd63784977804f0046018c6568d43007654d43ff880710ce16146ef80910f46044c6f7846b074e34322c2c769037a175c2c1c34d04a9000e27685170a324d2ca9885871c4a0aec28a951f2a5a14cc2988e090122398c19b8247000649e43ff8908841b145c28c95e0821f050427685170a3208342c485872bc213b4106858911ca161c78085850b0614cc29a85810a62557428a951f2a5a23642b281eb058e585c3b481bd0a120d3ca3282dd1a6637bc6f58ddf1bca4bbc04882c3009e018c6568d4303fa00ec3ff8807100a1ebc93c87c111d2043c0889303048a020403f8339019607443f989190d8e19fa46cc04909da16242c38f010b02159465b80971bd64bbc02780631bca32b46a182c30076080440387c100fe03a405e420d89da55742b282c70236585c47281410ed21d8428a88d91b4e3b94024951f1da234146fe8225026e066477e8741096237fc2eb809728fa095412c8e1b249e0b44106926111aa16bc31285fe9c37150c15185fb04f60ca26ffd6171dca0e540f58769037a386c1a785cf055619443fe87f90ffe22540ff800508ad34161638769037a0b7465b8d0491b3236416e924f0a861544ade4cb785ba493c2a88078995b08941188d4291b355741638cad11b2239465b8dfe91b323940a084ed0ec2144c28b876f0a2a5354af68d77044a1bb46cc86c911b2491a6ffc11b0ed21d840de8049026e06641a787412aca0aaa65bc11b028206d40de85d728fa094c784801b1bfd32b6aae82c70236585c47281410ee61da40e287610a2a09dcaf48cad1aee37bc6f68049026e06646f987411bca12c41618723196d32b612c84ed2aba159416388e50ec21dbc1128cad0d921bb42d888d524c257dc1064cadaaba23940a084ed1b320b1c08d96170ed21d84024813703321d0465686551da932b62b28cad1cda1c8c7744cad995a3b02737c68100864d52656c1eb0a2a32b41618e6f1cd612c463b4cad8726145428c8681196e32b447b83e70ff95576163811b2c2e23940a087690ec214546b98ddd1b8e0124a8f8dc31b6a04dc0cc8dcf0e8212c43918c76a65f145c28c932eaa9f1924142553d812e094aa98c5d700f153560a08f091b394976a20925c9c6338c494095c8a9a71f0c43a4cb180a65352574cae919622bb2574c49f094a2ba2a57c5170a2a1b44a3dc47b1a31497692e8d8691cb0504a2088e4a88b03fc99854418a261464324926ca80b145428c8099080149b60828448a4b7076492d4f09a4ba11c46c34e6783de157ca984dab861e23f60ac93890701239692e84751b0d1f46089865f2b0505060a095df11fa23940a095e909da36ac3e88dcf1cce36ec2358dc71b963c2423a8ddc9e13157c36486552abe238c7194e679a8a377402084150b92022c2af928b2526499c42f8869066a223c3e68d35016636bc270958d08da371a3e8d5e91b561724045855f08e236ec02084130fa1179e2f385ac8fa34a2c38c87d09c671c7c33d4e01871e17240f78dd3a676248a6a2c38f2abe4a2449148fd9bb223960a084ed1cce351447288fd1ba6586477048fd8a2e14642c4858711f9374e6e9856503d6145428c8e010b860fe26e9c08b007e159428a85190f8a1ffc0ff8dd311c208941578d6b1bf2011c99880e9015e05fc1fd8e0b805604da700c39524f21ff480b865f0caa0cd47198d351e112a6616e821690d7014c43548e59a8a17240a0803f09da159428985150a3258641fd83f90036008c015854925de380454c81ff26ce238411282af11ca382c93685ed0c4a112494980e91c2f21a43e6953c9c1711d423883d71ac6557c6b74a998b92144c28c880710061f2c943953d153217b2700c5c9007e15940f584150826380423a847107ae3bf474a8ed91ac619541ca8e05a95e2382700c03f0aca07ac73f8d0d1d120e4470087ff03fe2384112926c9c03172493c87fd2a02197c32a83351c4634d474e4dff833604da472c8e50f9654140bf81369a8b050473395e91c2e13b46ff8e01007e15940f585150a325014708961907f60fe470580230b8615241ca92ef1c12161c6a287ff100e1ff4433865529a6386c23a8e04a80b13b42b295e90a26)) (q (ReplayFast.packedGroup 6 0x572e0bd8350ab9301b410d555180d25542ad4c679292953360ea84a502761e14a66559b8fc60562accc77b0cf21b5aac9c4a518f1562e353813b2609560e3c281d5094a1492a8ec0192a3955be1878b9aaad72b5424f8ad0aacf0c5c5ca5565894a128c634480d95b231ec2508c6c841f2034107555d902221cc934555185c60872aa5c40d0849552625193bea9fb076ca7e553590aa20f4a5a552d83a654b2a98c30b063e2e5aa97cc1d0bd6303aa96c4a529f9549e08d82a8aa272e5c5d4830b15614d2628280be90bb4d2495a885ca9fb1e349ff885ca9cb1b2c91d54d58a021122a5ec12108c152beb198524a8e312945a95463974a2ac42508ba0a83b1a9c36d540ba66e1492476c62b0db6241c4765405918623bc3154c3ba80a0d841a98c3aa80b30bc1ad8c4aa7bb3fa42028fe4a7b34f64847840d1f5d4f6620984051f653fce2038ff2a77b025c05e522fa41248bc203902ea6af011405e5355abb24a4a997cbab165a0d8c5cd530b8046094a970c09f04a54af6251954aa547143ca38415d83aa0572809c5d920254a2e2b4928a9c67159c7194e018ad23802947c2bb2b25494e202956e8fd30d6c3f4524da9ca4a8a923c379251d377e2b495508b1f163c6ef4963839e258a6aac1d91aa9160e2b285829207127c4814f09807e07fa780c0412c451bde1ba86f69ddb1624aeb4edd8ad2562a752c3712a4d3a56069940a9caf05a49ec4e4986e24af2704c5711c11238601d88e09c8f010cacc4e3186ba52f2712c1cd27792bd63898af492470e3c4914921871e2482488c1ef122121763c6885c9c3714549294e0980864a4a702c56307492ece2b88bb29bff022c2e482449bf315b41d34def897e0ffa6f6c6bd28c516462c785910ef1378e27d8de29bd71a9c16c44278a46519c2134de388b237860b884ce9bbf17442b9855a80cf019c0e34d818cd60aaa6bec1d302b12c260f983990b3e4b2a4b1c4db0a4125864b089630ab5290e0e681d703a6290a51cc6c12a5e33e42528b08937b127c4de4a27944e128451c42c5851e0b126bbc6190ab53556065947326d1350e3c6924c9a67033430584269a57079c3d085289a1b028426183fe9a0b025c12a4cf78ebe1d9c39e4cb78f1e1bb25c1c1df07152e0634b86f296ef182cafc4b11839e06224dec78529290f8e94087fd07c656b2482c657052d240e3c281d5283a52ca363c5170a2a1b1a3e8c5130a2e14545bb8b8109ae2e0a284c4d9162112ce23a8003072214cc28a85190b4614242b1814111ca11b43e884b31b32372c7788ed51c5607ac021865f12061ff442f9293080a4b7476049038b86171ca028ec089671f442d1846d028214242b18003096635f46c98d730cbe044c23d80432ad512ce2d18003001e0ebc25948d988f653ca3e8c5a311ca0504284800f24960b743e889030ac614cc6b98d81008608bc36888d89207000c28485a302822394007924b05ba11b43e885630a6639cc4818db31c96395c724804308f6171c20283a710be4a0494183bb00160fbc25884731ca1240e00185a30a120504472846d001e492c16e8e730fa21dbc3b086f51206371c6e194af096211cc6e749038da2158c2998043045e2366481930a8fa3158c6cc8dcb1de2393c7398043045e3b04202929310d2202410082bd1cd91c0616482a88d8f139426d8cf68b0b145c28a866508c114de03095f08a13000c00783af0b4605046c384b3a88a0f7220ec65f1ccd016644c8904801f37c43e88de90ac6003c02c83a710ca218447487a70a66119c2368df31bfa14dc76e4059808636a2007c7d11bd2158c00185331bde11ec0078891112621b443283bb00af00041d3400f9bde168c2c2800308f61f446f48563075e168c1ee86c71bda14cc28985190202003c20284491bf2189471888d50b5a239429b400f80060ebc2d187d107ba040423d8de90ac61b1c6f68d33072214cc28985170a1214641d0885f10c24a0494187a707760ed49ee800f0016016402b841d0ffa0fbc32c8701096611245448cf90c4a07642d681ad0d9e23423e8c6c71bda000c3b0876f0b4611ac23a8def0dda14dc23d8eec8d8f168c7398585828235da29bcdfd0d9237c2106c267069d043e43988068007000c28b85191379000e46c85850462159428b851500061b1c1ce92e108da11ac3e88f0116460aecaa140038b46050410688d90b0a00ec2b281eb0a660e546828f010caa000c6f585370ffa1ffc08745378b86501465b8ea0800734147808655072a15940f588d90b0a14cc3b487610a2e14649a58d0d00061ff42e18537100e219c4908b2308e215ec3a086008a6f23642c2803b0aca043e29b85828007168c0a0820d11b2161401d85650ffe160c1608003021d34366828f010caa0e542d18141041a23642c2803b0aca07ac2998df91c0a170c2e394051bd934161ca8d0508ea2c8a682c8d90b0a00ec490886910122382591c5170a322c8a46cc3d111b132de2e780791c1132b6289851902022c86aa4844891b337ac2d188d88a67168c2c085890b0e14cc2c296291bd623660a09445041914ce2998231265d14d616e82a9004a56a2299c5870b1214ac997803b0a663c0429a880703fd14d629a8867124211d46864533a65e16242c385330a6f0b0c29b47d18a2e14643e845338b0e16242998b208b0708c410045338b12) (q (ReplayFast.packedGroup 6 0xe02b92c06b07015b669c896d89407280c6235723a0f6101c83f5721a69e56ea7a3cf471e6608947d056dbadb63112b8fcfbb04463f2ab8ec1e3262d5c6e116822321d55c661139046ae2f15ecb3d571580b64c82b89cf0d044a3c7ab88cfbb04563e9ab87d0bf04564102827c599209e09bc0f18282ae0f15c40219422a7bf2f5c2508ab8a1cf2ae45ee831d179540f6854822b2079410e822822b218940ee029805520753d269ef8e089e6b410c7a48f351e4608a47944f49a1ce08bc1108f48a1cf5c1c7b75043a1ce08cc113822d2085439e8739035045641d2873c2310446439ab86c5690ac64312b85c5650ad615c490257098b3209bc10d5707844a3cfab82c03d25a95bde11196f6ae07195c340570190be4a0c1f756ffa12e40e41158f2c9eaf3d5c1128f3aadfb195434056fbadf63e0479582251e815beeb7d9087045640dab7dc223046243d2b7ac2232de95be616782f50661581e7b590710446438a867c7892c0d413e137828304320c8498b5031a09e08ac1189030a09f413c11190ceadef014c3d856f580a65bce2b587b180761ec410056f18ad24b8ab6ac5db0c453ffeb6a8ffeaddf1d9c3af8742addb1e24afa5467a8ce5022b6ecc57094a2b32b5bc1d3063a5ba27ffd6b71ffd280eb6e8b548183007c01680c092b325645014b1182ca136c58856eb93da285c4c28a0b13fa28b435384df2cf95ba63c5838499c7338c2518b00adcf101cb60c57129b92566b60831d12b158feb1f96c9a70618ba9ffd3ff2561098616d96c904c14f9e3c493e6adcb076c3c68525256a4e8ab6dd6db16a55b8e3c5862cadc31a4437756df8d221bc2b6ec355186d5b6e1aa8c34adb31e2c31856d787320e5c1ee56d5ad6e074c0e68aaaada75b4c1ab836316d15b4e66a835517155b4637e816509c212ea667cccf0559280e501896e906f20dc16256cf89c6148a4dec785093e502c4de51ef8bb210ac1fc433f9bd6068c19f51eb89f21cf264fc4e91519249664f91eb124a105420891ee8423016c10852c18ef6129496055e1862e1294af056cd89ea34aab65c1b10a515b26413883ead8f0d9466a56c583b614929a3c78d268d57deafb8522a95f1e14352849f295d5a7e14d969f0699588602d96208f5b1eb40404c8d89423232645c4a50946322ab61c11d08ed0f0e1e1806ead83256418289529407280c18189f2999f1dd43b9811f2c5133265b98cc906ba33ba5b3c4db19b1217642e8b7f06ae2d9a42ec85d06aa333a8e2cfed238a101c8d756bf8cce0aa2b5ec7850f0e33aab5dc0d700dd1ef601d87bcad73117424c56b783b6073c0ea8aa2ad6b47fc15d9142ad67176c12b54278a7e5aca7ffcb0103922dca1c0cfff0b2e0f720c7c35f0702509c0c756b38a82188ab58c4e909c233fab57c5d907f95ab604a8093038d5aae00c801b01cd5aa62ed8252ad4f0a3ca2a56a5813e071ab51c19101815a8614d93192d3f06dc178569d829a270417a569b83720d42b4cc77b094a138c290569782720bd26eac4db02ca37524f3c4e5252d25664ac830b13cd5a56499830b12515a4e10394b4ad231d7c3b69522870307341af8380ad1f032c5fe568d8a961544311567d8a22395c381967cad170c3c60d568985e20bbc0a4821aa5c30d2c970834cabc31dfc27395e0901706dc405535fa6be1482b43c4d928c15a160248136ad0717442fd568183e607dc17746d9a66e1b62b3fc7670ebe59ec39f55e18392148446088bf0fc64b44af08158acfb22ac469484b9c620d740b1884aacf717442fe567980761ec44704d778c3a35da8e4cb5506c632027f9d1c91fe646d247ec30f11f959de1b28b48aceb46648be84131fb523f60e9835f11f959ce22f8672ace30e741cc8494938307dc1ce86710ab525364a4894d0ab51d2e4e389c90ab51b764df89c10ab51b6636e874b0db159be22d8494a9c7116c825534183b61e342719341061a538ab36c77f2cd94d1e0ed835f268d59b6271851cacd710547fe56698136094ab33ce5728263a523efc7df292d59960ea813b26c154b618e952cacc71dfc9f25661acc20c741888ac4acc32b2c18b8c0cacbf0d8c5a9565d8f1a074c27193412905596e27e93baa71f4e3c0aa56598f0a14929b0d3610a3d4b4e0e880ad25a5595e0a682f4a5a70d9496956558ebe1db4376565380f648a299fd33f0a45594619286eeac9f07540e88a6297cf12845f354d380aa53e4a69807e8d570dbc355945d296959360d784ce90bb139c1b1885c91af04ec18588d7283923b63c188ecac970a6c98c5649836e0bd2b23c13b1bd54d1e2729346ac8b1e349a353fd8f0a4ff2b21c6a509154ff60ea93fcac831e24292563f8f121472b1ec4a515954ff6a5184a527f958ee004814eac671a9c18586da8d3f0eac34f857eac53048c0e348d791ae056ab13d18f1fc23f5c2028fd8a3431c9439091a0ac4b1c6c46656239f463e542068f1eac4316341de561f880a0ea2b0ec03b11c201543d846d7894a1e140ad88d70dad583e021803f200557fe0a682f2aaf355e43ff55f7a4b203c2ae9c58d2ba55596ab2880cabdb48ac81584072409579e0e683631225214e4558852a16342c41f7418d831a06740c7559d8ece1d7cace55e183460622969c4e728d64b4c0c747e98efe1fa2aecc0690439575e95b82f4a15742647de84072155) (ReplayFast.packedGroup 6 0x13b2716c1eb1012005c0ff8113044608b47168df31ace3942bf3c57129ba55e4111822d1be639442ca864d25855f9604b9270aaf715cc2eb957aafc704149e557e18ae619142fd557989da08c41128d63001e0504a228d9ca803195c32a8e2d2c2e3b62107c08b280214b4295820f048950060ff88330ffe14c493c82449093159411888e12802568a419d57903fd0cfe17f828f0dfe19e419f883305890cfe41c8845067d20de41b8848a8c3139c0e79460a56b52dc95a96e8afbf1ac424a57dd8d261a1c2ad57db86f2187c3bc57d182f25f42becc09d07f95f5e2bc85f8afab0c945c157d38642203a486c17b0e2a0d320c7c30f031d1b5648686d4af8f0e6c2bc97c6afa305d401a5773aee6156a9e8c17b27a15f3e38687110ab55f362b7872305865bf2bd4c56d2f515f2e13395c8af93174c2ea84caaf435e84bd248a79012229abe3c5d50ab55f1622c8cf2af870104bcd8877252518ee31d8778af83144428680910b9e0fc2459d79d11665e8abdfc7972efd5ef604c9270af77119c76f57b9a5f23972bd5d7ab25e95716287850b2b895ede04c97b5809202f2bd9c0990179580e1d39603094d5e6e288850d2f355ec62338d90af5f06649e557ad9bfe5eae12c8284af530e9c9bc97a4af4f195422857a58caa14342878450af471434285871f09d55e86447889eaf3f228c438579d8a2214342e383e8aa1f1444287950eaf3702341f548b3a50622cabccc11d0069059e02a83b6811f49e4047824702ce1e8abcbc65f052d5e562e383eeaf2700e403f564590ea50c640488e089175904a18848a84cb034c1324ce383de338ab16c1db2c8956c61bb86b30ef149160e8807b2c5916e605195b08b6716e42d9855a8fdb007c01680bc831b491410f40f183a202b40c687eb0fda1f8c92b8155034e03c2979d2f304055e4635c849aa9cf15bca73466d8cda19a43bc578f8b2a0872bc6c1c90396292a331c6630cc21de295dd2bb0e2617841a7537f825604c40704e4f81a64dfa726ce4f1c9a071abc5c60f040e246abc4c78d03b64ffabc3c6af0d5a156a9c4c31927115e162eb8d04af071e6c1938b82a97f075ca5f57818d4a128c36d577f8d621bb2bbec5bf2bb55dee0eb807b297f52fc07b429185220b629c4c07b292e4e249585643827a128cb2157798b6e5de2a5bc789296d5de62de92caaeef1e3c39e5775863a4ac225ac60f06e2143442a885910a2226c75288cd096a1222bb9c02d07fd5dc63428cb6aedf1ac424d4eb188263ac2bb6c59b0ef15dae0f98276aed34c3413b53f1a7e20bd2ba7c1d70705099630794092e9e0992bb3d4bf01e95d964338e08aec7182c9e355879816561c60e576186c21e049f09482aebf17741fc575d8ba617eabadc68f2eb314143a257578b6a16ec96555d7829a37b482595c92bad5d5634e8744aea71a3c65b57518b7216cc965574f911620a2259c4b309d94f1e3c593c706fd5d362b985490ba64bb42e056098f125822315c3e10c161df42f584dd0dfa18ac479884f111612f4b8bc1a508495b4e215811699935b4c66446398c725c5ab86c5712e195bc62f296f0ad7b1e0cb5e56478616591ab37c6b52cdd4f5630793d4ae9700f46fc45838076160aba4c56b1e11596e384965aabff1af4aff55c98b3e5722227c395089d50de2869436a8a31444a285747893e5342a0bc371282d0ba61bc82e887035b5c1c0556b8c4218541415565863230f2883d6ed2c81439e873822f045240fa873d0b90442441a406c80d2aca55aa513d0e72e8e289c66d574786360c7c57d57458f0a1482ba1d1fb203e101c9104e179c2e4a4aba0c5432cf54106114822f20815cfe875822520f1236e46d8d00a1cb43948ce822520e55cf62488460944f0c645874a219442289c4b64a21ae7a259c2518a20ae7b129424f8960ad3b156c4a686dd094226daa9dc5d907f143c6b4e904a97df46bc878953b21052f965f78be509462af2b9dc3bf1bd943c68e890f1044a420ab9cd4f10d055cde0ad9735a7120df2b99c1b7099d333e0848cce916b22d4431553b8ae2010ca9d5723ae463eb2b98d0ed20f608948d9572fa40e0894880570f9f8e3ebc1129000999f19046675391974a2ac42528ba891db1a9c2d588eca70b0734b6c4f479e8e5c3c1188223221116662cc8218a66b4e44b744ce589423392671c5cf266a24425f3cce319d92afe3c493850c612aee5f38abf093e2aea5f3c4a517cd5b66b6c96e8ae5b0a6c99e54058f12501429151198b8e172488c47b18aca01543d84f0d9e3e08a4786572b95722f2c1818bc2ab3b2e6c558831d17513d2e7a590772b3a3cda7a5d72b2b3a08847a5572b9ee2088c874559d845a089c822504f9f363d141128f30999f333cace904ea517104c9455729a5ea3d52b93cb9b1a862e92821cbcb1a862f6a7d1d043221643141118fa2a087410c79b82251e95410e1189042ae4b165c2178622adf316acb1f536183aa4d82b71d107044642e29c8d3912dc54eaeb6c93aaacff509cb3d504f8d3a59fa667c7670ebe1db422184392cf6150c2a2869b284e15ec2b980d904f2042c827826b0e825be41679725199e0d3c0db846709323cd43b6869b196e2454a318106ae4b0f743b682f32bfe5c92b7cd67b0d3610e4a13904f0eda15cc65b82790af6151416383dd0eda0cc4b7c806b029a))))) (q (q (q (ReplayFast.packedGroup 6 0x104c22a810b082a451429381b30362103489f83af0b1a01bc1ed9143228e157c2d6928111aa575489583870f6a10dc14547b588920fec31284bf103645022d6d2691e0a11ec20d957d22810fd622a841307ea3d741e8913d0b5a434c02d83db228e161c2af914302161f0c20d8437077221d494087b511aa575489583870512096482b82252ba51f0e22a84130b5a434c1fa8f5d07b6451c1e8913d2286042c20a91450a4e112431287c31037157c23d926925022354bff955a8b5b1154209810b29de388c20a9145081a44fc2d69519043610dc3278549263613041fc45ad88aa104c1fa8f5d07a244f41ed91470b0e157c8a1810b082a451429397f91042206c93c88730f4e1ffcb09841b0892189413d85ad0d821b44895833320ae0abc9b356138b0e0ed423d87c388ce45021fac41308aa042c20a91450a4e103489f98030892106c214913d00aa0fd400d801d0f86434ca8c97f9104221cc1db8479228611ec8a084bf2c2637baa8cd807042d1f0e22a8413081a44fc0858415228a149c2248429227a015420d80391e0a21d43e191432a3244acc02c38705150fd622a8413081a44fc0858415228a149cc018449085244f402a841b00720fd478288750f6a1f0cc02810b228654648958387051154661139518b00b0964ae985818446415a1fac4550826103489f810b082a45142939803089210a489e80550836434c1fa8217043a5fe42c0882110e60ee21fac4550826103489f810b082a45142939803089210a489e90d300aa06c4c0283f5300f06c410d82890b3a0e1c17843f583e61154209840d227e10a489e8055072210ac20d8039073653bc71182672ff2443c41081ef011621cc3d795ad076e04348a3803507ea450c23d914108c2150c336866926661bac178580588aa104c206913f021610548a28527089210a489e841b08f243041db838710ea0a2441197f8b00701c4209845529de388c20a9145081a44fc312864d0c8210dc32791470abe600489e97fb21a64d2c95486bd20961de425f975eaff7162411585af2ff62372c00c4550c9a01c41d783dcafff089482b57fd90ea5fee40488e120ad5fde206841308aa44fc20d8265022e5fdabfcc4550826096413397f79bfe443a8aec40d0826115489f80230146086c88782591bfd455e2ee84c107fd454e05185e104a5453604e842d07f51fd611197488f671304baf45e78f661fd222ac3d5229a105423a847122be45748ab8567002611ac8a9401388f6161c1c886c90caa1154009800d077621c4940886d11d2235446585e70cf5453620a83cb08e24532adcc65529cd115632a85870ace11ec36484551122223c3d388f72b715fd61eb8f62afe715d42bb914aa74f4e9c07947dd82761f74b2353ad86aa4eb2a16c1cf09b64beca1684baac3b08c4b0e57f1855e2ecaa81d503056e49e43ff9366af330a3c894540d8a2e5032ab1c77d2ac556ce2ca849384da086a0cfc493079103e6023979880f3099cad9807881e703cc0cf80f8ab231e040b284e12b214f2606693c8a89b0334a268d32afdf148ca1684bcafdb089c11586daafcf1c2c3ea530b8432085c2a4930a9087210c47a56c9ad924da219fc35b067d5f563cd97d4af2f05c4b2d84fd2f6e066ab52c24f01365a92bb5c7670ee61d7c2c892c2ae2b0c9435986f4adcf1834b1dc7892bea52dab14d62918360c7c5da562986260c5c5ee495d858e0cca4adc95d12b600d2abcd5792d162c3aabcc311063a2b9aa1cc1d3287154ce0899796aa5717541ff54ddac76071aa47c5710aca46022fcc5731df617e2a00d48f18fd3bee2a485410b813ba62a685450b813b662a785470b813b162a985450bf13ab60fa976a9d23412c3dc4e519bda5724aff414586ee0514b148e278d660bc2708c56b254a5d226f9c37506ee0b1c1524dcf83a6075c5274d9d8b9217c26b1c8e72a0932b60f7808b0f450f360f69714810f373c6ce957909da0f340438e910a2614641eb84491ac603a47139678879b0f342b585651df6191427643cd8c4a021c7488cad1ca2021c74885330b5e235446e9281101207fc47080011ac60f342358ead1db20eec23d8ee89b3b021cbf84cad810e3a441ea9578810f021c2b88cad1ac6367431294011d8a0e94a6e886304464a1c6f986451df64a442f68e110b8601e2762c5150a324b747628643080a3beaa00cd9d0c4a32b46b1857109da55e4299953311c1367604385130a3249b2656c5710086021c1ed84ed2af214cc0ff88010f4e32b2043c0871ac636741ed95789dfb54ac23b4d9d9b3a5f9c6ce803f0ae207fc40388671e023b1449197ee810f367401f80871dfa15bca0096e71d8a5fb40ff880710ce5fcc1d38e90afe700fc0ff87ff03d6145428c83f92c32170c76c83950ffa0f5429984ecafdb55e4bf697f187aa3a42bf6d5e91c22022c2b7803f2fda511c20997efabbe3beaa23d44707495fb628c95790a265fb2b73c0871dfa15bc6ce803f0a26146404696e72af20f547488407074a21a43e680b12fdb03a4bf4c64d08915b9eb7397e79d2238b61ea8140810f021c713c5170a32014c02a8e26810f3674bf380871d8a101cbf44087807e145428c95df07f258641fd8efb0a923b6404380230ad6104c97783951c5a3a44756887507aa3ba427697eb88f653e2bf3d7e72fd311d47484e5187aa) (ReplayFast.packedGroup 6 0x139c5165657930a13644c15413a772504c487561382661a82af0c6b12ce1575622495c78c420e641cd80e5086551660b894588e8f03943a355b38536389aad3c2c320bd564e19286b306ee0bc417781c302925c243bc55898b7e5efa9ecc5eb157d42ae9ec90aaaafb0c7c18d8b06aa8f15e42fe5545880e471aaa1c7390e661de2a9cc4292b754cfe0e784db267d3fe67fc8fb30082423a7fcc03f00863fe25e0c30f05fa2f02a8cc5d10ba61de2a72c4a502760c2ca4b54e381a6183c21354b186ca5782a16c5712a7143c61e286bd21e145761668332a28b1acca63513f8d2a15fa675d6dd18a533962a0954496072c0c6728ceaa27b049c825510f8d625ae284cc76d0ebe1bd283ad70b2e1a42642af90969d231a14346855a9ccf42e436590bc9c3f539491b4e158f365c526f7d59315ad2f961bc80dd0142071a55dcabb17c9232e5ed8ab9094a2f7244ac6b10d7a0cba446c7952b4d221e129824f0bbe0d3240dc59b0d620f22409c399078a538c2ad47f9a0ea1b2483c47f5829a0f22332c6652f8d091e19b9589048d1f7e2b895428f871ceca8347bf8e765f5a3ddc49f063e04f43ef96428f6b1ac424c45ad82ca50b2293c1cf09b6148a257d2a11c11115608385c1232d1136bee977e87eb0764b2c41218d7a595a08ac35b051e4ab4a5894548187054caa3407d87ea045422a841302423d741e8913d228611348a0847b00fa451c2c3840d227e0ff420d83b510ea202406190d320ae0894ba440c388aa104c0908f5d07a244f403e91470b0e450c226914108f6103489f811507fa106c1da8875104610e421b80c2822b115420981211eba450c03e914707a244f4226914108f6161c206913f0a9217848878115095e149c86993c304b237fc4108873112a0eec00684528a4f10342098455227e04541fb83f302423d748a1807d228e0f4489e8415228a042427a87b4822b10342098455227e04541fd83f58036104c22a94ef07ea04847ae8e230a4e4ca4af8411588aa104c206913f0bc2443c0908f5d07a244f48a1844d228211ec03e91470b0e0452293c455082604847ae914300fa451c1e8913d089a450423d8587082a4514206913f098602842dc83fb221e045620d8437087204541da444d8826115420a84672289048603e83f508261154a778e23082a4514206913f00e211348a084bf229a04841ee842907f60fe405085512e7a071a226c455082611348a5841508e64512226c3950896104c22a807d228e157c206913f0caa113489e95150852450c88786c9090e434c2c4822b1cce204a243ce912695113632a841308aa01f48a3848700aa161c1ca80390abe10342098455227e12bc2dc910f03de022c2e488cb0ff221b43d7844d29f1121e22a841300fa451c02a85870caa0e5401c855f1c3e3884206913f0102121cbfe95ad0836045c88781ef011617247338bd10ff21eec132825b28121ebc115888d0222385403f4081ab8e53e203ec41308aa10548a2840d227e0f6c1e78f5d228644f402a807d0bc2028c08b85b91bde106c257914108f60edc43888932f4e115420983db1eba450c1e7913d081a44fc20a914500fa17840518def2282045c20d805508f60edc43a8809086e455cb6987c321a61fd482b407d88aa104c20a914508ce115420983cf227a443c04090d30b1a01f4074864d07b63d7402a9143228211ec1dd811590ea208cbd6408188261154326808b03de0f3c89e839107b63d7402a803922860fd4a778e23082a4514206913f022a208443988950f821ebc086852704de020425784bf098245043e1847b2f4d02062ca864d079e44f41ed8f5d00aa450c04092a92bb2008c1fd83ff0836154477d83b72ede11ec23091408103388ca77864d0a4e09bc13683cf227a0f6c7ae8055228616b42f9912b02a6020411690568b5b071c0508d0d22ae3bec9768e268a4f165498a821b004601a40329157038e130c68691ef1df656c43758e26822b01f4074864d01875fe4142407d8b92022c0f7845508260f3c89e839107b63d7402a8039228610548a2840d227e01f43dd87bf24f24a0404787a30f9237fca80810d015e096419a817f022a434cbfb8595262a030c1db8ded2d1211ec35b95192281045678292692812120c23d8115110d030e1fa841308aa53bc7118415228a103489f85950be64574293821a80fb104c22a864d079e44f41ed8f5d00aa00e48a183f529de388c20a9145081a44fc03f807d02a644ac82b822321a617cc0618efb1a1a071c03295b28187115420983db1eba450c1e7913d00aa00e403e81532256193403f90570446434c2ca92c322961bac06192790ffe242489840c38b2a104c22a864d1c4610548a2840d227e5fe48ae931522ae56c421580c28a4f01940e384c302f90fd620984552286104c22a83f50b5a434c036806107ba206c1fa8455082616b4869806100da0f740858415228a149c89e8f5d3002112420d8025009e06c4206913f24f24a04bfc83b705124c5423c847b070e0bc48a086692a3312fc230481b88261154206913f082a45141fa802322ae16b4869806d227a01847ae98010216149c224842b0f8600e43ff91311212415a3e1d4ef1c46452cbf98b15266516b62098455021610548a28527081a44fc2d6913d07a20f3c2148f5d228e11242af86252ff516b610283f50046)) (q (ReplayFast.packedGroup 6 0xe641cd839d145a4f4427c89fd141628f41ae842113ea101c23fd1ad08f646a211dc6dd033a26e40ce823b13da12844f7847f12be571c4a7447f8942135423f89fb110a257c50a80db125128561cc839b08661db4a6382f71a8527ee26a935c93eb0e641ce8fe708f63faa23fc0cb0f1a0dac0e781650a1a13544fa835f08fe1f6c45e852688ff0e5c1cc839d08fe120cc0349f5aa365d3a4f7c78d039e135450d84392b8e24fc4ed8a0f015a4fca4f6c4d51dd227b42508033005200bc010894f12be10e4494843712b6273c4b549ed9dd227545098439127210dc5038a25139f02b46aa488586c625c211dc19d09aa08ec36ec5570a8a154c2a686dc88430e641cd839d237211ec8e1423b82ca073c11d8557006600a42a2802f0aa61534010896112b60f8425e894f1dd21e3429197ef117a1d4c44188a9084211ec25c44bd87c20dc474a860f01a62214a2888ab08fe12e211dc4a11371067626a839907360e74a4d9671092e5784351875d0eca1db409c81b7036206fc269843312b224cc16c88411072214411d896f1462286c0ce89890392059475289db1dd2579c52084ff141e28ec1f097f8833b57841cc839d092e06fc1cd96710eda10cc50d81b70eca134c518896f0d4604e449982d910722144420888b109e231426a8847147613fc5208a0f1d2a1bf41f089db097a3ba40ce87810709211e0ea85052976290211dc399073a526caf096710eba125c0d88959037e0e6c3b68433036e1d942698557006600a40178021047612944b2895f139e250c099895b08e60aa44238950939f12941cc839d092e06fc1cd96710eda10cc4af81b70eca134c4b286a3027224cc16c883910a221040e781651d4a27a44a7423b847659c43518399073a526caf0875d092e06c44ac813912660b6441c8851108206fc1cd876d086606dc3b284d312d228b450b89cf130a07240b289e91d4a27624e7c55700660e6c0998a0b08e60aa44f0884787c2454489982c320b508eeb3886a307320e74a4d95e10eba125c0d88959027224cc16c883d06de06fc1cd876d086606dc3b284d309fe08ec280898312fe262c28686fd0ef6233c220860b130d209e280897c847759c43ae8399073a125c0d886a3293657844ac813912660b6441c8851108206dc1cd876509a606fc3b6823b07320e6c2198033005200bc010895b141228140e4816513d23a944e8423bace21d741cc839d092e06c4351949b2bc2256409c893305b220e4428883f104e20ec42388411116213c41e836f037e0e6c3b68433036e1d9426984d5047625944b8897b12bd08ee1cc839b08660e7426981c913d2273c4f6877b1c6227bc50a823b13f527be2868e950dfa233c220860d143127b650e8e95146527a6ac08ee8939f27744e989d712f70f84967493387320e74b38875d2bc2526c4a989f3094a27b42208443254e13fc4f7893312f627a44fa818b28ee3ba44e7495985ee2562bfcc8c5109e5fe2c07c6b30de11cae37e87810e5560364b284a11459602e2ab85450aa615344b08a1f14561bf4bb0580987320e748aa847b229d41768a88fd5080e452a82cc399073a417423d9058b00f47841cc839d2b2a427ac01c4d512fa282450881cd02ca546c7125597837a1de26cfc0430ae2100cacb8d9eae87192414553038d660bba417c113066e0a644179302ad8b05bc1a44f018ae23c024acc38b12b1524651e84dd1459180639d86009ffb5244b6291e9081a3ff2808d743202247a42058ffcb00300cc0108136afaf44b415d919a8d534fac3545701859642f2b62c4052d89147628e932382124c8a107c03f041d5b7e85284071f6d4046201841120215b162099010939b08c4115903e938b0aec96a49b58ae207fa4d8c60d0c1617b64e895c714090e962b485ed25120e924d1c7650eb61bc2497c78f2dbd14761cc839707ba168c32689c50aae15140178553072e1534010839b0bfa26c428e95c71dd226d43c5860b0c6623cc46287d711165b1436e8443017a24bca4881d7019a03d420693b88a3b26c42a285530bfa27142ab83970a9a0e6c4d1860d139a110c08286dd124a1e2426a851c939b268c4d885450aa617f44e28557005e0e5c2a68021073602f4497892529225b9cbeb86dd09fe2732108c58d0421173e04885cf2e015ffe01780210f495ff63b2873eaff7135cb3357f9921e1d2429357f783b203d2bf9c3e1110a220420b56dd83b251cea398522890b234423e84851b6e12eab2bd6572dba262a774cee904f226b2bebc5eb13614dee3c180cd0c1616ac9bd55d58c162afa774d5d512f226b477495c704f65352bd6c2e504395c5613d8448abab26b4aea9714af4f12942508a1b2bc2284ab9ec51112bd5c564979715015a26c2b8fc13d09424f92b8ad5c7136a03344e681cb04f627143059563136157564d695d51dd15c46b8882312e3d575613d84ff2ba959660d7838aabeb20f4a51451dabea1472774c9ad072e0e74b2c8ee90d1e11da774c27b1dd15b5eb6b8a3b0f1228fab6bc7830f0a28d2774d3231dd25b5ab86cfa31e8e1c94b7d56138aae15141cb839d2c2611dab2cc27b004200bc05e85450aa60e5c1cd85fb2cb15c2e0ef9316adbb5b7451e570980660e5c010839d08ee1a5c09b56dd89b628cab69c7d701ed5ae6193880ead13182c9f35659924a26c2b2bd65709c2) (q (ReplayFast.packedGroup 6 0x1bf40ce850f09aa14044be81cb02ca50dc242419d819a032c2f640cf872e0e641ce819d019e08ec20683051ff506761cc839d033a0e8c203901b08f6402a182c47b1fed08ee1cb839907360e741f740cf88261014067419d872e0e641ce91f708f6478a068c36b06e23ba44e840cf87320e6c1ce900708f6403a00bc9b92bc2005c0688827006600a40178021019e256a068c3992ce20e6c1ce8497036e1d94269817f01a2067428341f18c1650120cec033005200bc010895b126607241cc96710eda0e6c1ce8497037e10cc0db876509a60dbcaf08a0f14122814508850d02ca1dec37e84410886283449a89b1019a562a068c4ff006600a4017802112b65784067ca0b094a283a00bc399137259c43b6839b073a125c0df8433036e1d94269893306de04e4af0949b033a13541c68397019e0344b6b823b076607240f88a3b1462286c29383e1117a3fe4454801683e305fc1cd839d09a60a342528a17146a182c1a696ea81a3033c4dc80d109fe59c43ae8399073a125c3b6839b037e10cc0db876509a624cc1b786a308864a9c4c1897f130e262c495850d07c21df430586fd019a234444593b881a313fc4dc819d051a033c0f8967107320e7424b81b707361d94269813912665784a4d84d5060a03445198a2f088624eca3b818b1dd2275a182c3992ce21db41cd839d092e06fc2198a19143a110c49b947703163ba44e940d183920dbc22180d083e30e64b38876d07360e7424b81bf086606dc3b284d312660dbc35195e109aa25bc4b2895f12d61e0c305967d069a255a067c441019d03461cb839b07c23fe40b2850d071a005c45688b11112216c3f99409019a24c449f969513d1033e0ce89b9060a0e64b38876d07360e7424b81bf086606dc3b284d312660dbc09c95e109aa0e341cb83b30392033c51d8a3114360f847fc8017115a22a444488bd2812148c4ed878d1dd1033e09c8397073612945168a1707c23fe40b2850d03920dbc1c68017115a22c444487f3281203344ec827d1279005e0b281f1121e12e43a9811329e6514444b80cf01a2005a1d9c1f1071a0e5c1cd896912de25944af973d0f0a073c0b283e10a4e3fe445e88a90fb612e406780d102261eaca794305888208ee1cc96710eda0e6c1ce8497037e10cc0db876509a624cc1b786a32bc2135411d8969128625bc4b2895f2e7a1e1428283e112e21bf4a2f885911a2183c4a78ee903b60c141c2423b87320e7424b81b72ce21d94499828d047612944c2813313c20a3c1a689fc84770e64b38876d07360e7424b81bf086606dc3b284d32bc2135451d89891462286c42388bd1152395c1a68a00843f101c8e5419d8aae15142a9854d033a08ec1d989810a02288c10f8a29094a258210fca070a02288c2828a2b0aae15142a9854d0266277c4b0965d0aae00cc01483970a9a0e6c77489ad13aa5f544f582a9043e266c10390d321aa101c7e043eb87161ba499183dc876708ec1d983eb083f00cc014802f0042282c250895a87d708ec1d9841f0dba12844b7842104760fac4bc813312a204cc2ab803308ae0aa4bea89ad06c225c222bd059058611ccc044421847614144bc43a387320e6c1ce83a287670e641cd839d0a0213fc27a897d1306262c2208435130e3b144bf85eb07c20e8e90e847b241908ee1d9823b07460fac251847c8767108411d83a30946115c1d9847d015a110c494447d806600a4017802112b5115e1af83651dd2110c21a84ff1422135427f84f513ba250450e8a330396059425e442184760e8c20fc49f0db90fae21089f5080e11fa1d1c19d137108ee0ce839b04760e8c51484ff09ea281c5158a1f07d6107c50983e127663fa451280ad088e24e220fd5c7087a10ec4ea893928ee28921f5c36506c6277cb5c89ac87470e8c11d84ff083e26b440789c902fe00cc01083ea883f0d8c1af8a110766110c0568940874708ec21089f508fe101c50784f509fe05fc0198021074626b440783eb864e04da1d1c17f300508ee0ce84d507360e7411d83a31446287c0e793d109f227e44258a2a874708ec1cc839d110a0e8c4fa83b307d611ec7d882c308e640321f5cfb5058611cc80e43b3872e0e741d9847b1f6a56547fd43b3872e0e647fb95951f610e8e1cb839907360e7422b83a307660facaca83efa3ce11ec8ef43eb87320e6c1ce909d08f6428a1d9c39b073a0ecc23d90a3058611cc90f43b387320e6c84e82c308e6483a1d1c3b308e611ec1cb8399074642348f282c3007e56e21d1c08d02fe00cc01083990082101c1d1885f10ca4a0c47483ef0a5a14e41f590a12a220abc09b43eba5aa0d9433d43b3872e0e641ce84730766484484f91e1058656521d9c08d0302073c287839d0902120c1d9877f06ca0fac02084072b2a0e8c85a885f25aa4a0cb1843eb811a0e5c1ce90911d0a47e401f871d1212539c3ff853925062aa41f843b3872e0e741d9909123f20b0c01f856f2e7224221d9c08d0a1e0e341ce8041080e0e8c42f8865250623a41f783eb0a5a14e429d83b3083e19ec3d18ee30bcd115e0e784d507320e74210808d08fe010420383a310be2194941888f11d20fbcbca852d0a72172c2e6845726e219ec8e78a0f0d1e284222bc1cf0a1e135423d847d08ae398408881890fce11cc46691c10efe19ea23fc39707320e7423f4885872e) (ReplayFast.packedGroup 6 0x7cc4c049378a8e07cc2a781f5219641241128221223e24dc88a49838dae09fc4e1497f83ee07cc0fa834b06921d94b24497d894a4d824a0c1df28291b5e0628259050a25044df80c506e207dc01381f303ea007c4be898f139624b44b8877f01960764042897f0dae269c103813b1e463cf479d82b7066e26944d4895b06a25b144e389bb12ea12946ea46d7802e15640fb85470aaa07cc2a78121136e5a7436b874b13030c9498146d7827a1dfc18f86a50dae525c391935e92ff03140fb81f31e823cac4998207044a16fc4d389c7024249144db497d925a263c4bcc07b12e315642a385550a9e25324b7c64d05092506062825908820a1249fc5ab21e924de19285c085af096493b40c5926e26fc4d080c501b23ab413c82d7128226ac4d4835706a6272c66789a485af263c4d080c501b23ab43028279020a042413e89c313561e240ed93a326ba4eac42b88ef0c66168c16b893e92d7089c81f49698b5618ca499c1f32df50e760e8807b0739031649b89a112665c54062495b83ee0c9c4ad4965934a26a41ac897492c726944e5835b1351257e34b97be92a307dc0f981210ab2151c2aa854f26062882062c9ab1342031449b893303ee009c0f981f5003e112430b864f0c9a09dc4a887ed037e414c26a84711a860bdc1768085122a0f7440d86f4818b03144af89aa92c31a3c379495f934224cc49b9714818b0dec14593a310b21f5c9ae81db134207cc0fa86170c92193413b80c50fda24b407b898f00e207ccb888fa305af10544d742d5867a0b5416b930492b71a5c1674959819a52fa4abd0e92346089483b4953a1c608948cb4951928226ac4a7c97506aa26a23d5c0cd0f55250e0eb96e889070c6c2d58482928307dc0fa8349069606e43b38eac926f26844d78441126d24fe0f9893dae225c4c785493b8c164e1249ccfc31f56088c789493788861554499802d07fa151c3f685fd126e270c49c93a5125a25d449980ad039626cc4dd860b019a0f849fa49398f2613dc3848925099611a439e4937938624dc49985590a8e15542a7892d1366272c066877d295623cc3eb898f2852253249bc5eb139524d618c977a926703943108eac92630f84a09492b8bca18ba494c2251fe122b68ec9085057644da444c4e526b922163d092a690970bbc176875d108f06c41c5483b83a201ec0aa4835810a01ec795482f9db216ac843482783924e3c010435182f60d423f3c61b04ed1eae3c394be8e5716ac2a946dd88ae1bcc35983288bdb077c0b7930f0e164c44a3e87d48bcf0c845c145cd8eca1d74b2c834c8b9704ecacd4557802e1a3c3b29779196d154e0ed860b09050166bc080592c85153613382828a8b02649e5453b8b12159411285b08a5b1abc2d045278f024f841bf45218f1a52fa28ec4e71a8512f600b870f0e2616ca1a8c1f703ea1c541a844b9839e139405695f6890b290c1be44838f164e5a240c109051511fe0ec93f688fb1e24a6744578f2e548a210c78d27fd107e35983b287eb0314219439d8f120e721f7c79b07d7078c1c543b38f1e5b821d1c79b17050e760668d3687371d9c3a043998d660bca1cbc77f0a410e36129834e86d746347ee43058eca1d0216cd22f203247c42069004858b07649b583f484771e144b1419d86260c7c60d418b83aa5a62019c79f170500a6445884f07c25c5c9da402186ba4d0a00bc51d00660e5c010839907360e7400b8029293659c424b95e10eba1d940d88529099611dc0c58137055e1a74166965712b245fcaca90728317005c01495e10266584c01495e107320e74a4d80170aae00cc1cb82a908ee51e433a818b05ee5c2c577418b83160e641ce8029092e06c400b96710eba14a43b6839b037e10cc0ce8765099604e435195e1293608ec4b789f31462306c50081d502d20a3c16c884110763a9441a89db058a0d4c774423b83160e641ce8029092e06c400b96710eba14a43b6839b037e10cc0ce85110eca132c09c86a3293612943c2895312ca25444ab836f0e060a3c6f5883b107a20d446782c50c1e0d4c774894e83170e641ce8029092e06c400b96710eba14a436e402f85f65a4a014c017047600a4511802f274a5304b09402f802e08ec0148a231a5626b42a9854d0a8a155c4b08033072e00841cd839d130211dcb84813714521a7416682cb063a28ac1b1916722d244a48b790671b3e45aa014c01706d65c241b58017072e0e74182802908ee1a74c004029802e34ac4d68029094629044c48441088628fc49f818b141d00a600b8d2b135a00cc014802f004225c44a18441088625ac494818b12b50dae00b836b060a4e94b09436b802e0e5c1ce8477071a005ca2c8397073a11dca6181330cea1a3c4b48a2d13c228f437e97612922282a11dc017072e0e7428d84770cea0e8c250823b2e121a3c34b945912e22544c0684d90efe0dac4d681db06c2516c39543a3802e0e741cb84770cea155c2a285530a9a25842528a292e121a3c34b94591456277c50f84d930160e364d6836b83be1e6c1cb839907d50c164b484a3147508ee24f84a112dd067650b97a712bd03461b19590802f5ffc00b40cf8cbe20ba00bc0d1002e033c2a285530bfa005c0688649019d0346068841f002d034600b844109fe3b1406780d109fe005c2208ec5019e28442218935141a26c43be84f51412)))) (q (q (ReplayFast.packedGroup 6 0xa460ed92b4850704fc1484263808626d2130c3232b65067e2cd819e84bf00fc484425d83b6373a11fc6ad2ee108f608d8df281c3005c12c80c501c1063e0e9818e841308c4b3c41f78a1e1aaa0c0c36f254502e611887b080b30724960403181c60f0a016c3172999009e0138437006202e42aa802d07fa596c0138181018a26bc4d989bb2ff626fc0f08503088e19243f6825e804f0d4402c89c30302009c06281f703e607d44c782072196434419e828f134a256c4c38783138d01664e1803101725c2c17b87950302009c06281f703e6269c09097d50bce3b6412e823f047a263c49389b7138e25244d287830b5643d4843913900b208240fd81f9052a0a4c1e6425d934e07dc0f98121004e07d449b825d128a2664251911c804f26bc2aa854704c618942fe80310172009c0ee828304c10b568a4807d1fa10a0e082802684c7009c05c81f703ea00c499e80c5005a15544d489c3088e10fc4df89b307fa26bcb2d97fb13750986282825f8336475ca19892484b7075c3e7925725ae215c48d874d0709009e1a4892d131e02e401881df2f2e5c2c0c0826104be271c4dd850d02d203140658371004e007c042825b1291097e06280cb05ee0dc40fb81f3138e26ec4d3850d02d204844db825f1291098605c8181004e007c4ad97d5010a269c06281f703e6081c4d28949051e01ec79e425b83a21f7419b825a84bf128c09e81d100f6512a12ec0b9133a5f544c9415b8f1211fa077c4a52b06030618585cb118102e64ba80b90182056c13f80ef087a26ca077c9af03ee07d4018933d135203142a385550bfa03bc4dd84df2ccd030649680e90182263c0628259050a0974326893284bb009c00f8084830307dc0fa8031267a26a2077c79327f1030606080ef06aa26aa077c1f703ea00c499e80c1129e27da060c03103ee07d499e89650172203c17b81cb018a032c07481f703ea00c499e8371004e07cc00f97d312b6021406089e5132a27fc4aa86a7040e01ec09d82db1a8221043eb81ad030203ba060c0e9004e007c05c808512b65f4c0e580c503ee07cc0b180c113e226744b6820700f6096c19b8f3c818302e4be989a701d2009c00f80b9010a030419b8971131e096e06281f303ea081c03d8f3a818303a4013801f010a15642a385550a9e253406280cb06e207dc3ee85111a8e01ec21a8996817309844df80b90a1625d40e781f703ea00c499e89a902c603141b88965129e0cdc19c89ab12b625244e38785094a030417b8321134e1a9c2e587dd04be233a060c03103ee24a205cc9bf0a1625d40e781f703ea00c499e89a902c60984062837103e602e481b905504ba096c06089c30f120b544d383511302263c41789c6818307dc0fa8031267a26a482a833d018a07cc81b825b04ba009c00f80c1134e098c4d5827f125a263c41a894884c7142c062837103ee07cc3c693a310b221440d689671199030636b80c48173005c4df8975039e07dc0fa8031267a26a40b182610ab2151c2aa81f30a9e02e4131828304fe1d2c8798829018226bc2fe97731f8a43dc20690ee905313e4018474b9386263c01881f30a9e135426d89bb0e121f544579313127e271a141c975135622244d74263818a0a0c0fb81f3024226dc13189c30f120d444c0898f1292271c1108223044a242a131c27f1356263c9d1897f10b102e64df8975039e02e4062826305071b5c4d34263818a096414081f703e604844db8981131e25244e38221044608943c2890a8173007c01680b9125a25d40f98fc5015a26ba130c283018a098413f8975137e263c49680cb12f21d2c41482630e9a12e44d7474b931e09fc4968979018a032c4ba81cf2da509864c7828303ee07d4018933d018a09640f982851386078c306931704c225948658937040e269a130c2f7018a256c1908949138e09844d34383857653a2141c1f703ea00c499e80c504b226ac4df82810506253c3c6838310a24b5c3a54261840e04ec353826092531a74167435386a60be4bcc479d8f3a4a9a1a4c0c504b20a0219dc9291f5900c64c1803082b7031412c8447050500c61a48031018a09644d589cb131e26a44df878106ae076c9d1885510b221443f192d706a20a040ad8e4f0675056e07492d7018a056c3a5d60d067710fc4d9415b802e07dc0f980c5040e269c09089b7137e142c2ac85470aaa153c12e94e10d461a9417a82ef0e9604e417b897f06462524b4e833b134a056c82a81fb10d5259e351969687070e0c9d181d312cd260e01880c504b20d44223828092ff03141b881f703e6081c12d89a7024226dc4a4850f26dd0d46062825905050d264e581f703ea0d240b7835112e9258e220850686a300c41a8836313550d46062897f06a21b5e103898e86a307cc81b81f721a207d4865834902de0d2c37c8351066a00c44d5898f137625d418084e1039a5644293872d007e0aec2b792f32a0100c60fb803103ea007c36b827f130626144e5877d12c65b141a586f9130e04da4b1c9830dae272c3be80c5130a263c103827f03ee07cc4d486ff130e258c4d2828f21a1261e062898f040e18341b881f312b63b644e389490b561a9ca518df528b926164c2897f92fe269a4c2c9a7018a260c306837103ee07cc090898f139625244d489b70efa1bfc2878981138e1a9446789070b560c7cbc0498183ee) (ReplayFast.packedGroup 6 0xf8c27886c7096a16143bb84d504fe1da43b085150ee6192439e47738cea1a3c4e88d0084ff14541f1827d09e2239436384b50b0a1ddc3b98509027a13543b4876109b609fc3248a57166e1cf403d83130d1e52145be4773827a12843c688fd1695161613e858511c914265b38b6e896b5854552427d87c61d8428a827d05ee12d42848b8313b20c644bf44b584fa0bdc1f1970b0b0a12d4abc8cdb15f60c5c64c44b589aa09f417b84f10ed21d843b7868f096a1cf22c2c4d5161909f627883e309aa144c28b851504fa04942c2960b094214222c2c7690ec21dbcba9868f0c861cf213ec27d07c614543b944b19cda372c1618ef284fb09f41f184d50ed21d8428a85190e861d04a7b846d115e340476084b11da912d632286ee84fb09f41f18b9c84fb14541f185170a2628e413e84b50b0a14222f6ca8f09b22a2a2c2c3e329a2582a25ac4f109aa1da43b081b5037a145428c827f04f61f540cd87412aee17b4a7b858508ea34d44ea427d87c613c44ef81db0a2e144c51c87850a2a14646278c4d18a22b34352813d271229c413e8bfb096a4ac24efc3e31879276666c84d919b925fe5ef84d917b113c61f1851318a613c41f18515259113c61f1851509e21dcc2898c5289e31c641f184d50a2a14644ec89df13c211b43478dcb1d1a3b5402185712526219445b84f109623b04aef95e907f23bc44bf8e0e93c31354b0849df8ed21d8423a874093b313541f187690ec2144c28b876f024a5d4c347873d09660f5477e49d59b963a347158ed51b3e3b024e9c13d299d14262848b0a93a3075418b89bc91cb0f8c289851511ca341c67f84e116f523963e88b7f09b22de23e8c4db09ce340a3bbc3e30a2614545ae477398a2136462c44b38aa2150c2fe43e389661f441f187768967100c204840b07c63a64a208d8687c70f543e88773081612cc92e84b30fa21dcc20583e3079651046c543e389661f443b9840b07c60f5ca208d3a87c712cc47284b30fa21dcc20584ed07c61d84289876f0a3211ac376844901d227444e982310076534ca20847b1b25274e28b85151bba371c36484b128f52746a208d98896712cc3e8c5150a32577c3e883f88eef27547418ecd082251046c74773896651040a08d8e89670f8c289851924da27421f1c5150a3218944e983f907c6193427686491d9a27542af83cb07ae3b047508d59096608c46e144b389da14cc2d788d525025fac2358ebc87c7192432684ed0806102474c83d71ad60f8c1188dd887c710244e984031d320f2c75a83d71ad63bc4013864d0c4a13543bb87730ed21d843b783e30b4212cc39e89d908d63b821f1c4ed1bb214cc1f186510756156a1f1c39303d615942d783e311a9277675483cb1d19274e32489d293b70064aba49d98a26145c28a84b108f6346c2718d1493af195432b8e892c2e388a4e9c7730ed21f442f189d113a6275476684031d31275620784091d05274e0258445277927464e88da308163b324e8c4150812363a3e8c5490a2a1464b0c92dd07f61f4401192ef13a2274c20a8d8b1b4e364c2b383d509da004c6cc49d38fa238b46d149d188ea1f463e88e99082a361a3e8c40f0822368a363c6c70fa1273e2718d429397135c97d49c982ca14340668db70785211e72b88a9117a59b22e6c3210b9a5a7c178875b108d271e3cd88471c4d18ee323863a8d2b0114a1d418f8f0213a4056818e8d131a54344855a93870dcc3cf866c937757246f649b9936a2c6424f8b12936b1284b1b42478cae159c39085c90d0223dc93c882d048d26ce2b88e6e8b9f10142e78e088d6b1ad40a3849690c3219443088e90f4e49aa4d8cb6109c232d24d7c6b10de126b609e8daa93531e2431949a78bd65b62429c4e110a5269627289ce9343116424b499d89461a9418b9598933704ec09e896c80cf01ac03349998b7a16dc2ad49978f124eba4cac4e325f5264e8e3840923a9262e3ca8aea9313547c1ff85dd0e85261e464885b2ee91b762df86dc8967081498d8595096520de41b92ac930b1e549a28e1a889f113caaa40e381c600d2405c45928de13e4405485382ca4ddc42995e6930707649b64287ae160a1a35ac4951bda1ad4154443f8132012c05e857b0baa10fc2fe497f8ad621a44318809250e3b246ce82af0e3233921dcd559077125ee04a96a280531374305802892f313d429481b128dd25c627193d892db557410849678b2e5db24b2c30d268d005e00b8e90889b005c22640f9802e03e24adc0172fb9255600b9772929f005cbe7494d802e5f424a2c01726fd24fe00b941882d7005c0b54937802e5de2499c0172ea124b600b97869253005c9eb4927802e5d5a2d9c0170b65245e00b969c9217005c6bb458f802e163a06ac01701a90a7600b829c9213005c81448cf802e50fa41ac0172671207600b881c905f005c9784829802e4b62412c01725951fb600b92548c07005c3014035802e00d22adc0170ab51c9e26e860b0bd61df437e8029122e1c9a3eec35b25591ec65748c1a8e9b005c58a85df2fb917be38f85ee8e97557c4718e328e5704ec41d46d7881a104c87d46ab904a4afa2e5d0311eae3c922a7c1d32e6d140e2df86b12bb511fe7e182251fbd111e0dd9596887b1df4a0f43cd86361caa1e1c4dd12f50d463cd959286931dd4bb5433d880e5f0a19cc70923d5)) (q (ReplayFast.packedGroup 6 0x176c3a6400f863a5e22001c00302a20f6c0a8827d010e0504b1c8d9880070804001815104fa58e404340038006003c23d827d010e05042338d92800708040a883d109da000c6df8239041608943ef400f82a20f4c0f8800f07b6144c28b87610ede13b40da8e7313be1bb468e86c90282369a0dac27d010e11cc27687610a26145c3b786ed1da21b2468e400f87a607c40a885130a2e06d410084ed05322aec6e182252bc6003a14cc5190a2a0fec011801b2be205420dac1510ec21dbc14c81b487cf01849e0429987a607c4105851707ce12d464d8325177232542998c8704f609e46598299150514ce1038264896b0bdc13e8d4287a7082c13e87610a26145c3b785191952342c1e986970de20bdc1938d4319bd07c6289851703e204940f8820b0a2e32841f3c1510ec21dbc34b858a83e308e428b8515080a0f841f38d19163a145c28a85131a2a082c657827d0ec21dbc0ea86970dda115c2d181f11a2d0f9e28b85150a2634542528b1c847327a411c43d38a26145c28c85331a150ec69b3803f29fd08e674684b513be3a744eb815100e2082c3b085130a2e1dbc28c83b11956342c58b84a31a261bc4376845706460c9c17b85a307a634445f0937d19c239fc6f4878b03a60e14782885510e2205447482390ade19fa1d8c4b513be3a744eb815104161d84289876f0a2a14641ed83d109da1bb473f85610d9228dc1d88d270b860f9c1fc8e8287630e4433f88f711fe1ff445283b1094d12d64ef81510ec21dbc25a858b87b61bb225ac15107b612d2299c5170a3226e225ac9df1d3a275c10585170a3213b42b086c90cfe23e43d388fd096a26d458c44b593be3a7427686c902a2144c28b829902122a4a14cc15100e209f4066898284030f6c0a841b587b61bd20a8c20102a2277c0da822d041609f4043829902a61f7c25a84711d3912d60a881b5045a082c3ef827d010e15bca6b87d500aa11c4591429982a206d4116820b04fa021c3ef84711d1906d613e808708e634fc6e58151041609f40438ddd096a1b3423897051b7505460da81511abe372c28985190532162c29997e909d914ce2b8820b0a26146429982310b0620043d38b208b17082c28985191d1a27741ea84ed089208c42c185650c4a12ae40087a72ab50a666af8dcb041603a414c8e8d13ba0f5405c84ec853311140748d5f1b9600ec10585170a320e7c2b896f71be24d2c1ee859525863bcc0828d990532201c43394ac8533097c736415182a2080669f820b13d256546a841c58cbe0a620e1c165267d05460da81510a2e144c40641bd8a8617020a8c151038606f432b865504fa021c23382c71c51070e0a881c30dd237741ea81c483871d843b79524837b1b043b0876f0cea1bb41ea820b2e0a36ec01d94e682a31b04105827d010e145c0de85a30dd216fc0e1803b07aa07142b7877713ae19fc47b88ff12024a0445288090402088c591805508ce3a24255847b02a20eec2538cb325f6162cb764777841656520e2c20b2b2a3a720e1c20b1bba12d4b8289e91b7506f63b0876f13be1bb20dac1c5038606d40de87771c991f5601d822319611dde13e808708ce392c6d98d490076082c28985170a2a11cc2388e5b1c86195496a89b315d21c643b4c1330a0d092656b802d1851083620996c08417277c1058ddd0eee3bcc4d68e3b13de278413e808708e23a7402189e5041a35bc1e98eb9295a217c9408773049237f2106c20b1bba1ddc4d68e3b13c20abc3b481bd044608346fe4777935a38ec157827d010e05046d38049033234c2258c2312859082e2588e6d09621ddc4d68e1d1b6a27bc4f082af04fa021c105804707a634c4731819908e2360c72f803f295a217c94087731bca092603095d0841712c413e8087041611c472f420b896236d46a6974b10be49842b789ad1c3a2784289851704920b4416e8de50faa014c1058abb0f520964192961a849312c46da87771a9a5d2c434886511d220244f789ad1c3a046c2b7865513c20abc3b7946505520cbc194854b0aa21b0433d8719049208646f287d500a61ea40748457050909263b481bd069e09f4043824904f2099cbf097af0faa39dcba48d828eef26b470e811b055e09f404381410eee360a258c9ad055e09f404382c31b5e046c25881411ae61dde0cc968489630b0c4f48dbb135a36bc4f089f110be4a043bb8da90b2a0b7498e84b093e315b44d68daf055e09f4043974b1a7e011c69881991ae601041d347778586372c4f784b107a61dcc6df44b1858634fc4f789e91b7626b46d789e1055e1da40de84b12e96217c94087771b52083616e9315041a51924f7c9ef1b8e3b941618e6a93df09f4233808693c327844ef8e5b1c7a0b0c6d949ad935a0ae415b89df1bb927b65278a4d093e29424d6c28d135927ae00c945293d309f42388086935b277c4d68db493c3277c4f089df1bba0afc6da49e584fa021c238942d1d39278616082bd1cf5277e13e8473010d27669a6821c936326c427384d916bd275623d87732a5253ca4e8c047026d26b667d8e7b056e38ea47ec5332b6d239632293128fab37941118d4c8eef1dcc1e78dbe8ee711ec93446c7982a305c26c8c1c8b0b15bc15d9702896b195432b84b51b8d13c6340853925ed12d6b0b8dae87c70414142427f83a626b213ec51307c6314c13e88e50a2a) (q (ReplayFast.packedGroup 6 0x3c6c2028f20998f104c2038f9696df331c5b7835d19b938768ea9085109246f2707c77f29b137f61b08baa9beb598456c968b189137ce5588ba9174a4ff45cb4df187ae3daa6f5cad518f60c746224aa9955207c26f4d65b18e136de60e8db71819379661d958686af0d5c5654d8f9b1e59dc6254ddd8f221d0a6cfcd9f188937664968b5f0e5e07c26eac0a107f5373e338821a816f02d405b80349b97420c5d991ae9b8f312c2718c3c927f052c49f4dc389ce320a6dfcc27040e30026ddc31906022b1a6dbc363168936d638481f09b670c64bc44dafaf1231ea6d4d78915a9369e56d84e31599368e60b835f16a50d5e56d83571591367eb2f8c7c9b33413c4e6c9cd2dc5364e030852c9b1f0d841af8b589b173cac5d98f749b0f361c1168227206d361e79582211e8136066c08d83210e08b47c04d83845e08cc7954d81a2e2419c1188f649983330483390370452421a660ccc1045e088487a437f8f0e0dfa6bbc3311bda20326b9d2e51ecd35be838919704623daa6b5cab11abf12945d24d599ab2312418c8ad89ab30c6c18f8aca9aa330147278c629a9b2e6c5588303172d352611682211e89350610c83d3a9de0f4a69fc1212b92526a659cc5318022e946138c5f196631c269dc4fb07f512f63cb863f0dc612f24ddc9bb024118465668c4f0942314a151c6130c210a8615082a30651330686e822522e12fae013819b008e05aa5ddd0851efe08c48ea4b3b836e02943f64a3989ae139459d464789c62eea156c34502460ab22fbc5f70bea191c322892d14721cbc31d4be98a0e11da5eecbd3060e33025e7cf6d233a08c48394bbda5ae2ef25e6cbcd179d2f5e5f48ac109422fc25dec2071c9d2cf65f584df16792eee2748b3c976f2ae45ee8bdb2e8e2f5a5d8c09922ad2eb65da8bb1176e2ef45d697fb1775321e0a38c8695271ae45494d37a1be41a411291809a3b08a411790389a370884886447f88fe3eaa68cd0cd044a448a68bc375038d344634797769a0740f4797433b86763f12680c2e7029d33ee1e3803499d31294b1a4ce18bbe094266dc58d267533662ef81f0996b3e7411690ba99670f842994caf995e4f72658cbf12dca2f4a657c40d235532ae85c82331e6132a67ce9237217602e490b4ca195722f6c5ee8987179501be037816a99371e4439f4b178bea17dc4128b16992b178c2ad4c8f813e0952643c45d092d2f3655b84a117991c4e389870f133130562b985fc97cb16449614adf95be322c64746db8f061b6a5dcc56d0ae25bc48644baf813210ca4bdc04912f52dfe201922496fb1db43af86f096f344f48604ae986ea07c41058ae896cf04b401a4b5f925a1bb25aec82f0bf524fe05a893e9647047c4fb47158e2a572a308c61112b65a4251fc023147d2c8640d83dc963b4084365902493871e6c4e14b198ce2085a4dac9b512490636a9081b32cd215240c64b178d6e07c21d9c6b306460eca58ac78f0cfd2c4eab09684961b0c0c5e34b0b87a60872575c2e503e11ad693d86b4954b2a946774ae98e1e156a554d40d0d72156a552cb07094233a2549c3c50b412a4621b934a9517185c12c80c506f217dc50d4a4983aa2922423c4e3108d2a0e1df83dc94a30de446792de949b48fc70f46bb9fb61b247ef46b78d761adc2ad49ed952227b2521c5dd03e1290637086e703e128fe015814e947b17049274a3b999e5a0a51cc92d0ddd28de35f87d4946b0284add4a338d7e20ba518c59d2f5928be50d85fa945b1af40a6874d053910fe21f8bae94571a44514c78f0e7d289610e816b0fda071a511c7650eb61bba510c6252ab5287e02593bc8c0315e43004a1d823627da50ac5871429286e496827c94331cd43314a178af617f2430c6c910c25d2a50ac56326a902f63a680bc9427040c07d81c6942328447de855f1f7528462b2856b2055283e412873c941b183ca344a0b814a00d2504c94f0995281ea649536940b180c24b4a01af3e129a4ffc8a3094d27f63b887630de127ee4ad815093f3171c85849f78b820aa24fac94f09a127ce1a38256897b0dd425e81f0876302341d84635a56e18d4af249b1936230720bbc79b0de105ce0bb8173006927c6a33946a930f261cac145cd853617323c9c79309ee14a24f7c0e104ed27a6133915293cb10a49a5467180d201940e34127824e19c4ad049e180be020c02e84ec93bf011c10049dd8e161d024ebc09f038d270e359965093731bfc1ae9460839b07341878154936b0ff41fd85dd099d26ce0e3816b040120762b9881d2eb926b635886f492cf0f4424d491f819a076492b88ef289e26a2001c0031385019e001806691fb000ca1d469580061a52467c00312cd18ee001863a914b000c5f2482f800654623eac0032a851de600194dc8eef000cb52476f80065f6a0a2c00302891d860018d808e9b000cb56466d800619b2331c0030cc50636001818c8def000cba6467f800656c22c8c0030b2119ae00186f68b83000c335458b8006520228cc003119d145e001943c85d3000c17445158006501a289c003265109d6001827489db000c94644b58006247a1e9c00326350bae001924c8533000c976427d800620ba11cc0031629082e00192aa8403000c1754009800600220f8c0030ef1071e00181c6836b000c33694bc82a324b437841418006064417540878006) (ReplayFast.packedGroup 6 0xd843948753294a4cd2394d4a50e513fde5918c1718323034b9d855318213fa64a894ef0b7a16dc3598b7d04fa0c342df8ff71fd22b5456b8acb1ff72b6c0ed96e910b23fe6462899515993fde4a885bf29de16f42db86b316fa09f42ff4fe98b7e3fa463c84a11f7231aa7f4c9511fd2128418694ef0b7a16dc3598b7d04fa3fdc7dc8c6f0bd6313a7fbd077234e0b0c8b94fe992a253bc2de85b70d662df413e85bf1fd13faea528f4a9fd3311463e948310ae23bc2d194a50c5d3f9e33893c09fb311b482549c18b7a2544aff8e5121822de482589c1164a186c38982389fa32424a76462d8c1a081c316884305b53f163dc95d92edd3ee61e78dec99b7195c0f6c1ed07aa0f3c834906b071e15b466d974a9f5b52942ff90769da352947b84ecda0961ee424a84970b3a5762741c22321b9052e72882172b9208640a597909b2718349f34d779da2067456c8315158934b6186879b0cfe335c68bcd1706260bec5634d1795620bf45cb496b92d63cc266bcac5172a33561838c0899a741c48b682c32335332608f82aa96bf0fbc1d180be861b345c1868ecc95f3532493d890c954b54bc60c46358c6a454caee4a2b86b20d9466b485d888611041454379add20e14b5e8d2c85d72be466a84a119a50a06389834a81c303841bc94ec81c30424145864907ae038419983d1066232e49388441086e0a041758d771ffa321a175c1171f59038608483d10516190414080e10c9e198c34980471b2503861ed81091cfe0a2c32786410cfe0bac32483d7004e1b745af82af2f7e1b0465c92710502110417b8a2b058e2bd409980e1261a217455286112b2a42aa552c611124a0b6485584d528c63a0cb988cc90e42350c552485d9ffa217458240e1821239541ed8047059a4cc4070965504ed3ed69008bb3217d364e04280611caa038437480271212290413b85df1b253ece022944513dd3ec6125969b0fcd3eb672a8cb9004e011c99882c70fda03849f84f998caa45027cbc047032e064c47e4f57ad6a424a7a2c6b1199e1e3c2ab81f09e8342bc32f905e9e7b1bb433689989e7715cc2db8a2e951311142ff4955948625541e08ee09497292c54684a115113cbe11290fe9e4b3c8c16182b722953c8e84d82b920ad2fbe8a191f323d2033c8904b05a38a2fba57fcaff093e2c1278dc65129cd3c162ea8d0c89a725342694efd898e11da779c53f26b13bc6155968d0ec138eea9883071855047e08f8e3a9dd3111474885fe998b0c1c6624a9395262092772c1f305c626ca756c7710ec61bd255bc6b30dd92ad6b148ab885f32ad417c8ab68ddf1dc43b186ee86d746341b58ead08063f62771c3fd2c4d2f061898bc08bf715e4417872f0bf532662508c6a8a5b08542964afb95f63262770ca4307f1345e6068ac506322e5264ccae706323262153c123023e345c1534ed994860ffa76ad2c50fb252aa186c313061a2b2a578c313061a0bec5784ed19752559c55845d98bb2177414c8efa95f70c4c1868afa9b6b1e546da4a438bb2290a74cd6af1d313b36ab78ab09d8b1dbcaa882749bb32c541944b0b8cfe2c2a66fc23f1212376257ecafd0942337a760c11d13a13af69ef8bda9d73177c2ed8a409d6b19fc1944e6d8dce39b2758c5ff0f1e39dc3764eada31a3f5a754cfc100fa43625afd13f16bd3a963cc86ec9d431e3c3a04a0b82d6282a74ec31906022bda74cc8c703e11c46b5783fd07f61c445204e91999e1f52746c5d118292c365868b069b772b34ab28b9c9a9b36ec6a64e89988e3a1656b8319174d36ee6dd8c1f060e2b2a741d2092292583c1c14da99b522b2a73fc7650eb61bb2643cc57159a30f44c38c529413321c40641bd8a9606f222fc45f14112bce579972a9b27009c0428d930ab539ee3a384489bb31e3c6ec4e778af21cd441785fc8d6f1adc4944def9bde31fa3c0c78112b139ceaca96de90fb244443e950c9cdf39bc739909508163eba739c403080e3ee2737cfb3211e10448534e6d8dc220bc4ad4b23982e304c2508ac48fd331646298c0f16961fa46184a8ba0da3eac203906893c3008c4f045f58942274a123c2b9048d0e9620983a484e317d454541c183822c8a0c6c271031928ee2228a3a9cd715ac6ce47d189ca1f424eec0411d611c063338700938f1e544ee42ad864a271a0cfc66f0559051e0a3910e80d701ac0cf4e63807a511a1d2c5c9074939860848d9880271584009408f83de023a6d5c1d31b55397e3c193869abf43c46f64d5989ca5822671c39319c5003e251800e8def1af4aeb45d18ba21bda14ed681053933be6299789187932f66af8ba89383430410a89c09973006c9744c959ab256725e1c02719292bce65e8af296c30bf45e14363997233bc1b0836316c1396e16182b920c139361fc83fb1c971524721c023043533be64e836516e532e65c58cef06be32e24fac4d308ce27d2494d681125138f625f95e4943750b48be49fd9436005c4fe4e3b8246071a42ec85d19912bce57d830115e538b601380d497bb1e5c3774b6f9ece104c7b8485d90ba2dba583cbdd160d2c365868ac085430a841a54e2ba3a2420c7be80b92375244e7db840d21491ca63c087291225387670e8f7e8933180c24c4e29a46642dc909961d1f31388e0ee8e1f89f6066a64ac83519290ec620683b099bb0ce40be4cc7998e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24484c93091a5a35ba0a1caf102862b941808ae282870c641838c90812307b40a181ed0b6e16fc2de808729de3dacb03907103e608143dc978f262a3f140f5803b04de099c8c3804f004a096488d839101221b7c37282392d7e198c4a7895b225a118452191912316044ca214091a0e253bc048879b04f227dcbeb8237958a01ec5354091a33641c4a778091046e1e3c4fb97d7158a30646068c0918260754a9a96e88123311463c878b012107b62db85bf0b7a021ca7786b32d0209fc186879b0de20d8c1f781ed0d0a18b413e45539a9225aa0f6d4ef0d6616f42df830d0f362d7465a86750b46154c5628adb148e2b5c0ec96e7158607b411c83510cce24222a9c31315490d8e60b831315a909fe35996810b6e16fca77960704fe1b941b183ef050a096413782670472446c2fd895b2332290c8c589111042219c6ef83d522f90d8e35996810b6e16f4a77932d047209f43898de522d909fe35989a316fa1bc458a879b19a6305c11bd19b19a645b46068c1d0e464c7a048cc1715aa311463482c304fd021e04386f31e6a02443dc81f788ea0f720edc4a1193217ac6374091810e1bcc79a9099261234b470a86b3162a53b4133809121822de45928d8128fe57746c783631362350c6064091aefa3ab459186111d6202440ed8acb26822b6a0edc4a118824d04637409198f23eb497391a304623dc2043c0870122050e68b8cd51589024604381430cea076ca7785bf0b7a26044e08b230d0e1a3c189871b15a9021e0a1868f0122076c0a181f7046e16dc7e280270b7e154c14294ef0b6e256c04387e7037e0f3cbb74553a9de1b7c2de85bf0f362d747a585b704f2256c2a98a43183230a46018207206a3cfc87081f924a611d49724553a9de1b7c2de85bf16ba3d2c2d184390aa61e246168c0718ca081c3558e4e8aa71e242d185eb17f64afc47988eb07aa041446292d71ae624e4626946b13ba583211bc6df0cea1e6ca7785b70b7e16f42d18b230d0e1a3c48b8b5d0aaa290c043823715ae2b1c56d8ad10aa6291c0ec928503da2b0c48482388aa709e4561860d005e210c4d442378b7e168c0ea84a119323094637855314ea01ec9428f4f1ee23da42f5887d07aa13649f78f6713ba496a0fbc0910286076c0fb868f0b6e11e42df86df0f3653bc2de8b5d1fd107de36f879b29de16fc2de82370d1e2d747f5409182861b7c33a81db0f3653bc2db85bf0b7a26044e08b230d0e1a3c4ad80870b86290c0fb80910e372b6c1f78a4703b207b411c862d92120a120f6c5bf15ae16dc2de86f90e26253c5648ad306b6136498394ba812353bc2de85bf0f362d740ea84a1193231bc2a98a7500f63d3c7b88f69050a02441ea825903d9154e0748bff0c1a25c462741f7a9de1e6c2de85bf16ba0fbc56a8a7900f63b420f6c2451ece20844338dde8287076c3cd94ef0b6e16fc2de85a313462df43788d2d0cfe1a8c35686b11646245c2e1855302865c2c30881ed03ee2b5c5638ad1153e073c27292fb118220f4b53802f28aa2b24561828d15e907de2508c9900f62d3c5ff860d1ab107b656a807b07de29e20a1c5bf0e5218b456b8ac715b62b440a18a4703ee088c83c867703d907de0ec94b51ff221020a1cac70286168c13c8ac3262a07da316c50b0b461284a498c9900f631bc612878914ea0dbc13c8bff262a1834103862d21d60b6c38d945c8e53168c56a8c79184e31f46348237292601ec53c827903ee30022a9cf291ee60aec50e8f5883ef1df430682070c5a07dc38d90ea846f31a46138ad50b46081498a94b504f220fc53c881700f608da0edc5b70b7e16f42d1830d03b61b7c394855311e11ca6a778685004e25922a9c92b03b619d418694ef0b6e16fc2de85a30e52252456b8acb15b650842a98ad3159e253cab582388e5324ac0ed8729061a16dc2df85bd29de1a1c4db8fc5004e0a2ca76895b010e03643f349b7894219d42d18c9918de31044db94210aa6319c8028c5a9257076c36f94ef0b6e16f44df892b0d0a25967e8827c92570c3456a872903b631f4a7786df0b7a16fc3728b5d188a074c6138c79137e16dc4ad8fe908f2537c7d887131869076e18685bf0b46076c478cc17183230342a9828b087230420edcb7d0e520c34a7785b70b7e16f42d188f112922b5456b8acb158e076cb74855310aa2144567883d25ae24ac4fe827d0d461ac49578ad115865a9ca5a80e5159208141258276925716fc56b830d15963fec56a48f193461ca418685b70b7e16f42d188f10f1e1bc435686b1122e32643088fb103aa128462089652dd22d3c42b850511de24acbbb4fb1988a309c63481d32dd2215441e96a7005e52d4a2a8c35180208141468fb091e31ca418688f09fef3dcc4a8d71b20f123c62df8ff71932254425088f092a316fc7fb8c990516168c622895103a6179499a8439200f182c62f4ff78b6e009c2de81471fee156c1e7966e92a316fc4a88c789fef154415482b091e307546128c6f188223c442c88c5132a313a4a8c5b70b7e311461381d32dd2215441e89511fd331a47e28fea92a352d41028fea8e530c34a7785b70b7e16f42d189511fee3fa433a89c10d0e1a3c3948ad515ae2b2c56d94210aa62b4c5679005929e242c11c47298516326421c87289933326463c47298e521284620855318b51ca663e8c4503a6) (ReplayFast.packedGroup 6 0xfe414f9672853b154414e84610ed211da14ec3f7026a0a724dfc0230ce20fec2618efc92731a5c5be89a3079e16dc41b85bd0f365e0c58589fb0cfe00942a885e3262a09e422483f308c211dc35d85068b1b01441578f4b1ae615a44db8939082601045d992931e5240d4835885f2076163494083bb08f218424dbc10505165e0c05f49b1901a4e444d883cf1bda1b924d8c80d08f219349c88efb00a20abc4db83cf1bda26c412885952f1e4ccc76695d9004615d424d875d0eca26fc145838b059e06bc1a79508937f10e47718cea936f203423c939100a20abc08283cf1bda26c44ed978e93633d2c6b995950ad23ca481a906b007a555c93446e59c762b641848ac68aa7154cb0345218dca14822bbc5772665263e2eb8a1693075704b3d827692d75c742ff42338c4208ca4b2c64d170125262029220902f35bc394ccab045e205a119c0e504ed089e3948f0d0466089c7e5425184ce23c4a7685cd04a2392c127493595220f72495c07b151924260138133026a07a451648f184ce4c2a43ec1f1119e1afa421c1490a7714ec1ee483f804605f433846e58f365e0c33f978f262a09e4a8e46df8aea1b7c372869116b908e62ed85df047120de6f68fc48e533f7c789822b1f851c6e099958e8d9f2d7c290410381f6040c00446bb925e1e3c34897fc8d0b0a2c34294ec8d5701ec0e8937a8d0b03f413b468390ca1b244ff467d9a5e128c68f45adabb2126a290c10505150de670a87b8851f1a0c297867c84cb04d45b3405180a20a3c6bb826506f219346b7437980a235dc13290711ed60a3c222862517522e545d28ab12c9e0de48cb88e10aca20043d3955b0e350de62d183cf005a52bc5cb8ded174109960288d77051e1114406939106f210dc67585ad0b8614845678f35040a3b3422c8ad309ae0f846a18265159609ec561452183b2129403d8c63019a14846248c63019a3cd413d820501ee4f6c6a845c394fa129452345ad851e10dc1bc8051272220346bb844518f62b5453c8c5f00f603347b786cf126a311479a827b1d9a394422c8cb28b271aec7f143798c9a0a3e0288d77051e2ac456c8ad70b560de408386ab232d0de61478ad71562014456c85ab15aa35dc40683791e6a3b3422c8ad319d6135c233919c86f30144406828f15ae2b145588d7706f2170c2d693331d9a15d42c9868515b516b643e8cea86f30144406828f15ae2ac456c85ab158a2b546bb8a4706f24ccc76685730aea112c22c8ad30b262b6c67584d71a8657e456587532e1616b454f459395b219e48d385eb19d50de61478ab100a220346bb828b07aa35cc1bc87292e163d2c67580bf10850de65628ad9156235dc9ad8adb0cf23fda147c0511aee0a3c1bc8def1ade2e9a1bcc28f00a235dc1bc8f6b20e2465c6b788e117522e943ff92810b2653e438dd1870796286a2c9c78313a50de614780511aee203465e8f351d9a11641bc81d5094a164c766845918ea081462b89cb09ae22f46a192d7189209e421c8d508b2731d40ea844b14fa0a2c03d859319065c2c5ab84db08ce3db22c9c4d92976260c45e81a511524dda1bccc7b0b563dbc03d8a7908d6119c6759181233a04142088fde851f01446bb828f1bde1c6c5d3428f80a235dc2c9871b00a20a3c60d84a5182d0a3e028880d1aee164c14784a506f20c0441b8c57107e21f67a583d5020a35cc421c413127120de18084a51aee320c4218ecd08b231d426c8467106e467a421cf4b106f17ac62b437980a220340de8d7714fa01ec79483cf141237b41548f59056e3d92147c051101a35dc2c9828f0b8620dc6758379107f4ccc76685750d090de67a585e92bfe309c09d8c7b0f06168cb8e8c4503a60de442a87e3107a241c0aa94a32c8e529c1118cda906f31ec9ad8c7d0cf24b9c8d3428f80a231ec4068d770b2606f453c807b03a24dec62f83bf2e760f5450482a9184e33ac1808f59051e2dbc7b88c351e264b9ca3c80be8b27168c5d48b95174a0754252810708aa4ccc2c990e3230e00b4a57896c902f08b47cd4729a6264cac0d8931705151c6e08386aba666581a342c4670e8918b6b85828a8b8701441804555877e112229dc43907910d8e77b82b086033bec60a41ed8ece1cfa043d313071606c499540518d82021c028909926120c0469691971ed641c447088491002461c3d3853b21c61ee470a8b1503da2e6a180c087172a021c02886f30d1e2eac5d28ab128c626b43cd8b9b2cba2e7217ccbc105f109fe04b809184d65aa2028c087172a2e9455881d500a20c3468b83730f361acc37880910d1e1e6c35986f10cea0dcc2df8ba7172a263c2de85a317560c0411c83510cce24245c9827f2dce2972180c98f0b6e16f437c8713129e2e645d1835b2d0d02464e0946280a3021c5d28ab10b7e2e9c0488f6b20e2014436f86e50d1e53bc2df8ba70b7a2eac5ae9199052317ac5ce41ed974a2e545d5836129f90146a778b9513462df48cd97d7023601445cd879b0cfe27da028c56f05861e241488dab00a21ef2048c087174a2ac40ea85bf174e2e54a3186b1298e2eac7dc8b9701222e6c1b9879b0de219d418082390c0a07b2180c98f0b6e16f4389894f17322e8c1ad883684ff16fc5d3827d84f22e4c30681ed92e22e72048c6b1298e2eac5d281d50b7e2e9ca418859118a26545ce4087810e)) (q (ReplayFast.packedGroup 6 0x55c4b4246238d161a642ad45f997b62f2c59b8bd90bc7136c6a140bb8e9a02ea2e1d18322fe10547eb45ad8ad64a9410142f99bda16b20a1c14305f22aca012c025107d16a622c848f1dc11696a6180be85232e9c1488baa8b1b29c45ce807b159915de8a68dd507f6008c3bc455d98aa1aac6264515a64a145498645558e7617fa2a9c1052c0114f65838e9d1619003e007880f10b914862ef871688b70f4c6e743b9823e0aa21a9c4ff0e890ba65cd8b97172a0d4c5cc425185622e52126c21329d9089e3b286ad178507f63108448810f021c7894177849a09da043cfdf04623eaa028c1f10b22188a007c051001e2e04113800f010e325440b8157974a5e245cd408784a22ea45d28ab103aa021c5d387890a16089c02881fd2a6217345cc81572e3a09e45d58b931ca218345d086a529c2506a0abc1fd174a021c5d3822714ba52dc460889b156254c445e888305d237b45d0964312061a9409e800f0fc60c2c0ea805102ee1b2c224841b02ae0abcad6887510622024a9988e12e02417a0bbcba5174e52dc46188ef1182241c3c48991131a42e47cd81770da626a4317856b00e6106c32a86090c0e0ee222ac6210e8e0394bb441fd810e2e9c113800f00a20abc7b591970b5207f4074827920e25bdcb0e90e32b92461a174c3af2c8634cc5d083bf173d07f65d28087174e089c52e8ab11ed601cc00791970b5216943c48051055e41c40fe87ff25020ba41e591870bea0eea174cba5010e2e9c1138a5d296e230444d8ab1001e0f741d7964308920efc5d04251844e003c40b4227801e01445c08227010e20349c8828b19d653b400794ef192a014479a82511d9a09bc22c810b020a11ac21c8ecd01b20f743dc848f21820ba46ea96271dd20daa113c00f00a22e04406800f27223cd40a582791d9a021c2358226873b0f2c6f642278aaa0f72043c051001e2e04043800f102e089c11ccba515622ea44c38b9a844f1e7c5c1827b010e11140078817174a2ac452e964f17522e4c59680cb088a2974ac18b9d118602b49e74087801e01445c08649001e20349c88f351d9a11ac406800f27223cd4766845908b6014434f8087192a33ac22294ef07ba4d3432787b9091e25544849626810f003c675844504724e44406879f04f62e0c0a580bf044e02b45ab9471153d003e2a98455001e014429080270a7a021ca7786df16fa3cec2ea89a3055e0f5408285ff162a35348be929b0739154e22a852112d6003a22ac53d00a21484a77800f0dbe2df414280271e76175422a453d8a420c0400745218c8a003a043c00f00a219142b98027010e28eca7783011e76175436f89a30d820abc1ea81050bfe5c747a28b150c223534545836b2b2a391c23391852b7245ea043c00f0c8a0144013828b010e53bc36f8b7d1e7617541428455879e39ea14fd34b14a21f9a043c5f9101a1e540434177974a2e9c5cf81d5273105166298c4d2b064e0c72f400f828a168c028800f0b7e05dc5d28ab1174e1e240ea8525118623bc3178b9d0bd61aec5d5417787aa003c2df814500a20abc0bb810507de11546dd8e891a9a0a7c359892e82ef0f54028817704a2003c2df802729de24e41454455acea0e768388bb322f90a7e65a85eb15b60c646254177801e16f42db85bf004e05142d180510aa62e945588ba703aa0f3cb2088c311de26a4302860b0c1a2e7c5c987470872039413b81770d5a4c92007c29f028a168c028800f04a21934999855d073a2ea44c68ba513222ac45d08ba72b061e1448181d5027a1a9446088c30916241c47786d31352195430586090c0e183429e83b924be002c02a82451ea90e760a2829f001e19342bb85a30b2a11541e78c95266615d477d839d020a10e413c93c100460ff47fe83f798ae0c7c566439d996a3254142839d0e8e0f7c1fb831f18f631fc6368a7d03b2590409e807b11821f8c0ab43f795aa2b5c5238acd03b259042f588bd11862b6c45488ef2e161e544d483390e8a2a7c3a98ad309aa243a1cec3f7063e31ec63f8a7d073a318a1fbcad515ae291c56781d92c82182c48f88c2801f0a7c0a285a300a2154c5d48ba515622e840ea864d1df62e9c0078b9b079e5904a5788c32a6223bc2e689a90c0a182c3068b9f17261d1c9869246853f0a7c2db814507ee0f3c41b43f780a21ac449780270b6e16fc2d18553174a2ac45d38bab03aa0f3cb20976f118606fc47781770c5e26a421c85eb0c16313214fc1450b460a7c10285950c9a11541e78ded0dca37ca14fc1450b46154caff8ba9174a2ac45cb878503aa54c4a05941c8473170c53c414587aa05120bbd4ef050a0a2c0bb868904721f9a14ed35d187905164d886c10c9a009ca778051055e16dc2de83f7079e148412888370d2e26dc49c89a316fa0a2ca768d4d01fa042c10986b3228a36ec0a2858d053a245c14f82ce8b1b0b642f190ab122e391c78d452180a21a5c29094631e9616347448d4d228a36eca5285eb03b62b6a2c6c69716fa268c3cd867f0b1a2b5c30885eb0d762b6a2c6c307184e128461245218d6257fc378879b1a990fde4d8864d00a20f3c1fb858d174a518c358892f29161a5c5d58ba30de213643cd8d4317350fde1e785bd0b6e193401394ef00a2094441b869713462df42908939051603f408584390c220024b1389bf25521acc8a2829d122e) (q (ReplayFast.packedGroup 6 0x2d6c60d4a9789c6135c54b479995ce39bc1188c6c8beb1e242fa42c18f321bd215fccd305820afc15e90c294172dcc26b8b708fa346547ed841122f904a68298129141506ee1bb8b16828306ec0a0461f8fa22b7a296c61f0a591ae60b88e2282ef1ae464e40dd81ba05da0c6c1b9031909ce2ed827293eb135449246a98f121aa2387c94f13e90a8638782a0962f1e4458b4141835e05024e4c1cb1391262604c8988949b0bdc5264d059836305c2528ac492d7364cb448bfc81df2e5c4b58ba5165a2ea455881cb01dd2cee0db81bf167532661b28baa979f0d645cc49c786e60e6c4e387950ec105ae0b5819a976f006c7054b0f993221f6098812b00690c0608d9527161e0a9205ec5ff0516490468280bf004e17fcaa6828b0f2a2f3c05e8449060232e41e882850c421d1c23c952a86030c0422485ff0f2a0dcc259800f07ba0bdc1908429077e1ee443e8733101a36648088bb69a3f137c5a94d05826602f2676c0ad17393236920828a96df11243a38284944b02fc5ca8a6b181e2dbc5a24861817e28ec5838861173902f601385ff2a9a0a2c3ca8bcf060202f49b29241191a0cbc1ee84492e7610bc21884290bfe11e4197879506e60c0405f85e5070e06d423b84d50faa0b941708125144a306a092ca3b024a2aea646c0bd26ca003a430c0e3191a21825e7c57b08e22ca25aec80d147521f61ee8449085e0efc43e4a258f622e5460b96f9183109ce1399668817b289402493bd0bfe06641cd81952a9a0a2cabb83732e1602f45ae828495672f3c60d4a258bfe0a2cb85832f03be53bc14284b3004e2f248299249060a2acc0cd82f502da085410981311449336e0718c8d1cdd2f3e5628c17130e30325e4c5050bfd1a2e1df874680df414c924806f0335021e0438bce8583421416091d885531d7415440878d1610440434b899712137c6934b05960a2f241ac8b4099b3112466ac3cf0865334e7e7916e970f139426b8b86997b1d74b654cb587ba10d41e44b5b96b60c745504cab823e0a9256fd6b115bd2c1e58396fa993b0f1424a4181819a060264cc16d01492cce3dc87471665214e225885281bf009c1e580df089132461cd968286eb0dd41524c8d85860adc82e4c8b804a086a570c4772d86118236fc1950dbd2b7e68384df1a512b7656f8c8b15ba2b82645cadf191632325c8c713069909d62f982751fcd2db63a98abe8f7701ec3dd4a2b88ee4adc51d435b94562e441ad8b6c949f293c1ac96c68573418c84382b9218d31b67c495951e652b7624f84a515b911e61b98db509f20c1210fd1c5043e1b247f8954523650cdea1696b4843f087c8db4241866e09021ddc4790775319e16e953e82075a140818688886310c41ee4bef97de0f721a2c2df05c20d1422381c6984b2ffc6124b0586ca2c1262dc467090d30961618c079f4a088c8864bff85862f0611882251e992c1e5e08b0705722a44819822b20c52ebe84390830d92422a599d5c9042e16640328432960b0d6c59942b58f72204c9a540e3ae460ad45938407043e0aec89940df8866037c0714a63960a298a092cbaf02492fbe417972503e1294687682231ee921867918a510572418c4308f2687371d7c1cd4bd99c8e15bc10194f10b092cf665081251b3128e651c8b3c860b1d741824a639b96298c5d98bee97875c84a7b4bc1adf62c1c5544bafadf624f45838baf080e340a5d7cb2715c60ae42c04b79a2a2101c7ea421f843e3fd25b7c0ad12792da6831903304563c9a0cbc1970326071a5b3c581066e40c47a945819eba16048694b5f9e8608947c54b059ce62c125aed55113dd2cee0528602966f088c7a94b0597de2c12528ca511f7d2ca64128740964f41ec89882bb236d2c7ea32924f161f19bca3f4345838e0d146644b0d8fda0bd2549c76715252c1e15b82c31ec608c48b14ae795ce3ed257acbbb210a50b48d84af1a0a23782576c5ab0c5d2b9e9009027080e489a572c1710999067eaa0819e95c7426c7c7822322012ad69a6821695674c3c77b48ad948a22b20cfc2191632067c1e94aa99e72431c115904695233ce415c8f26951702b40794a658c16558a531d0af209a4294067905e94bf0c9c0704a51880e42b2527cb8b06b62da2175c36506b20baa522ce5b21860adc8af4a3b9476291415c95a6948b456c15b90bc9477474c89a82bb21050aa63b2876d0ee22aa2153c2a7055128b67db9093080e429250ec32101c1286e2038413245528260ca80bc93ff30f46a18c5293fb29e40568b5293f71b34368902c93bb53b4320827693b7209439f49d78136275a4e9c11b0ec11bbe38a915327a11b9637295128b4b11142d245f78bee1a3c37749c1972a37f45cd49bf98965e2463e4521a342469c391919e86870d0c29049b7a58a5a3c07b42278d5e089a4d8c5c90b5926a60498bae92d7297c5328a4514c625560ea80ee927353ec66c8d04925f29bcbc48a78923f06fc59d483f94de29f418e8a468ed320fc48f87691601247e18b830f19d9170e2e1891f0822104c8cf491f9fc2245e2078fdc921358a455a8ae7062a2c3a481cc9b06725d7a159c2b31fca46d420a91b0907f306c64e831d15d91da61888b268e2f5fdca5c968e8b431d942d046df8256064403380348da7072c52743f787ee2e7235dcb1f1652127c595468ba3023d9c11890688d13) (ReplayFast.packedGroup 6 0x71a5dccc0118be31c42fc966718692e266d78c48970f1ac465b4b85a392311a0edc1db29490ad615a8b8896ff13942fc4b7b8c065aea581c44516052dce66482f4868717041a181f096b730f4b168c528cd33c4403e8f608b37111421c83dd2a9a0f22247c48f0b3619a435f4b2983da1682590ce2d032d07b63af81ec946f12ccaa68a3695d715ac9d89748871b32aca93866f0aa20e321d8c3b121712aae49287e887630ec49114a938b6e5b5414c486b90d61b7485582b71d5121ae855886b1523331c5ad49f38ad618f2223d3370db50ffe05083ff088d027e04f84470bbe27ca542c08d2f29298e5dc92e280db07cc036803494732e545e78b2c943702841fe44c998a631546268c57079a30f21ffc4c907fd0d5661f8b4d06aa30ca505cccf0d0927de4468cdc877309bc5754341813e0d04ae68cc8823f047c1dc497b9e5624d654882b705863d8a493cd8f1b6d240e20796c08f53103c5bf43379eae0cdc3d48f3087730ee4b46837490c3088487e4479873611e2261c4c31ba9204e50d840d23d91ef615d8bd88f630a04aee927b17d11c1e2ab8a2885b31b7416c82c321551b9e3ae87652bf6503a36eccaf1fe51b4e07e81c688c31184872467ba9de071a2b7c56f0f7914262b085088c7b18f48628567218d18f62b285610abe43222fccc711a3e314a2ddca390bf116d62ff954d16511426364867a88c342fc1109108856b146c5c388da853f146c28484e5141509763139624841709744fb412584ba240c0e88a8481df0724369400394c6000c920823f111a0dcc3c883390e3203bc17b802719361d145848767124e155c38385050afe274c21b83dd065e0ad440983f910c21b9a001c0ef0dba0494b61847701de08fc013879f053e000c19792b705c2082c2da85bb0c7a2ba2105c2e10f3e4adc10581270c822a4c2bf8d5e853f5b0c23b84370b7e562422b8e7f0d5a118414f813112825ecc9dd429f9d8227ac590400386e6110417b832f0c9a19041c3827b000626ec230829f106a25ec1718517126a1ec45838aba926b28ec373429f921a25047608935155504960778467024a046c36e879f053e16fcb2a832506e90a7e11f8b73047a2c243cf843708820cbc170904b0c9a19041ee81f1075e1ecc4b1829e824b03bc36e80ef024a2dce0cc8688824b19340778373161208fc21b8441070e0f740928b0108ad04962338487075e2c24197904b053e2dcc0c984fb00ce0f242a483f91ffa04943d84b73976e27ac1e4854907fa258a584cf9726c92c0640d89eb0326019a555caab17092ad664c8b2c9527579450492b68c6b579431a92b694c703bc36ec6dd0665282694c82e1121924b66df8ba4920709744fb8b008f772e8c5d284d9175503761bb8ee107f60fe417280dc853f314c5668c5714e2313c3dd8b9c825b30bc61f8e57188503be326813301de10dc220823f004e02fc0968791053e0c8c50e83dd0afe5d5439f890313b62c24233817712c62cf22d4d6db197e350cb1e412d817e03bc21b8441047e0a7c1bb8323143a0f7409681350c9e1904a76892d141216a44928c868b530f7421b81170b5224d44f7492d817e141c62d944913de2cf408b8962853f02fc077843708820abc11f82f7004e0b1c2bf864f06621b04ac484571cfe297c49694ed07ba0a7c08b8a6308ce24945024a6396e628163088cee92c720347fe40ef86421e7c193843708820abc11f802701de5d54446873f1206141449380bf04f62ad467082c708ce15fc5318a93101903be326813301dd1bbe96280f7162e2ff2077c0ef197249c41e8832104f62ad41c3832706e610dc22082af047e009c16381350a2e1bbc50484c7124a2dea263c4c707f51bbe220846712c6281437784c3049e203453140ef82660c8413d8ab5064e110411f82c7017e0abc0778b7b2df624f47d1841300fa5bfc571872117b12e2e7a3893d082a3e8a2d0c73f0b42276a5c2cab1165a2e945d48bab17324f3402c4b7b959a30845ce8c5714e2594c6294b7385b242ac723959529ce0e0c7cc4b71a24a022c8014b5b9f1a3e1c24cc40d1e2d1176015845d09311ad66f686b4964f315c6298acd005a3082573cf25164d29266d38ad493ef0764524437586ea27da357c6af159928261668476906b02fc0248a088dcf306c5628c132e8e305a357cc5718424ff4629423f95ce08fc2df828b15ce08fc1b985bf1d1908fe3578b5b15ce5d0c11f872f0dc21b9c2bc802706e620bc5208cdf106a0a125adcae70d5e009ca778ca31cd9289622085fe8d5f2b9cae7878f1cfe1d04ae78b450a0a4d94ae785050c922b9c5a2878f156e0ca49208449196e1abc4ec823f07ba10a45128719249e21825a2c64915ce0c9c1454b41981a305c60789cf18390b166298c4d14e20b1462b4b178196034c5394a3386e60c845194b0f840e4ff2573d7432b9e2b9c39d8d2b0c920a141b98b0f065e15e422495c11cee0b941194b0fab9e1a74573c64901792aae7a3893d2df62c1c0c28b44951f2e745c98b99173e599c5d147158e2a0b8494c4a5b8a16143c2888d0a94b3139c2728a8e94af2cecbb7476f94b2295c2718a5a802f005c496876e954f414c58746478c8e2b9c5a0461f8c3e52745bd8b8b09ba2e1254bcaab154e2ab22f6c5ed152a2c5c54645ed952e17b258bc4dd15352b9e2728bf095bf)))) (q (q (ReplayFast.packedGroup 6 0x17ac46087e312e218bc3a985a31c1e19d45968aed16ae270c54f8b4700f60c1c09d8154866f1e143bf8c82836b1754aa340839a5600740f1837301fa080401ac01d004e04ac06a833703c60dcc17b8035004605b40b589b30ef213542398505064a0b7c4068a3b0b3500d635c833707120bdc0da80350106111421c83fb069240445e48ffc8693111462a8acd0383313c2fa8c52810704ac1b9844508e211d4a0187611476304c60b8ac508fa306201ac027003a04ac01a8337071209e40e0847108ea0f5440683251cfe3504924808307965aea0e0c1b50d720cdc1c481e306e611140e08473069207c42fd880d08720c942bb89250c210d26370880c838306d4013801d025600d408e83370712078c1b9847703262c8428c80670fda0704197853b0dc60f720dac027003a04ac01a811d066e0e2413c83730eda1d9cb54947f036a0e3430183490ce611dca32814916410d26b54838d0ece51fc3b6812b088a0d2459285d08c070cdc13c96a9036a0e343b3947f0eda009c00e812b006a035408e838903c60dcc2228cc90a760d242e8c445101a10e40418bef269a1c4483a8afa8a771ae4095802703c60dcc22284770326141428c86710bfe3b645318afa871b11d440683d52ca906d63b382792d5251fc3b68027003a04ac01a80d50d720cdc0f1837305ee06d4664838d08e211d41cd8a3b18263074363853a871b047419b82f7071a11dc51d84d50a0a166e6098c1d0a77305cb178ac4871b053c222834902124d346cc41b5825604741c6847508e649240da438d84f2053c222867328ca319c19281bd010636620dac54b088a11dc9618b250d0e0cbc9a682f4823b0cdc1c48279004e00740f18373088a047423680d5026611ac23386b915c234ac0b58635036a150c0118c9120262494607861114750cde00e8027025603541c481e306e60cdc05a816d0336071c1c686b108ce125423983cf0dd90e360a68133065d0cde00e80270256035413c81e30c06162c19b81330dee0cba19bc1e306e60074013812b01aa180c41483c72edd053e19b801d03c60dcc07e80090402009c1c6851b029e111421c81051282066c0b5940304f20e24084816d25b63bc45d6853b08d611b45158cdb11963af41928c9916f514ee00e8373066e078c07e8201029e0414924838d0a36166c19787b528c614ea2cdc01d06e60cdc0f180fd040200240a7810508720e3428d8279280611141c48ef1064a34fc55d853a871b053c6958ba4866f053c6958336829f110c0a78337864e0c84636419781825d120a7c01d08ce078c1b984450b360cbc3cd827901fa04241008197298614140c9847108e617fc0a797df079e5dfa0a7ca6303c60dcc00480e9029e28fc027838d172a518c19b459b864a0dcc00e846708e6412c129812b0a022c8455d82df14762e52129c01d03c60dcc12941038332040a29dc2f7088a14ea1a3c777068e027c2ed92e08a772e845588ba7174a11f609e847c84a703f4100401d88720074023804d07ba276c3d8401d803a09e422283af15622e9c5c98443174a1e240ea8439173a2e7ca7184e502622cb208fca2d03e1007e2e88a2e803b09e45558389003e006c00c8373003a094cb5485df03e2152421c83c910361b1200ecaab023e0f3c023804904f22aacae48389009a007400d801901d236643f48b67064a110c591859b0a760e04308843920ea15241ba83fd10d51fa600f801b00320c8419387e896cf110c406411f803e006c00c811f0d621b1635e87e8823f2aac1e7811e84cb007c00d801904c9047e00f801b00320994026804701fa012413c8aab2b925bec49e83bf071200dc0f18373088a03a45e583250dda3ac408f90751f461b140c284731e8d1b162e5808b192e2d9c20986c4979736642218145065e3414a24904b08ce11b47708c251cdd2aae5e589db8092011c026801b06e6111421c844307ba3a344ed8efb07fa05147fe880d029a04d419749db8092011c2228373009a0f74746801904f2110c21c81bf036e0e2400f801d0036078c19383250b6e16f437486e3071a053c74c89db092a2e44098846715552f2e21c8047009a1ec41ee4a93888a310cb1f8ce915ad1ec6024804d00360dcc22284431d1a1ec41928ded1df60ff44b1c96302891ec600f801b00321ec4bb787e984ca0cba3d8c37303c603f40e38443088a0dcc7468019008e012413c93c10712013400f801d0036078c09a8131065e047c37486e30b6e16f453189f71d322a4c3d88afb1ffa1fa2549c2530bbe2a4a57dc0e90c2221ac5914145888a315c62a8acd028a2e72028ca4300a12ae657d8bcb15720c3c5da4937926e28a2299cacf158e14cc56146c580821b125fccc2328122fe2669d17d2d8241c2663ccc7248511362de844c998f331cb3591fc998f1044207902292f313d422c89790a521d94b2647ad80761eb265fc3d5047d32be172821883c30784a434c9d839602b40c34c9b8ce228c264cc7b9163206dcbb748e38e3e0a3c471811898db2e5c5d48ab112aa2e92621c4450b5630a456b8b0f18051abe20390fe840f3084357820717f530d6548823121552fa63c28be890fb009c43e4a2d8bbe094a3deca2d1ce647fc3de9142986749249878776985f17ac91d872324692fa63c48c7e97b310248f44b7b878e2dea1d8d237076240825e7c2df0682) (ReplayFast.packedGroup 6 0x1f471b915f0e4a06141e6808f2226077c6194687888a3a32339c40524e202648a8451382120f5c11f405d93d6017400c8141032a144a1aec08b24be1f24943950101660d746ce46718ce25e3a31ac7bb151d18ce21483dc8c63252491a45fbab06129436c45bb8eba5ff22d4c027126d13f6385874289a727bc14244c9916a4a4a0b6c19b02da21f2037c02700dd123e511873c88f3009c49f924887371db43ba839b1cee5bba230c03f2a2e3c221e6d50511ce36721aac4fd08f10a9e56284a50f0a04f4a6786c11aed0a7e7b08f5b0e423d8a0c1c387054d01ae2bd806b047e060a10fd0f9206e0aec86841838c9201ac2bc85730de602f2094d0e520821182090c60b0c1a322208ec7f90da21b34863406b8212003c32485ff088604842bd8129021215cc00786490bfe041409a80fd04f210e4a1383dd0a7e0c8410c832703c60dcc08e8547043e1ccc7488a3700d6123c1e381c703063c1426941838c9215cc08e81290212003c29f832104f2086421c8105043e135422183270bca053cb7d893d1cc2023c6f78cb30306094e55f860b0c1a2ff210fc14f2df604be49e8f47030a023a090c1090af615cc1ee8439021615e4a7780fd0012041417b8129023a19242a385410a7e53b41298305196e0b1c09a8331024255442a6934b00da5cb4a2488a5025e4044643412f8b5204bc2dd821f14060d54b6d83cd053d087e10f84c88b5316a457a41218242210c17a42539ffe1c6417b82af0bca135474884f907f2094c1918f4513b217ec3188c45011e317c49d8c788c63350c57e95d5160517ee6cc815684a70cc417282e10d7a2cf45b387bc825315cc2bc81290c9217fc39c86030aee0474129459b86e60074100457786662adc19441298c0604a4082808282530424094800e856b0d7c047412f856a236a094d4ef0c9215cc19983290d663ac208ec6490bfe17ec2cd811d0aee19242bc85730a8e1504318816f191e04248eb8305073632dc00794ed06660cc4342812f042604a2318c5fb0b3615dc0ee819a8c07042400745fb820a15da2fac7630ed61d022cdc649179104762bb8649020a2f242bb857b0af20424007811d08ed15de2bd823f0c925d0cb8585fe8a6b13a42728c7c868b0d14153447d8a8614fc29a4003888a000a212c58b16e50d263218c14811f023c54f413f87c24e72047c08f16aa10945a9802916b21dfc0ea8b2d027e2d2423e8859118a26545a5413f811e2d542128b5300522d6409f8349169514961d78494827f09e45a1808f16aa00a45ac842516a60754306813e811f111452a8b2d00f6023c2128b5300522d643bf81d51696138c4e785231692230c13d843724ae1bba047c57716ae023c5a782f70a05023e212844514aa2d4c0148b590efe075425085251186495c596807b1b662d2413d808e8aef111452a8b2d084a2d4c0148b590efe12940ea85251186495c03d831f28ae598a29dc8c3034e4e6a28fcb151266270a014c02916ae2cb418f842516a61e1429d81d50a4a2304483851f16aa16ac36d8755220d147e2128b5300522d5c3c2853b03aa14944619257165a0c7c2228a5500f6515c9f240298a762cb42128b53005225d43c785570cfe53bc5a381f102760c1c351857710820b6c102851f0b7e0a645aa800f0f1201c49f2451f80521e3c29d8b2d0cfe2d1c183813b0d1e10945a98ea109aa147c46087e3139a525a28fc53b084a2d4c0ea851e8aef04ec0ea87e502b114ee2128b53005225d425284a116ae2d3c3c785570d621266a7781f088fb0c641c24425884a110c52a4425888203a4142844308fa4dcc212447d88fa2cb413d8b55093209e452a449983ce074403d80cd01ee1f3c3eb888311e64e745a583e116a21e4c5ac877d0bd652aa212c44116a90b0630589a6811f49445a14029884a2d541608a9f011e10d45a6860508862d2c52a81d1019a00a45ac924116920c74b5b80f5adb221643eb888b2a9603d2014ca9f011e10d45a68b4b058210945aa87830c0a17ac31888f311ea00a442d8b512d6e1262212ca9f0882023a160c97516ae0a8c5aa842516aa2d5c54f808f0886295421a8b4d03a2595433a876d05820bdc302975316962d642f587272db22d4424cd6cd1691109654f808f084a11f621a8b4c884b2a7c596808f0886295403d81d10b46181406692c50f9e1f5c44188f3084a18bc1ed83d5017e2d2c2028498811f2d4c23e859b16aa2d5c0ea853b14aa023c2bb8b4e8b3711f45ab8975054511f65a9853b14aa11f42cd453b83aa111429d8b5516ae2cb425285d108722d322e8c789271a397a047c4a1011d166e54f81d1169a18845a1861516aa1e0cac193eb165911f60ec859b258a11f454f459ba4ae230cac18a9e8a7711145aa878903aa18143b6859b169e1284b2088c311de18cc2d197530a75166e2228b550aef2d2c3c486050eda25c45ac97531016168c5a886332706272a29dcb59027f25c45a5408f83aa1e24302897712e652dc9f388bd1186232496b888324ae23bc319855f0a76023c5a18621169a37dca348d33297201dc206808d2b461f1c059408f8abe075428583710196246c97f97f701ee014c2c485c90072022c2d888d524c21e8c047946d027e1fca29dc8c324ae01ec9f592c5168618845a6447d80f62cb21c6c071001d0d2652a84e30efe076429188c311de)) (q (ReplayFast.packedGroup 6 0xc2457b4085808e042404294ef13c2011c084808500c632e472a933108e64924829847500e20a9c13294ed03c2175c1258d3505da0a1a0f0d053054e09941458437249209540f0816f059e0bb41a6846d0eca127432489b515e62812167c1e104ca492401382cb249637b41cc86b71bea15e408385c30c210996a01826504a90a9e1538b8300661d7c26942a793ba0a2a143d05301224c3412a8433124a177c132828b15e6377461e8a71189a1e0462c4265ae160e8c0998ce484a714848ba916f0e3e45ca128d17b22fe11948c24207a74a37a204dc09b04e628b414c41f19a3a34da091c123058e180a0e3c80d1c51048e06b80db03e204240528123138e257400740a5814a035c06d81f1020a111403584b30bfa17549c98ae1075a1114084806b0bfa1754ae080270b6a1e542fa810b01fa071c48f80d58662003a052c0d70bea036c1828027020a111421c880b00d653dcae08207075a2cec22e80d50936029467d4207821211dc1ee849102161b4a0f8ce7f115d03ae59b90cc81af035c06dc60329de1a1a06bc60301ae1ccc39c83d30a0a13e406d9655162a11c44ec40dba9de1ccc39c83d3088a036c4178e910bfa0ccc23e81e304f24b8464540db85ca037c13c833081af042422280d701b6263c2eb8c1507b9036e22284b3004e036c60a858f29de3bec3428e8d07dd036e06b810908e20f7206bc60301ae333c282873901b61ccc467802709f213fc26a85e5021211142598e8d087201acae085fd03e209e4190832714660f1c0a782651b32081c075808f1bde2ee40e7825283e3111403595c11415036e222837327d21a1206bc739088a561474680d703c615da06bc7330e725614467844504a2035c06d80d9079259fc44a81f084a356142228e8d0e7214142cd8576841f17041a241ad8baa285a0b9cc1b182e0a9c60940eb82e64c4206fc7650eba0f4c65740b18eba0b841ba40af87c24e749668e5e81131d3404b82df163d01fe3cd8325301d014e98490991615007e17b800e8017002c86d9065003e088c1128f6307b6458a00fd06500a6452c021801f22ca15aca1180ae80a7014c1e5914e80a702bc3ff92810016436c235915b0ee6455200fc0af100e1f0400590db20ca007c1eb8f630076014c04480e900fd02261eb8f6300d23f548328e391c6a0f2c1ea914f22c602241e640698c92563c2ff804b087e55dc31c93a501bd007e324800b003e3f54082958f0bfe01a49d28449047e08cc143401fa296007c07480ea803f02c48b183db1ec602bc40387c1003e0f3c8a740eb8016436c8a580eb22264194058916307b63d8c029820f04b2553a058c0af10021e9c40388670016436c49080b081d7029c057880710ce1ffc930800b21b655ec8b180eb225e144c7b18e0529b62de412c915281d70bdc07582cf172903ae17b82b0815f02bc8b1906507aa098c8a540c3997249c2058cf630a261ae489740afa0ca098c47097f5229501a6bc280bf28f217fa00fc0552f25002e0059163003e0f6c7b1401f80d238dc0f9826f0016458c2ca80b1003e45942f9826d015e3f5407581050186025471b84ec81d7002c3269162818738dc5099805038d007e3228573003e2392058c00f01863f54005916320ca02c4158916507b2452c3398bb28187002c8b1806904ce444c12c9065071a3d8c1ea914b016245946ff807d2eca2082058c00b22c64df408485950c8a2394145881d06a102be005916300d2099c889825920ca01f497a82af0161002e005906501863d8c11882cf04a1002e057906501863d8c03482672226096447087ff24f24a04488800b229e0f34b0e82192b5a0744a17400ba0ca030c7b1806904ce444c12c88e10ffe49e44889151015e3f5404c826d1c6e167caa880eb22ca1724122800b041203a427640eb813254e2057d06501863d8c118803b0aca01a4133911304de096471b8e391c6a1b1c78487ff100e200493c87cb0f4e1b1412291650a6216c42d786c10c4a02242ff914f0f720b943ea913b22be061405780e90179030e034826722260964061944501d63f52061d1650a260ac48b28513059e44bc2d1915b0de6030a075d065007e03aa076c8191bfd03ae83285651bfe01f4410886725260f5c8a5408991c21ffc9408231007615940f583910b0e0154b0e8849043256b4a7c80ed01d61e0c30586a5094604f404488f311a252ac2e2807d0ffa1bec5754089913a06b40448488879b159411884ab11c108662b2823100aa1eb2034d5e31ec601a48b190652b92453c470961d100203a43d3806922c6419411885652b92453c510828481871b4460d406980d23f5432683e280d34f0403483e71ec6165410c8e37018602c403e91650c8a23947468e2681874f0403485950432030c8b288e50646389a061d5c9229e0f9c7b185950432030c19094ec818741941579367100e1f0401d912f045a030a058d06500761b6c8b283cd2b9202c48a7912f045a5d2440387c101850f3683286db22ca1b1441088671c121b62058c96f20ca1b6c8b2803b01d217cc832856b014e38dc36380b10f8a49e436293c129da01940f183cd038e064c2cd46c584b2099c36246c7811a022c36391508db7419471b86450db608b4746912e8db74194b6086d987aa452a061c0c322b51b1e4f491128d8b37fc88946b99dda456a1e6cfd52276) (q (ReplayFast.packedGroup 6 0x104c1ed8f031e925d2411295e31bf5043e2c385110a1e089402d81ff021e0ef21f4c3e907ae3a6a1f4c3e92f7a3b3a080c1012f650fa6288850d0b8e10141f4928310be38223d4c7a917b247f2318c63123f51f1e17b8a2715e61accbbe47c59e163cb42098f368f8313ec6f047bd8e3e16123dad069082641da2f7c40f0bdd075e0eb97668f4f1e9c0f847ad88965b4223fc4990e121d02176c7ad08fd07c669b81f105d91ec63da8221045e442a3d6c7b1044208bc7e547a78f5a1e9c3d884130f6b431411490448f633eec1148fa68f5b255c209847e8f4f08841178fcb0826442a2aecacd18ae15745384543a9de150a0f1d4ef03c513b6a7784ec8b6b53bc2da4089a9de02221a3d4ef068d1e4ea7789d6884b53bc2124053a9de014a338d4ef0ce111e6a7784788ef353bc5e7420fa9de083a1a0d4ef06810ee6a7783b88eef53bc5844775a9de2c0213ad4ef04e91226a7784888ee353bc5f2476ba9de274a22dd4ef08b51d8ea778f96804b53bc0124761a9de3b622ecd4ef0bb11d66a778eb88ea753bc74c474da9de290a3a0d4ef1dc11ccea778b0a8e2353bc79e46fba9de39b2377d4ef14811b86a778b188dbf53bc50c46dba9de284a36cd4ef13bd019ea7780668d2b53bc34a463ba9de18ea369d4ef105d1b1ea7787788cdb53bc3a64663a9de19b22edd4ef0cc51646a7785908a3353bc28c4517a9de145a25ed4ef240512d6a7784b4853353bc14c4201a9de0802004d4ef00110d0e0849364865709ecae442a7a8de1164b9941f587ae003a08fc21529d903d60eb860b019a03d44a140b1a9de0a9a01ac11f0162047c2ed826b2a7a00d2058d4ef0dd60b1c14c89d30e1653bc163811b016208f44e98a090685047e163811b0162026c08f82c70d8e0e24195411fa9de0b7c5e789d726a209a408f864b1df5026e1c38332806b53bc37582c703ea53b404d8325070e00d465584bd05091b1e927823d0c7e06f2311c6230e891b1695384488d731ac4a3746b7867e2e32354c2b7253d1a8e4958bda8d0f012cbd946738ad21014aa989108c5b19ac49c460180d6154a2ebc5d70c0117e62ea82ce8beb53b4014828489bf0c5cad4427389be24c208ec11d1cce41c205dd4ef009602ea08fd4ef04e6047a0fec61703f9177e0ef83288b8b50e46be45c1900e219c49145b581c20e1c47e45b188524b1a2d7c49f2e8916b6206929c8b37104c2784577800611222b3c56711c513c6390856709e1154e2ea95bc8a6b159c340935312450fae2dc890d2619030e07f80c283c70b8c58c41218d1e1c1a069c3c507b900a608280fd0052180c1c4803480a30c7ca4f40298872110c13c84450aa60514028971d0642048463d8ba918fe301456c8c63185607543c4802901a64e84724412180a25c7419084430872154c0a28279088a0fac090853503c62e942bb853b89ca023a0f1c7830b56078c014c4e5026600a229acba7180631e45878c28824309e421c80512e3a0c841f58443088a14d45d38c790f0a048229ac27908720144b8e832107d6154c2218c6d0f0604842d581e39802309c0f192be87d711145588ad7159e2b0c5638e5f03c7078c4754051826601421b9c1d51749078e96b883924fd0486ac188c311de230448384a5063e11146218ce92c661d5429d8c2880a311142ff84430872154c0a28105021209e41b9808f0a6a003c17b83890642166c0e4812128020a44a5283eb094a310c1ea8ce91ffa331c35187b300a104860f181211802317c63e8c2718f62e94069877b282d078e2228c7f1bde078c5d34121957e25ac25281208b3714d42228ad515ae2b3c25981cf2ba9078e22281e318f2317c613860b11d9078e22281e287d71114a0094a52b06310c45e84c719d2220c1ef86a717f1078e549896b0d4e30a201ac1e30b3600d404183ea8b1f042400f4577829e5c2a2a9c32707dd00d628080348a8702d40c887ed142514ee3c189688a43111406b85fe8a270a4c65644ed8ab62094417874289a723a485944c7898e101420684d30a264002269c4c7080a144c269920708e613b2269c4c7080a144c27684d32c72119c8fa86551f1600ecab691b28a2711c4276c4c70812134c20292010ad611d491e83d71f42264c97c82c30e42201447496fd08d648c2269c4c7081242fc263840508e2425a263c4c7202a105491385e508e2204a263c4c723da103c2a99226898f42a4235921b08e2489c23a922d098e0f5c7ca44c78076471c94a94f12f9912ce222948c847b08f451e42e18ad60b8206bc73b01ad040ea77810280bb53bc02e44ab8ee2326a249d4ef106911762a5845c841753bc4f0414183720502058c76d016101960328492824b049428d820a81df073c07740a18142131a24ed3bd093711141a6437786ee3b92248c1d90d51122602486de82d7009c0b5445f804e2e4222ec54308bd0a060138280887f1c2c28288ae886701845f543e7807e16b21f1c36f0ef61a9c3ac43d98a7652121ccc07b28ae52121a8c08f19da29721a6c06b2b810d16a778e8c839b074c1af973503990c2634985bd0de50bb6430909685c31034046974913f2171c206846109c22baa167c06b0bf90a9e14c800e850f0114bd940698c9217fc082958f00d2099611f862c8497023c2fc8b7f259107860f08ac1178e0c2c5fa41e183c2331459541e1863e) (ReplayFast.packedGroup 6 0x412c6c684291a110ef61de928110be21c444980810a1a143c2368d9108a2114c2978005074d0ef62fc81671aea578c69c433d88da0202143c473010107fe32f81132ad1020614383d707aa12740ff833d0812020477f8dd12f4a225c40492f91ce1020614383d507ae0cf420481ff0caa143428784c9077a020475343bd88960ef2264c3cb050d10260ff8655050e12746b28d5d1ad21b24bd2888f11ee11c47198d60867b0a1c19e928108d60a1c1eb83d50a1e356c76d94f907963a8a19ec28707ae12740ff87ff067a356c76f8dc525f239a219ec46b050f0a1c3ab8601093a07fc19e803d0e9e146426497b71d96100c20445198c020cf4143803d0e9e1d5c024849d1df2173c275d7b31d8510260ff856d2526219445b849d0a1a142c26484eb0e4639d219ec33d1b0a07fc24e8e970c023a3c38f87570a1a142c204957309dd10260ff849d1d2e0a1c45c88090fd10a1e3ab8601067a12740ff85191b0a3a5c7478d4f08120a1c7404409881222ca28cc7c90eae009c300849d0d063be46b08dcd0086173c76180990a8a06440ca812b0a311a0e34187d5008637223eac49d03fe13247774683893a07fc3ea8d691bae010c34183db1dfd1f560ff856d081e1f9445b886507411f26300833d0e9e010c6b847578f92041419e87568f93180419e87c90fa91fa6bdc8db8899315b426447c9807a1f223f2c40f2f451f560828d848f9304143a7c1ff0ada0cf424e8da11b36132620784c92f451b3604c80970fa9180623381ff093a180474b8e870caa5e9444788f71cba42cc6dc46018d9a18040ff874f0092066423393951aae3aec01e97a88e9f07fc24e874f007a173cbd497ba8e9f12746b485cf008634f2366d6390c030cf43008d848b9f173c43b961e8c030cf4bd8833d03fe112c36645f98a22143cb1043bd8a22143c1de88710bf21fb475745f98a1e142c364950f094e5e8475143bd8a1e142c44988a32f4a129c3648eda867b0cf424e81ff077a3bbc74b83cb07aa0f5c7598eff1ad2543c2b086c925022354ad182311bad0ef619e81ff0a22143c1de84bf0bf20f541eb8eaf1aca01541db887111260f54bd28edb08c60fa420a8ef48bf312fc288850f1cfa3a4c1ed8d4f00aa0edc43a8809007236e494a8e5c897f0f2c1e78e92877b17e41e581ff067a0ef436485110a1a143c28584a7113e4a0c44783ed2f4a3a04743842907d2105474784bf18b917e60ff833d077a1b24287850b0bf239f4253889f111e5e94751846307d2105475545f9877a1b24287850b0fc90ef674583cb07ae3a9c6ae950f10ea20244708dc8867b12740ff8041067a17e43418eef1d4e1d3c1de45f9867a17e4020849d03fe37e442f928107d2104c77f8eb307b6059c6b443e98a1e142c300843507d2116467c46018a22143428797c519e10cf62fc81ff0ada0cf4020849d0a2214341e78df90f92219477f8ec7116e104cbd184290c023bd23e4c1ff0ada0cf4020849d0a2214346fc868310ca3bbc75f88b708265e8c2148ee70c0312fc67945f983fe0104bd4849d1dbe0ef442f92810a123a8c1e78edb0d063b4a284d50f02ce3b6c1ed8d5a893b07fc300849d0f9215b428486cd00820cf425797a90bf23aea366c5110a1e3644bd497a5000200f44488d3910da0f441db8d888a1307fc300849d0a1219243f4823f1afe143c285806b069a365c2fe8d790d9a17542538d8d113e4a0cbe047e98a22143428587e88a1314243f9c4af0bf11fa622184391a1e116452d450983fe12743e4856d067a01047328df910d2202412f8dc0893b15ec30081ff07960f5424e85530fd112761ea83cb0af61444286850f0a1612747538d891d5e023436484a7113e228494188f92f820fc470385392b861c64284449d87ae1444287849d2a1e1fb61db80551ac91276438886f114621ecbe087ed2b8a127470947ed893a38323f4c50f0a163b1c74f8ebf0d921f96500950e8f931444287806b0f920f6c1e78d4f1cfa01541db886f10f6190cae092b90fab380cbe08e808f933a2c0ff85111d261b243e48443086a08fc3798c628f93142c3e4823f0de631ea3e4c5110a16111421c85ff14b62e1c6894757821234e2341c50f0a161a0a21dc5110a1a142c62e843b18e10aa6154948a8e9f4a84a8746838d0637e2300c1050c01081e286850b040d18063248601014e1794ac781ab8bfe1d5c28681a103561d3c28593a52cb6349497e8a948c031924a8f85ff017e0d54145449d8c920d320ffc1ff1e0e12743008ece893b07fc783849d1e060f6c1e785730c8635b475b816710de21ecae097c11c3112763e48da5093a35b41e897e51d6e3864a8788792f8112766ed849d1c325f04a18887e893b1f246d281ff1e0e012424e47c99bb61f2474d83d707960f546b68eb71e065914a8747c98ae20cf2257c5110a16110421b8c5e87d314342858c7083ff07fc6ed43bd8ad2567a0ffc3bd07d23a6c0ff8da508261f2475b84af02cd1f260ff8da507d23a6c1de820d04620f3c78141ff87d23a6cb8381fe82cf144428781668b9f1014bce41ff8f923c0c1f48e9b077a00ec2b5850d020a19340ff8ec9044608b41578dfb1cb249d470c8e79056e173c0058ecf0a8a0b7418047c991c20ef21f4c3e907aa3c0a1f4c3bd0a2223843ff92812b5a0f2c75b43bd9ada0fa46d283d71d36))))) (q (q (q (ReplayFast.packedGroup 6 0x4c042ad83c9029a0d2cae483b50bda18d46598a4910764f8c38b43b59e8e2a3a1a5c1bf2aa21f9a19ec44509250c46320849885e71d342d842db922642ea0f4c1e90db1020653e8a6d010229e2169c76f14b2327c54d42c98e1e57aa155c70b069609ac24c415d8f0a01ec252831f02b90a9e22a8284852f4a24735429582120f7408580fd0872019c3fa867a84cb2ab455183111541086e1e9821a84bb141412e879109fa34d208fc11f05e50976282828b0cce077c3ca838b2fce0b2409582aa840f4964a5b41b58e5e1cd407d863b0af21b4c2fe40fb8c9211d413280fb0e76126c2369249040e192434793a5036a097414a83c7092d0a5623a81b50e7619d48088c5718aa313c6298acd0f06075495e869d121103ee3248661004e1cec34781950322012414a80fb0db6150c23c954d0d7d0a5623a864904c90256342809529d909760138aa6840f1a742bc868f0c9257043b6873b04ba0a2c34281dd0666003c103843284bb1a3c39a93a503be0e2c19786bd101908b6033881a840f03fc00741ff8652085434241ab97ce2bfc25084a519cd001600283e28343001412e4167800a1fda0a9c0050fb5043e0028918821b001446940cf800a233204ac3b9066102063c28a47094a0754a6586a7061604ec3c284a50fc620f4483949705b65fb452e406d8f5218c202bc765088a55dc651866b2f0a01244f740118aea176c2ad4005800a0f3c02b806d00223bac2588dc880db00446ae83d1000b00440028ea68023004402bc10f014e020428681a100ae026404a809700da066405a833d099a11d43668e811c0621fc411843b18a2081c53b8c7718e610f4488406d821e025c04c808108da2edc23a82af05963a1c7408e031c42033c72e40578102043423a808108da054c74382af05960b347108e4100ae043c02481130cbe07fc44b8831052e0b4cab0806d1bcd054e589810e821b015c08780270911015e002822d01010046040846d021e041402b81ab052a054c0b380050a1e142ca7a885f10ca4a0c44788a3116e129c3608011079e3a8a008c0050a221434287845308a2004408685390ca20fc415383cf1c890a9e08780490102143428582cd08e65a149b1817f0e3213bc275405783560a540a9816700ae043c02480810a2214342878edb1ca60b3423994f50282217c941888f08a611440ff8011021a14e4717968507e234d457892bb1d8d0a5602b8005052a0a9c1e88eae854f0f6c14ac057000a35941e78d528357059c287850b2c0a53d20b3c057000a37441e78dbc80af015c087808102ce0b3407f808525d5059e02b810f00920174ad2810e80af02040b38d5b1a7a53d442f888f03fe015c6a341678ac6143c285803d074e217c432888f114612a40a984b1010214342878dc51b62114c0ff810d1b5a34d414a8700800b059c0028081035611b476d41ab8356543c940885f000a0cf4a7a8dc4835710240408005054d059e19e81ab000a3b7c322840b02cd06ae2048005010206ac153c46d1d0d06ae00285690356103c1d0885f25020fa428441ab800a0204239846d1dad059e0878105014e3b7cac7864903550016153889110da001404084752a1e059c74942a7800a07fc04084751c42015e92582951a690016288850d0a1e015c2298451000a0a9a02bc5110a1e2244449886d10ca0ed41db852b00ad0a9e006852f2aae0eda143c9fd18a5043e1de82a7050e0204287850b08e611b408784cb099a1d940db946f19f10ef61538287010214342858473021e33fa153c435050e0204239810f0a22143c153829319e10a9e143808108e6043c288850d19e5043e08783bd080e10447614287850e1fcc15380810a1a142c236849d095a12bc2148495092e1d940db84cf19fd12be14387f3054e0204236849d095a14442858cf4895b144428684ad085233cc149c9790eba0a4a256c495197a125a24ec5110a1e127421a8cf0893b143c2858cf8881706d404042a7821e0ef420984111df10a5604085110a1a143c285847308da53248258d15086a3422149c75b054d043e04083bd021e11d41e884bf1d16353c2058293010211d41e88d4f0a3212fa149c08108ea36e404084750ffe4a0c24e8e81085212b444792792a2a380c26482932a023a5c2bc84af0f850a4e04083351a6a388414a82932ad2119474344c9810211d43ff9283093a3a04a8a8e03097e0f446a78565100600e474784c91d2e10541ae8e5c899310a404085792a7212bca8394f708da4d3a256c5111821102e040850f0a160abc1668e411b721b440a98583114e12b2087c081021e08b623a8e7c821f0204204810f0aea059c43a8809045a3a5c20586431d021754a8387bf0e5e1cd401385910cca5f1c5e1842b0dbd059e0b384c8845b102411684c987b6353a116c409010219346dc856b1e1208b41118e411bce1654961410f88123a4ca8788751012132474b810f1a9e14664708db889931024749950f10e222dc20584c91d01102e040886f10f6102a264c6490baa02042bc850d0a16541c3df87191d1e39740c284ee821f3a4c2af8db9007e043caf18de6893b0204205c5112f365f041f6840b1c063a5c2eb8e8e881311d404043bd81020ef423a8d84877b0ef46c48287067a364404085110a1a143c6b894f510be4a0c447958d08a2114c6bd8539002234d492583f12992) (ReplayFast.packedGroup 6 0x51d40d289e682e7059c0478ba5039e11145d384f904fa2eaa0b3c08f174a073c26a8ba30a0e059c52e8445174e2e744e588c910b600a45cd8d43275a0bdc1868c951a9a2e6435996a082cf03a4283808f174605945d281cf09aa2e741a881910e921d443c687850f122e6c5d48ba70d1e059c48788b10fe232720b3c16507c22e7c30a8341172e05cc0b3813b156105ce065817283232e945d1816509aa4a5a0b9c27b1725053e35986970646531205ac44b1c35024e7e08fd3044a3ea2044c14f0665019e50385b880930414bda81950cda01242f980b5012e066432684ef089a1122024c0b5032a19b404b802703320124a608139089212244d483c12aa213ba024c195032203fc024806707ba11d4276813308d60224197904b16ba05ca024c4ed016a065404b8093004601242248133065e0ddc277c2330be913b60cc844c860300d418042278c92089a275c49f292a4cdc2d744cfa47e293402244ab8f2218b2138c4ff04e2344200bc78f002d116e255845a878f10341e3432d8a8e0cb2155c795055513362b5929083c706dc0f141bf836206fa090c02702410ffe3a683fe869b1a3c1a641f78c6e07da179c1b905e511762ac845c828301240a044cb804e1682264c027165112fe3ca89f68113065404440ddaa7603720d0c6290341116e762845a88f31ec44ab41cd861e07321a0c9810a3d06fe0df847885e706bc1a042a385e612fc11782a2897f346c86344b180f229f2257c07914d5068e38484f91315061e3bf96ce82b3230445f87e325a205640d18186895b4a9c04744a98d62202a253c78f156d1276359869717b912565b08bb489272ab41878b74891f0b8c33d40178d1a005a12ec88d24964c62008c63f002100e612e8e471e5a00e47d74489acaa186430e895a88fb185c30986151c865aba230c6b312510ee632482710891092663c8c7f049230621a3c8f104ce53b4af18d8105c60b9416e8389070e1e4c1a38886876b297c50e86be871b19243d341c7808655fa0d9c47d266501b640783b5050a06cc05e85790bfa175403687468367258498b81b30ae60ee40e3838c87734c5c0d98573050a18842a98cd4876b00a4224438d93060a120e3c029050a1e541da85410ba60e341dc87b92482071a1dac5fd0af608fc1c6c80f08910b162368f7a84c7361c7418f64820f23649bc94f480f302b404740698c5e1f645454045871a3dac1eb8069233201e48be838d1ed6098c838804302120a1412c82672236041c02297b30ce6462a083c069071a3dac131810900f20a14133911b04b246648be90710ae2010c7ed848f2aa637fa034c263071a3dac083807922fa41c40848553076a01a4142918b22363f6c12c89111042219c78040798c920e347b5826300c21934327805300f20114222843708820b1203cc263071a3dac030864d0c9e014c8cc84450c4a45f48388043086e110416280792f6644648c5840529310b161c6848f0589098e131838d1be1098e838838d1ed60f6c4a98489233245f4131880710ce11844918fda88c341c41c68f6b02120f6c4a9917d04c6201c43380430912466402297b308c112261c68f6b07ae01a424987d107b61222249c649080d123e1c68f6b07ae59d2244d07112a6334a230d61f2315115e32481ac88a70abc197445188e634aa226cd2b10b910ee920885c852713d41494409a60216421a6c78f067103fe07f8694838f17f422485d50e8d06b61e581ad04e22dbc0e381f5142e174c2ff863900520be66ec8332838f0f541eb83cb0bfe07d45a28a170ba655341a68639080e09c401488af0d3a04cc182868505f211acbe480e90496071a203c5210aaa101c20484338de6102e1ed800e881311c411f4271888628943248c8c837706ec1388330880f155405e4025804a08721f4c3cf09290f8e06580f7270250221e4cd6325210f1e2b5846085af4a4416b8dfe8097012c3d243b5893632e4adf43abafd649f4ad142ef8cae010c4e2425d808200f40218f0a849b318c567831d187d047eabe8ac1063a2f4a02bc24d0c9a0bdc02b868f049a1114013970b0bee047a126c2f72e16180c145411f8a0a1e3c39e848f004e24cc14540578a0a0ed4126802707560bdcb8580fb29da0a2c3c8861709321c1402b874504ba1a6c177821509d9015e07d87910c2e1264b8581bb023e085402b924881f7503c07d8304877b1cc439b8498849b14141269755076b0bdcb858df4849b0bdc1d581b50a0a5c2c18280b702db0064011824d125102de0ee812b004e02dc0b643ab85ee5c2c0998aee8697314c2738c58867b4b5cbc5432d8a7e150422642f3ae7e4692151c229208d07de3af876d0da6305209cc64d0b4a04e415180c303ed0a8e21b86490f2e111437986ed0aee012c50f83ab2f66089a116c4770cc62b8204ccba9174a2ac4252815680db0f44007406787a2003c222844107960f3c1e88139047e08b40cc81950322019c00182cd10fa025c04c866d01125b1423682a304f6078c19786f7101a01b46cc8b9c85470cb48258c87101a01b2116c4450d120b340014139888a012421b81392a3a55c440d84572efa0b3409b4139888210dc1e783d10f2e009c0ca8191045a0bcc22b977d0546066402482cd0f2e06540c88067067a11b457281bf0d2604e417b868f045a111401380a70932176c9de820f2d8a)) (q (ReplayFast.packedGroup 6 0x1284bc440d181a2062ea618c78816b023c00e8c6b15ae04f425180b518f24e94640877b0316311c18e85c48317023c05a888518f102d600e8c6b18aa2b5c09e818b1902015c05a8197188d02d60c58c8100ae315456b801d18d65dd46a1885509ae226c63980b52965065e4c28c7309ae25f20c5cad7003a31ac62a813d09c6062c614830b12f9062e56b8c550316232442d9775188e007463584a30f0a230448384df1832226cb2183af117a22a427181d5027a17342f38c370ebe0db40cb8c73108e4f140b48c6107be0fd40a94197803a31ac56b84a30f0a31540c588c1120e137c60c88c910b65dd462385e70eb6226ca59844b0f81058e18f8ba682b32b5c00e8c6b09420112060c049280502c6623801d18d62b5c250932704c2350a02cc215174d007656b80b114f6007463f805918f20754ac188c324ae2e9c18f8398816302c40148c468163016400e81c318fd007606083db01822e9c0ac8a7b00f6007402c8c7901625e0c60c86c1001e1ba41ea8cbf079e16a435a8c8115ce24d44bd829f05de3e120acc05918f2030401480b181622e9c2db85bd004e311c18c8d4309aa0a2c084800f18aa0d1437484e3141e3202058c75b0ebe1e6c24080b081831ac406086ed02b211b4bef41598d62030437689ad05ee5d4c640805918f2007401383d1078a0efc37d80d1188e38545d387b900525354b8640d1939e3152060c6b12ea6320402c8c79003a1d6c3cd8de3188e31cc26c8d4305ee0c3c5c08c1880b30074442801d188e074ca618c7f063a560442c884f11164e94640829318e61bf4953875d086a110c6308a7b18aa0f8406684dd096e108c2258524803b023c0e480c1190200746238b8500b230a4181851d18f2068c7128859109e0344270872d276e103462a405981823204047801d188e389442c884f029a016463f86b902c501660608c81011e00746238e2510b2231402c831d18f20a4c825885318e500760cb82f7011e0304640815918320d9400e8d2b0886135453d80f118a9068e1498c72832f203c00e4163a0961eb46394159803a203c00e80c11902023c1908c2906de04ec1498c730886315453d8147939210d4630401d818232040478c790efe00740a38c7f1bde016446087e3107a241c0ac832102c505660608c8118f2023c00e814718fe016445e88451182241c41e87e31bde1dfc0ac81639852528c35394e52fda2e9a0acc2712181051e35886970f360c9c378401d98f2023c0608c81183252c463f814702b204dc00e8a7b25a631520acc9d1001d03060478159183203043c7869102c6311c19389ae82c73064348878f06f6058c63c84a9135e31cc17b85e282c7079414540c1818210ec63c40c198fe065c0ac8c19011e03046149583117a2324454885b2eea311c2e681a3186e31cc0b1870309b612ec225904a818312940e4880b18e6030411d41978d6231fc0cb8c470876070e4c38c78832f1af461486b10eca056460c808f032e490463c419798fe0724252898b09aa065a0acc27d00520a6c13e879508760abc04781c306b230dc38581f702b21af4124415994f60a6c21d8c7904fa1e5404781c306b230dc38581f71bde31fc0e4880b18e6136c11d81bb02b107de358868f14525d4c0fb849885370c4c5d341c394f631e4157829b18e6070c5888be90fd61ac4a6387e3064a2e9c3958c28853712a422c904b049109f621d8c79011e311c18782b51a86136c63984a92a5a31fa138c28d053638c461b4261988e0ad460c8a03170a09c40db8ad7063a0c0c63f8261185109c6b258c2906062b5a078cba715ae01ec078421586262b5a0ddc07918a905b62578c0e829f301c5544149a802315a07ac31b0b56120c1c287550da9031626a814f01ea0314b858421274a2e8c26b8ba4823f53b40a482130d0a1094ba08cf6818b053c07a94ed023e03640ee844504b2031426a80fb016e0e6c00c802302da06641098685161a126cbaa8778833304cc194416d823e041426a811f029e02dc07a80fb02da0774099930f28ca0ba208fc14f01ea53b426a828b0f22185c0cc80fb02664924335876b023e0ca4174411f823e0bd20ccd57729da0a2c30b80fb09563ecc196411f896a185c12c80c505e208540dd862281eb135408f8d2b01e905de18b8ba8823f047c07ac27d01e9047e0bb828b0f3a053a07ac177029e1354533819929862ea46958bd3023e03d43ce8bf281eb03d41384421809225021e0c0ff001d06660bb84d5029e1eec0cc817103be0d064a080ff065b0124007419994ce2fc45e9937317e60cb4099819915822fc45eb84a528922ea41948502865b2b045e982f7063a1934187853d175212745df419983b210820bbc14f08861eec1a0899f17e22b04014819917a60f04a968bd7175211646f181770eb60cb44a743c1833232c21a0c44304fb138c5d24199826627020a7c1990c8e110c0cc864709aa09f4695814e84fb066432384d509d2299c0568d2b265e09f20a7cb35153a0f041a0830f06062cbc0a78b308683294c2208341167d0f065298ba90782110459f43c1863a0d0607a8435167109f65e98a67086a2f8c9e4844117e509c621a8be2833314ec21d8ba4832b155c1384191871203820b9c7130161059e0b38ba509aa05cc5cd935d09f24cba0b9c16709f2023c5d28bab0efe05cc52e8b9d06a2) (q (ReplayFast.packedGroup 6 0xf5423a805908860034733802902ad003623a83d502120f2c074800d1f3648e490a80550add00360f5802508ea0f5408483cb00b202244f986c1088611140068f911f3e161c365804501f60074014810506620ccc6508f1d05a217a478482c70ffe0054334400d82120f5401283cb08ea016404486c1088603a401d81a32dea02e4b799219220600343658045005204141988ca120120b4416e928f00f9068e1e5847500b21b0407d80450d960c5c10c921881f70abc04ac0290665022636080e9246e3e7426790bb195208c4157808880b30f2c01283d50212016491b8f9d242e212485d4059834600a423a83d5004a10e402c844319de1114014844302ae39842a685f504b2007473f965502160414022810901d217ac4df878f05f25ddc04a845b055e013c26180fb0762082448941a3805211d41ea805908862e2202cc10905ee1ca402c419f80520cc20ccd3d512da393a0cbcc35032b131caf6418b83a60b02089c113038901962cf806482bf11c43a24097812e057a0c0c56b040505ce0ed84b282bf09fca768a2d071212620a8c2dd070e0e240cf40878b860dac2ea834902a204f432485ff010e5d0c062970b06a23f720a8c0250b8504f608485c30772170c1b585d5086e0b3a077d4eb053e0a3a03fd71912a100e6205813d064e040c09e80f100fe00a432683db0dc60c9c03582f708ce0f543cd85f501de4a9c27a8bb70ec200e4146823d28ca062c310815f07d2023c0a88a9114e230846278c4d2f1a06020a8c09105b2163208ac07b1739024611b8b9480732edc01c8115004e05cc0488280822b13d403583530a36135436082f7011e04545ca8a6b18122b1460e8c0b027601ec413411580d6298c17b8a3b15ce0b64b018c591842314408a8c3081df193409e80f100fe17d40148387064e01ac3cd802701de0c04bac94d5032613ec4a281fd023e19c422f84090b7a145413b40ef8c9a04f4078807f0bea00a41ea83db00721b8c193806b05ee119c26a879b0b4627ac5db978f02a2007404780ef032e0654146823d28ca062c302862102be433c1f48c6914f2309c0c08c5e832f03bc5358c09158a305c09d807b2912265a0cac6c1004e28ec0ca85a9079e5f7c0cb82eb050209ac0b94197843e088c83e908113aa41520cac93512f63d6c1c18f8482a3059c09ec64d02a20c9c07883d52d86063c041832508ee49ec695806b0e8a0f6c371879b004e168c2de84490b6e0f3c0ca892516661d1c09e8197115a187c22e894f12160a620cbcc93190a329c5408bb5250a329209ec5df027906563a6842b0e21063e024968482a316f4326879b071606bc1f7880f01e20f5401389af13462df4378815108ee08b42c886ad05920fcc224418b8236549c1ba866f01220d3a0b1c5e10fcd056656f8265062e124a0a3c7b51f5504f6098806e826b2034239846d2492125a095c023003657c2091cacd092a0c4c1838c92823f039466a40f187b603c207dcf311f3a5ca478e40f1801e004632680f100221e5492086e90aea4ccc1e780290ee2112438582a680231ba4166801081e31ba48ae4011a6b61ba46728ef3004e004206dc77f09c651ca06cc2c70ed5035e2ff81b5017d03460248b1280d719240d6806a812b1a143998094816f01d428940118c96004200ac82d120a195c00a87fc801306e40d78008816b0e1c10740b1956a2e52052c01d298619240ef97d504f604e4222975b086e2e4c5d28a5d172e2ac45d58b9f173a0dc406581d90276061c45e888302a63a540af8e1f174502662528044803300640118213125101ae012823e80b31bcc5d4402f855e0d8a012c6030052036c0178a8900b200940588123026a0414035830508860ecc1578445004e042417b80a5087206dc51a82f5035a4d344a6824b01321e640a2406b9512009406d849b005e01ac05883b3199e111439c80948163129c199406b9512009c222954d00d62092012c4452a9a0164544849b06520cc466780b10e161c2408580250d0902c6544802f01ae3a8202cc02f151200a4a7680d903ba126c22280d7016e04cc07d811f033100be544872f088a1cec1cd86ef00520ccc34e8a88803b2b5c02c80b500b20bdc017817f18aa2b5c00e8c47061e0c0c60c8c290d2e1acca628c7909ca02c200ec02f02fe034453d81bb00b20bdc62a8ad7003a31ac078880f18f103c60bf80bf0942139480f84730865034602c82f7005e05fc62a844318f2139405883ef15ae02d60b18c7e80b3016405a80d1005e05fc01381bb248210d46238c61019a075c3c3819518fd0346017817f088629ec0dd80bf003a31ac56b80d118fe128c62a8c8109d204f46ca901f09ea051c63940d19902034434b8c19088600bc56b8c5514f6063c2288c4681a33204219844314f60a2c62a802f09d20c9c60c836501e102d62218a7a80b331e40178c5509ca00746358ad7094204f49b0402f98aa023c05a8c7f01a2311cbc18c19005e32049d2868f06aa5c2c63c8c73064a135c282843f02560a94456402f8316023c05a8c7f01a2311cbc18c1915ae007463594c318f20754250839711821f8c41e805902b24efc1928ba7185201ec0178a7b04f2300a02cc08f016a31fc0688c472f06016460c418b816a31fc0478c5509c6062a068ce85016a31fc047819701a232020cbc08f15ae007463593a518f2) (ReplayFast.packedGroup 6 0x1ac0218054812b0f5c01d80a7010645c40359087012a015201dcff1001a020c8b8803b020301242a2403b810645c403591db001a04048d983d71f02421c2b5803b009211d434491dd055e0b1c1018471227220148ea88e90f790406041917100d6476c263808322e2003402486892fe2421a07dd08712064752041c01f01060bdc06180fb00a9020e1eb91b3008e192420391d50202421cb608043808e04045d982af1c12218c943885f24f215c426a80c31fe203ec035819101c2476c021812b2be227ac8e8938b01060b5c0319403026a447c3ac825481f7578c6604043a3ba011c26a806b23b6421c20781c70e3e010c43280fb11d2447c2c2913901c25f941638d3105e60e1c0cd410187ae46cc20884031fe204048e340559fe2421c8ed97490ffe200c9409287020a042c88f810907ae0f2c08b8f81237e474420d847500aa0edcad591dd08f614c493791cd08c64752085d74910064a1c10691b308ea4774aaf847123a9042610691b2820b5d244019287100e1f2c3ff92830ad600fc8e384c705c202342e395af2a160fb42d685f12f2a072c0b2860b031252a493140fb852e0ea204acd8100d6476c7c0803b2df611d4235847123a247748e68ecd17761d1438f809501a23fc420a83cb237e11ec67e4095a3ba01ac8ed871f239a19542b582af0d0224044048180806700cc2228cb926ae0254324843707ae03ecb138d3b027903ee2208c8701d3193c1ed8045088226b43084095812a1934320864f006602666fa8143261219fa04ac965006602642208c7b188a1e1c22280711bd610dc04a409992ca00cc22280e914fa20fc04c8a4681d310dc4b280e90066110403880fb2bfe20340228057049a0cdc6fb40fb92ca00cc0388915008a03d407d80fd83b250ac96240fb959631249148c1e81eb318c2528ace81d3111499840b9901a0112050c0610b7e1e5c0294095988a29e44ac8c5e811302b4a12405983c6027c33d402d8982141a014c2211e9900960208e16802f2db4707400d8b1e00a400b8089004a00b42c7800d0886314a006c44300b2005c04a80a11b4600a40448025001a2c4c5db87450dba13e421c83fa814300a404480252eb10256014801701120094016cd4309aa1d12014c0890d1e00b42218029190d00b60ab8675005a005c3c5844315aa31ec0e980f5174900b601680171a8613940478025005a005c6a180e909aa10e40ee92db020a066a016c017011200a402c844300ae1da4abc815911120ad455940178052110c6228029159600a400b80591819005e0148059002e307c17e802d189202541948044812b02240148059094231043588329298d005e22285f50052022404a80170d6612846208ded079e5d4a00bc445003a0754b2088bd1152025435980890f1e00a40128439187e30f430591070b46005c58a847f0e121c2c074812c802f26ac3b3861b002e32da04ac445003a07540148c49094a10e461f85d11735022604480950052016455c40958052016404a892708860224047834b16b5025604a80890052110c6438c5918a633bc5ad861109aa136407d8c50812b042c0828089005201642218de5261e13544ff40898c06009c17b8443005201645a0810b020a111400e8095004a003421c80b90142004416c802900b20ca41e78ded0b7a16dc375801108721acc0128443021211142ec81170e821d4c4638999143612f413a82a105be30ec51d80892869028607e8105004a0034050819481fb00a417b8443020a111400e8025001a04242d180a1087230d405cc0b91735028621c81170052016419484450bea03f4006810908720f740a282950142286c2438162828b11142fa802900b2165c0ff40fb8d6206fca37409580b2025201ec03d074d016602c869d020a03ec02c860300d6009c22184390e0e067c1908173028a00342218109032e08e20b9c439001a110c1e78ded12c503ee02c860300d61d142dd8027199e10e43838117098611fc0cf879500b2333c22280fd0216123c34240e9801a04144fa4059888a007402c81330886111421c94a50052367c5d28c4515aa317c18c976280b304cc0478059175603a40148c4a81d32b6c18c8d4309ca316202cc133011e51ac464885b1c4a00a461e808f28d6232442d8e25039e111400e89710c1610e461f4015853a314a006c059002a0034014815701d210e42218acb188a30fc6e381d52ba903a61ea802508ea003400a802902ae10e437982f71cfe110c084844501723e8c2a680fb0c1603a462640b9973a02e45d54157888a007207dd6d9278e3ffc0e9947f06ad03a6221860b200e273c63240b9818a350c55e818b17c1005623a802502bd00360068443002a4e4400a800d0886518c23a83d5002a11145c38290802b0f2c1ea8109002a02e402c97df01d2041449e841508c63d1a074c3cb01720164bb781b12fbe0f5423a86f3087207cc41b81e30a92041413383ad08b20fe452b40b9801a110c05c880c81ab1aec691867c81730034221808908ea0f5473f80251451005600684430c220f2c00a846b2fbd0226308844502e501660068443101a00560148109073a0352006c475079610e401283d5021203a402c86c10112003440b8e6100520414198833305ba0abc71580b9002a40848ac83b12a06045c8934015888a005205cc445217200562d5801c801b)))) (q (q (ReplayFast.packedGroup 6 0xb12020c04b003e00ec05b880710ce3c54020891c8097041400680bf0096015c04b404b9efa003405f804b1f06016400f803b02921b4404bc0491ec9012e02c800d0c92012c05e405980b2007c04b8001013f0abc06840979e56003402c80490a8a3de40358f830d82025c7ba84750d123e1423882af0ace3dfa04bc4052d81016609c86ce8097003406b401f803e012c1ea8f751e560034aca82af00921a22025c04b003f007c7b2404b80aa3c541ea8f751e5601ac008864d1f063e1420989231766217c15d81bd24f2012c7ad40558c9a00e4041404b858e3bdc19a9501006a3d42012c55f0b9207bc31285a7001a00940258f75050a09645e88391028500963138d4b00aa1974314865b021e20ac32f8f7b1e560894012846b1ee90156328800d0c4a168c7ad8d812df6016414282dd055e09b40c1828a80970e3c6e940258826157c3138923004a246c0764001807600347958d811b065bec2b2822500d63e0c02c809f000209641338f511efa012c939881f058e0b344748f850d9203ba025c06b1f064bd478a803b0aca080c3ff927912220402000c06b1f0600ec7958565001a037c0008f1526ce200c94385ad1ef20a14327864107fe53b41c38054800301ac7c1800d00020a241c383890642078c6a080cb009202ea000d5c901be025c7a8803b1eee161c0358f831e56003432786410272126422080cb1efa1a1c7bc804b1222208493c88730ffe060400083bb15b9012e053800d0096008c54c8217064226ec4f681ab04b603ca065cf751b16103c2028f7f17623de204fc0591b0201ac01d8f2b2df6360c006809f050a5bec795803b1b0636040358059013e08940068a6b17ee032c56281d101ee1f3c96b8e4f086e304204fcf83001a09641338f5125ea3c5400e813904f6306c5358c0d274e0dfa02ccd8100d63e0c01d8f2b0aca5bec00686250b4e16ac02c8f5101f617d412c826f013e306c093813d022204b41c783911eea050e1e58f76827b01ac7c186290c4e15946a580cf0df21bbc7c28a290ca606844f1812c824f00343e780f314d5044632d86591eb6049c7bd409f9b0200ec6c196fb1e561594312806b1f06189c31485a70b5617d412c800d00b23d4404f83230f723ddc1c88111025b17240f587fd0ff61ffc4119273030104461638f5b0cae1a5c7c2409f84b200340358f830c4a016407d8f151ea2352c04f833105ba3d6c088812d0cba196c067412d99c604060808f78822300343e7885101e657bc543409f801a0c8453e8c2b15b203cc09d87d30fc620ea02cc26700b2037c1448c1b070e1e6c19286e10b32027a07dd7ab1ea1016613380df05120c841c38389031a166402c40b78aca23847848f1480e701cc00781110d3a1114039970b26c901de6bb80b880e704443478111027a0cbc0398ad9088a291c558864d0c920bdc33a810508822b5456681d9137a2b4444a839d029a259c096819680e704f419782d102221e44324843704f60bdc33a8105088a01cc220807714fa29a45398a7914e2560c0ea89bd0bf622f453a92d7112a0e740a68e4f12ce08ac11287c480ef0bdc0e8807b136e1f4c3f18077012a55246008c5f18a631a41f18895073a05341ef8967152101de3e7888318c6301462b8e9518ea1c2427c874280e711145d48b93173e2c5c307844514ba07444c8898d088202dc5d28b9d00ee01cc3c29583094a0314a34842701f622f209ec69d022104d60e8807b026a26dc6318c0518562ef43e7413583a201ec04a89b7184e24b4afa87d282231934088412d8c821e4421b847e82230444324815e822319243c8857f0222578c1e884c88223000c00741098afe132a082c1090209042e019800e8213111402480be820b11140078033017d03ee1f2837125ae2264727896d0422266ca59881102a604443d740b783a203dc3e987cf0fc64b5c4419549033102561ec958281070034145405586421b82021cc95061a2eac20f8d4c8027004c22b908880270f541e5907d08e2421401d855f0bca420c1eb8f2b08ea11ac8458baf0e8a420438f83ab002611ecb7d8ecd19f900560218055002a3dfc04a80831ea1025620980410b925262041cf2b13d20d1c1708f7880ab104c62a40158826135402080550656110400a40558c9e190401d8f77142a52646c085c70b923de47a8930d0b72099c06f92988087104c01d855f1c0a0e9442f886910c64a04404928711c24124be5907d2b5a106c08b85ad20fd00ee04a91b30076020c8b8806b23b6248c431928710d21f3442f92830826421c10680551f0207ac0218041071e02dc8e3808d24a60fb4a8595af1dba182c0e5807524c61e8c47987ef02c102de041917100d6476c01d80952366421c106804323aa0154b7d83dd0c66316a02ac08322e2003402191d5007601ac8ed9087012a46cc20997f10eed010e26a80952366020c8b8806b23b6421c02180fb2df6015488f97cb020a02dc8ee4105812a46cc01d808322e201ac8ed8043210e135407d96fb00aa447c4918863250e104c5d98267001a17bc15d86252272054414440b7a37e02548d9808322e2359c8e89139020e11b48e64055808600ec041917100d6476c04a91b309aa03ecb7d8f81210e104c0208569071e022c6a285c123ba4d9c6b391391246398c93380b710bd010e0419171210e02548d9803b014e) (q (ReplayFast.packedGroup 6 0x1fca76826d033d03e607c8c5280ff01fc08282ed071a062c07ccc3d009603f4626409d800600ac220802f010e0f5c03f808f008a19341ef810500e609ec04e82ed071a062c6268c5913e22fea04ec27b0f3e01840a58053101900be04383d700e21104326802b00060f7c082830d011e1e7c039827b037e037404e847d27860184726853f0a96167402986a1253200bc0dc409d861a041404e90e7071a385467540dd81f62e7c1f18b92813b0414176838d02da0bec61040878006003a03fc105173a059c043402b8216000e08b80dd000600ac30b92470bba07143ae804d9d6a0cca015c00329d9006e5e68bd71d7a03142934003870e09ec320807300361d9444a809d00fe00ac6ea92db02ea04dc0268002800324d400040e7958a2fdc60880ed012207441f1402b8036225401583fb021e03e4073410f912a19ec17386c701f301044f5409d87fa286c015c02300560274680867a80371e7c08287410e9a12641fe87b3003602744a0820081bb11f406e879f070e09ec06f81b10e9a0ffc0f240dd88fa045c082864929da038419983290d821e5c35980dd0cfe1c543a6847f0f661314386810f1bca0004825811513ca0acc70e8029018903de06480f6819b0124ac740b3800208c401d404f809e2b32051c0d701964f4c4c380ef024202f2046cc3f017e311461e80cd28ea12e4625878502423122045c465000501fe3778ce480b70484493404f886e00cc047844100e2012c6298c4d258a495c461958328d6315c4b08c58807f030c007402d881607d40078155005a07d4007806d230641a4a4780a7007e463c027805b222e01fc12c808b25e901fe046805b80c2099c09595b4809f00b40fa806d231e460c8bc85c720d2523c86f81f11e120f1c07d8e110ffe072c3129261250617d41f682592ba65132016c04f03ea003cbde805b222e01fc016808d80da460c88b85c920d23f5c01f948f0bea18941e484cd1362237c93c901706b2459a016c07f2f7a3f5c043808d00f203ec2fa94ed03e21104327807300c200b410d408d806617d203fc06d23065ef47eb9069007e523c12c92f5055e022c043807f028a023a03fd7bd010e0f447eb80ad22ee011435a807f08f638f48bd408b8b92022c12c824524f2237c41087cb016636741b2916680b707d4834800f2f7a3f5c01f948f230227a48a990df03e209642c4883300b606ba027c1f5001e023402397bd1fae44ac036918320d2523c8c081fd0ffe200c94381ff03ee073441697bd1fae07ac027825922a6445c2e480a3072a1072051d17b08da461493781f2809f00fc97a911713d24c3405190df066a20cc089804f01f245ea0ffd12b20d20adc8b341fd80da460c834974903ef14dc0f8408d83ea003c046815581863f5a046c1f500da460c8bc85c7072644ac834948f230207ac71f803f231e02340fb87ff100e200c94187cb250e0fb40aa80b32b5e4a742f880cd0dfa072c07b86290c4e51343e780cf0b0e196c3fe41f7a0d2523c354916683e70f448bb83910b0e1ff432b8250839b161c0d7c3d122ed05562068a84824f01ec157831303e6049c0aa8359039a01b462c8121065e4c5c0d7825d1996057466641cd901e0cbc0908c5882ab01ec18981f3024e05549208c5882ab055409d8c2082ab314c03d831303e607440aa87e125a22c4462c806d164e0d34628412782fe074461e835f039a049c0d393a883e70d94157817f00f60d0c00041ef846243f20f4cf931e3a10347ce41e5afb219ea096c12d1a21078eb1d96410eaa111a0eec0cd14c906ee24f86a50916069c0dd41db86f621720ebc4910a4507563c284ea83a703144bf40898396022208fc621023d06c60d881e2838f01b4bac412180da04820e2c64f0621070e3bc82dd04ed06fe0e781cb01ad06ee10397f6804b16ac01241b982da306c2c989fb163901b632485ff0c9201ac0368082834b4a5c0d296dc836f588c1eb8194822b2b3408a804a836b2d945c78b630d6e2daa040c4c7246d00360068080835b00349a44091801a02420d5c00d19b1068e00684b080db0034036416d801a05b20d0c00d054d067e00681e883330034351418d801a1572013c0270551062e0068286831300341a84183801a07f20c0c00d0d8905ce006857682cb00342da4161801a4dd20acc00d0eed0496006812482af00341694153801a17b20a4c00d125d0516006876282870034525413d801a395209cc02715d104b60138556824f003424240f9804e03e208cc02712890446006978c821f009c2d94107801a5aaa080c00d0a2d039e00680e681f7003452e40f3801a2982077c00d14fd03b60068a6a81af003453c40cb801a291a05fc00d14dd02f60068a7c8177003453640b7801a29ca04bc00d151901fe0068a7480cf00345334059801a1122025c00d14e1010627d84208053000401d8231002500966e18c7a803f3cd4078801f1ee600a479c401fae3601fa00ad4a109a100060008f75002a115c7c1401580963c5400a8f7f003e00ec2af80011eea11d47be8f850d921c7c2358f7b0caa3cac719874b120223ec7a88809250e5d2408c96fb1ef2099c0334015800211c47ba40019e56012c78a801f00823604b7d806b1f06005400f8d8100d63e0c00096fb00963c5401d800d0c4a00947a897cb04ce3ddc14481511eb60aec7c28f7d020e) (ReplayFast.packedGroup 6 0x1c401694f510d2202404e936701860282042c0472be2018c09595e300e200b41cf8045055e0d0c0ac817f010a071c158825308ee0afc93d86b509e6118428d80d481430284af183db05d90286038942d005902760228071005a01b483b94f510be4a0404e95e308da43a48c9877307a2462204ec071005a01b483b94f510d220248d395e3013a0abc3ef83db08f1027602395f122e6017412f8fe0807f00b41cf803f028d025e40c89228067013c0e38033012d026600e8ad915aa16ac0ec81e2812f01b4a0796ef130a1e540ef898907fe066a001c0030369025600181aa803b000c00e408d80062fa2045c0030341021e0018aa48107000c0c640818006060203fc003052101de00181bc80e7000c77d40618006334202dc003198501660018cba80a7000c690404f8006020a019c4ff0006013c02c8429006613e42dc93110341013e0018059085a00cc6868163009b000c2fa40338d3a000c39b873107a600cc1de868f0d3213fc237805908524ccc9a6863314624c746f680768067000c21591ef09ee0162017c003036500ae001805880170adc00540299f461c8400dcaa91782053a00ac6d70d5e4412001c4410006048400d8015064e0bdc3268797005202340178437010e00cc01584e50266023a019cc4501ae317c63e807b0f0100ae2508d4318821a5cbbf40038036005417b800301c2287421b844100e609ec015800d026a2b545248ac715862b3c56d81d927da4e7cbc5402b802a000c220801b143a31b2001c02f08824e44014802b020a00a400186490c9a065c220802f101a11ac766402b8c9a000c0828649032e11c40154029805e11046758441003600bc326895f0c21006e017801b088210dc0148acd04f6005408a804b173a2fec0298ceb03a226dc19287cf067a3082014c44100520f5c0148649000604140ac89248053006c00a8073005e193400181050c92189401486dd032e249405880a5065e2034045904a8053006c00a8073020a1894019832f005202940628189016211c47f740298066005419784370036193413d879f0052037c23a86ec8053006c326802904f6000c08286491f4624f401584c7081a11bc0738bff1a0500ce00d802f002a0c941ce880c803700bc326801505ee038419983290f2e1acc55b86750d1e53b430b804d0df200cc2be8469209611041e5852d02723794014801a80671934a768441002a0ccc3cb8617009a1be40178329156e1a3c33a80e105ee000c08286490066065c49289c108ca412c00d40338c9a110421b801506661e5c0178329156e1a3c17b8c3d006603e4566864d0f2e00bc55b868f002a0bdc04c807b1a86050ca24815280673af4821814d0d721eea017c003020a19240178ffd005e193400186490c4a020402783d70aca00cc1e688e110064a1c1e581050c92189480492170b5a482a027c1050c920b6a017c02f00b61e74047402f805e04540258061009e314a030c07318b1013e3bf8df700a500be566801505ee30f403f8c3d024a2b3400a82f7009e0cccbc4802f194a0d840908d06809f000c00a80e1055e013a02dc0150006025c070805b055e013c04b8c3d159a005417b809480b7025c61e8061022205fc566801505ee016c08a81db005d026656684410331025e0308acd002a0c941938b9d0096049c6074095888201febc4819880c30054029806106660abc0708003022a013a030c0730882314c0258337022a37da029c4371899013e08286490c4a3e7478e8f931e62171c1f34015802a003a019c1050c9207a200ac64f07b60f5c0388003020a192400a9627036e3ff401986d100c2014c0274015802a10dc22080710f8e03e2019c6410c9e00541ed83d7006601c400181050c92589c03f8b81013101fe08286492c4e06dc7fe86d11752068c1148042802b005403f83f7008a01fc00a844119d501fe00a80e907b638545c08122802b09ec039879f07b60f5c019844100e2000c08286492c4e06dc492850700fe1bd4379830926120054113817902f6093a03fc1050c923ff4368804f975208bc85540439f923f342028fc6800710dc001402f86fa21643eb97890a9e515c04b402b820a19245c54003800600ac220802f05ee010c027808700fe02360629726810f192456a8acb1a8613540968a4880ff013c02180030056110401782f70c9201fc06b80bf1a86273c26a812d01dd01fe02180030056013c19194ed04b21b040708441005e19341578117020a192403d807f0796021c78f8f2114223c3c7858f190b0e058446a88dd24f220249398202810f000c0158441005e04cc03c407f820a19241ee87c50f725c4c7d192f50b95013e2208043024a00ac17b8239009e2e240a48da900f6025462f87ab1889013e021802b0662038422080030c9a1924406839d01a61af434f88c70389010e220802b00060bdc1ef8073064e0c8413d800d0086013c09a8ba5173e2e4c19b84a51419013e2998ab0808700345d4813515b100be17b8c53009607645668115012a03e41938c56805707d4326800f088200cc04781bf009e003c2208033011e06fc09583fd0a9201c432683df020a1924015827b27861e9c06e402b88820f44019808f00e202340518a8b24ae215c712802b263a02846f68c95017100ae082864900fe1e9c0214003810e000c01783d700e21104326802b013a))) (q (ReplayFast.packedGroup 6 0x19e033822303dd019e01d8b5e80bf3854042405d80763e3411190fe808f00ec52840458076003a021cf171f1a37fc7a94015802a010a01dc03307ae00ec15795952bc6017402f95e300da011c1ed804480bf578c06183db2e1d011eaf9806300be011caf1803b055e04f40959367100a2134033807929da0dec1ed81f103220b340b2972f0e420d9c1b4833502fe095c9fd96b302fa15242a8849913420ed203cc04f00ce09ac01d82af26ce201442695f300c6578c036837b07b607c40c88a5f143a0b34084972f0e420da406280ef02fe01e40554067abc600ec157804d04b24bd41ed8d1880bb0f6c033403b80760f5caf1807507b607c201dc08700760af402e807581c2064409e95e313a257cc0ac80630182022c040403b873e021c0fc81fb00da04f406195e313a2056415983a710d21f3403a80e1070e0f6c0bf81f900760cec11295052a16432c87785e1290d01d62058cc080cf0f5cb9840459e5e481201ecb81010d00ce0228ba500ce023c01e804f006602440e9403d81f601d4003804f00ce023c01e8b990dfe0db400e9369117a220c460890711361df405097d500fe2ea45d096430d4a26741d780cf010e182c0268321173e003caf18454814301d4003804f00ce023c01e8b99003a4da445e8845172e029c17b80a12cc9029e1d1800f0dca00b2050c067011e01d4022804f1ad62ea4bc18041010e1f745d1403d83be00749b488bd110605bc01e819b028a003c17b962f174201fc5cb813b12fa2ea43cd803908e65dfa03fc01d1bda5cec1d78d33173d01d60198baa80cf00cc5d58b9d008a03ec0648ba4808b00cc03f8033089a140427a8435011e135400e804500ce2f7c5f68be3015a5fcc09f4045809e020c5d4844d0a0213d421a808f014200743c1804501e62f5408a8ed4808b00745cf8ba30e4e1bf43c1860b078618ac13988ab0d8606a40864033809e048406980a7000e01d4022832f087600ccac78189005601b41c3804d0dce060c07281c31fda0aac51c40a7887604849c84033ae16034c090832f175210ec4c28007006635ac026837300da00745ce8ba501f62e8cac188bd110604fc5cf973b0e8e02a45d083af014e06ea069c133087601b40b3975480c30c84043405b8d3a021a02cc4e7039e19e402d806100b20bfc0ea405b8cf20cfc4dc849f00b50336036847502bd03263bf80ad09ce0692063c327010d03166168adb18fa2554641402980525bea05fc1c1003902e662b8c4f2c56314a05ac5eb009502c663d81d9017902be0778adb00f62eaa013cadb004e03ba055c435007d02a63a383cb1ff901a62f58068814b182c69992cd24c50086273802081470e2405a40a18396072406540898266021a03ac087033a05da02bc71b01a2050458981df078100f601e816f2b1d00f6066800f2b1e077c07f402799062eac0ae8c7c802f17340434007959a00740038017014a2b54565808315b1005e00b80070bd62b5421d8ada802f001c56a8017019601e421d95cf004e2ac4ac785ab20560f540789003205e3ef433c9594804f10ec0658aaf01122b0200bc00715aa221402740078196001c4a3894b015602a401381d9007a2b6c6d385eb030e005c4b896c91182230c2b087550c12181c41e9257009e2ac42d5807515b25e0cbea8087158e345c33b8283264100f60138057007a2b2c6a184d701462b4a01ec02700ae00f4065851b0242261456c8ab115a602bc04c8acf101a00cc345403d8196251c4a5802703b21e24561860d12e22b6ca76898515a6135c3db81d71591001e06581d9128e00f456d8da70bd6061c21e88c1117e2b0c44d88810832105c1ef80b108361d1c1d783bf15a2036c00b8971034e031c064856d0eaa1824303848d24b6001c05040b18196076401e8adb030e230c47785eb0f1252ac567403d804e032c0ec851b0056028c0198ad309ae3554561874702420ebc1df80b115b1009e28d806d019601e4ac7802b017e00f42f58adb011e2b4c4d284e51586031456c80b907e610a4069948b004e13e434c8bc481a7203427c901e818b01b41a6403d817e146c065958f00f200ac036815b011e2b4c56184e5132e22fc4408419082e0e7c1ef8747023e0efc1e881951ffa2a442b1880d007a0d3442f8adb24c24f4ca6d8acb06f23f3205fc08f019601e426b87892bf902e628d80cb00f200ac0ec8747075e0efc058c1bb15a102460ef817109f60d02044c435163602243ec8e5e810f00746078087086a304407680b1015a02440e581dc8163021c0528c0d0f4212b2048c08708763072010d369117e4b440ec8020810f305c0768ac501620294606879b158a305c076801d01724da446188ef03b21e240908c1d0122021c31780170b4619d44e1977f19ae5c7c60940b9982e02e40908c1d09c6303a05ccac5182e03b4058cc1b02ba2e52052c37b009d01d603a80f6814700ccb2d40a1889e50441f8409d87d61d1a041c083101d021692596550479020e69584711a5610d419381e702b200e41ee84730eea3a92038c23300990176016800e807f020c5ce402d808a01c4016806d008e02742b495e32be2018c02e803f206a41ac1d0885f10ca218c94088e9116e4a1c3b9808520de11b483c820b1f56166c833405d808e57c404e8071005a01b4a7a8865116e0284157808502b2017420989168143) (q (ReplayFast.packedGroup 6 0xac0b3802501150016002800d004d0056027806d0012000c0788001071200340028c7d03da22340088ba518f600742298ad5101a1aacb9d8c5e8023036451d400980120036027800500da000401c8003001e258470a802d17560bec616400580da00040028009000603c400585a3003a114c406973b1bda0ebc05280f518bd0026000800f005200b2002c04f00da000401c80031c2a003c68b802c8003013c008806b000603c42d180c700c200cc1c482f7003a000421d83db000e10d4055800501de320c3558c64800b00742f580090c5e004c00d88ef0e3a01ec05e80bb016e182c0024001809e0f5453185a3001a0054013874506721cfc44684d50df2005c000801903a20262000c3d5035a33ac00383db00f6000200cc01d0f06003404c81e300f6235c6134017803a31ec0588ad9187231d404696c916ee01ec0b497ef24ca496a00ac00d0016022400e808f19d6001c03d8068801700540058721003d0046027880f0816013c036800f002e2584b858010802f00c40078033007a009c0178007009e007401686e5002e00cc0ae8c390042023c5c1875d003257ca018c04f174a003c56a802d060e0c7c6138e1518f500be00e80bd00da032c05a8050804b08140124011800600b4af18033025611e4660802f0022016c239884b02521c940f0402f88f200bc01882a30e420a3c47f886707ae07c41d097e30f4d006600c804c800300043e2403180020472017c0010c7900a61578d76804b000411a402380023cc200fc0012179006e0008f36802b000485d401380024322008c2cb010d002e00090828013000484440038006002415780748007000c0248003009e0e24953838700160044098847302d64924018802a802304c423a8473269a05aa005c003009e0e24953838700120abc005801107ba004c0b98431085e028a009cb07006500461d68471079601ba005c0010006013c1c492a700820e1c00482af001600cc4bd813100220f749a687b900ca0dda008c001038e004c2388a4502a601ec0034003809e0e2400880030012005402f803308e62c1a00ac001009e0e241c3801100060024157803308e227ac19796ff08ce11cc8258b07070234c410780370862041cb7d8fa3070e0024157807f2b1e172c49e808f0b920d949454011809e000c01996fb00ae04ba001c00100120abc0018103009e11c41ee934d0f72167c233904b196a4acc8558007064a02e2005c15104da09bc05140038006027c004400380120abc027838900060c943dc83dd13d611d445d821c800700040278d2b001200d4001803300160f74be5801d011e00442368079217242ec7db904d21263d042d38e008023000400e82b90e8a0094456400b800211d42358013019a25ec51d88ad209603540ab807b06ca2a5a001c7b907ba11ac76684750002004c15782b914761d14456861f15f22c141ad8a4f0b56127c001805900a500260198087009e0c9c00482c7059a57cc03180c3009e0e1c08095e307ae002c0268173013a01c2005c0011a5610d426190ab015500260008087009e0c8416382cd00ae002403b8fa3127a5bfc5b480290036195c29a4009826600040278013064e0c8402b82cd07120e1c17b808f00ba24f40c284711e8d000603680450066013c00f803b00020c9c04182ad0072021c04282b70016034423a80091b323e8c049807d00562a0c3084009807601da000c04f003e00ec000800907aa004401f801f00ae015400a83eb008d005601d8a9104460052004c001009a007c01d80851f4600742b58009055e002c15b80d108ea024c03e804280130004033804f00ae0204000c04f00ae0134137826d009e0e241c3801f007602441ea801100e617cc33d8009055e002c000832f022a0b941ff80e28013013c1c3804d04da17cc33d801107aa09bc1c4808706425e3c004819323ae4e2c04a4009804600ec7238a6304061ffc93c8009003e0074026826704b2013c25f9595005e045405782d50bd646d48928b710481024600e804d04de09b40278389070e00ec0428091055e07ec00582b708ea0cbc17282e30cf60ffc0cb804398ae16ac0214091809e0e241c3803b010e0c843dc83dd010a11d417b805d800e007423880cd08d614a40628ecd017e20346174047803e00ecaca80470b020174571824701d5019eaca8066810300ec1ea8fa3127a4d9c4019287100a23a4043801f059a00a400d80810b0a01f2040c03b00363e8c278808480ef1ee41ee40558076391c531801f00762ecc101858100ba011c57188050cae134a021c03b1c8e007c8a38f5f1fa64584949822310c6435c1ae8267222100fe00580010446087a017c25904ce010a005c01f0586002a00fc01f08ea00ec007804f0102021c00f83d5006a00cc01d802e806b0e2416e815104de08f2017cc250109007e04080910076015400f802f001d007e048803300aa01dc0398081010e03c4026801f023600d49278ef705be57741198087003e026c0c7803f0232162a01fc08700da2edc20082d9007d007e01d82630586007a02ac0550123013401d80450102021c027838900660214048924b047a09bc61240918102021c019808505860114027838700d6013412c803b05ba01fc7d180670036172c0688d350b9224f419a80970485021601d80b281030b1c022407f84d21de203ccfd91019) (ReplayFast.packedGroup 3 0x278001003a001421d8083001201ac00180f107b60f3c00380ef017a012c33c85eb0025001e027806b010610ec22980070066002c6f6807b190631bc25180228017013c041801d000e00cc055807b0bd6006a004c04f101e0016027800100da001406b80090712000c01c80f1017a002c07781ed111a0034008400b809e0014004806d000600e405e80f101ae002c006c4a501950026002800101f6003c00480bd062a00b2004c04f001e03ec0008039005a385417d80ba800b013c036800d00120bdc00185a301e2005404681d9000a1d1444684d50a460f3c4608815038e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36734 : (runProg 6 (evenMask 217) (s36734,get4 s36734 0) p36734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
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
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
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
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h74 h76 h82 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36734 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z6998,(R u1 Z3 1)⟩,⟨Z888,Z4508,Z7763,Z888⟩,⟨Z1923,(R (R Z5323 u22 22) u86 86),Z1923,Z1923⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6308 u94 94),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z165 u36 36),Z3672,(R (R Z7242 u82 82) u94 94),(R Z165 u36 36)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4817 u102 102),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2197,(R (R Z5416 u22 22) u86 86),Z2197,Z2197⟩,⟨(R Z2990 u42 42),Z6539,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u104 Z392 104),Z3849,Z7361,(R u104 Z392 104)⟩,⟨Z1399,(R Z5008 u76 76),Z1399,Z1399⟩,⟨(R u106 Z2387 106),(R Z5809 u102 102),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3136 63),Z6704,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z679,Z4168,Z7649,Z679⟩,⟨Z1629,Z5178,Z1629,Z1629⟩,⟨Z2594,Z6056,Z2594,Z2594⟩,⟨(R u63 Z3268 63),(R Z6836 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3524,(R Z7028 u108 108),(R u65 Z23 65)⟩,⟨Z972,Z4678,(R Z7808 u108 108),Z972⟩,⟨(R Z1998 u40 40),(R (R (R Z5343 u22 22) u86 86) u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2852 127),Z6411,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3726,(R Z7264 u82 82),(R u65 Z238 65)⟩,⟨Z1268,(R Z4907 u76 76),Z1268,Z1268⟩,⟨Z2249,(R Z5553 u102 102),Z2249,Z2249⟩,⟨Z3013,Z6572,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R Z7448 u108 108),(R u65 Z447 65)⟩,⟨Z1421,(R Z5047 u76 76),Z1421,Z1421⟩,⟨Z2477,Z5861,Z2477,Z2477⟩,⟨Z3195,Z6729,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4254 u22 22) u86 86),Z7684,(R u15 Z730 15)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R (R Z5202 u22 22) u84 84) u86 86),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2645,Z6095,Z2645,Z2645⟩,⟨(R u127 Z3300 127),Z6878,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R Z7184 u82 82),(R u1 Z42 1)⟩,⟨(R Z1044 u22 22),Z4732,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5367 u22 22) u86 86),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6455,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3760,(R Z7288 u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨Z1303,(R (R Z4936 u76 76) u84 84),Z1303,Z1303⟩,⟨Z2329,Z5607,Z2329,Z2329⟩,⟨Z3071,(R Z6612 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z530 15),Z4048,Z7591,(R u15 Z530 15)⟩,⟨Z1490,(R Z5072 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z5967,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3226 u94 94),(R Z6768 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4300 u22 22) u86 86),(R Z7704 u94 94),(R u79 Z752 79)⟩,⟨(R u100 Z1797 100),(R Z5236 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2695 u84 84),(R Z6203 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3357,Z6919,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R Z7223 u82 82),(R u65 Z117 65)⟩,⟨(R Z1151 u24 24),(R (R Z4775 u84 84) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2135,(R (R Z5394 u22 22) u86 86),Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R Z6497 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3813,Z7335,(R u79 Z343 79)⟩,⟨Z1371,(R Z4964 u76 76),Z1371,Z1371⟩,⟨Z2358,Z5728,Z2358,Z2358⟩,⟨Z3101,Z6668,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z619 15),(R Z4098 u76 76),Z7630,(R u15 Z619 15)⟩,⟨Z1513,Z5111,Z1513,Z1513⟩,⟨(R u49 Z2543 49),Z6015,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3251 127),Z6816,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4408,Z7735,(R u79 Z788 79)⟩,⟨Z1873,(R Z5288 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2745 113),Z6244,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3433,Z6980,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3496,(R Z7004 u108 108),(R u1 Z7 1)⟩,⟨Z924,(R Z4604 u102 102),Z7768,Z924⟩,⟨Z1932,(R (R Z5327 u22 22) u86 86),Z1932,Z1932⟩,⟨(R u63 Z2811 63),Z6316,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3684,(R (R Z7246 u82 82) u94 94),(R u1 Z199 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4870 u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2212,Z5486,Z2212,Z2212⟩,⟨Z2995,Z6548,Z2995,Z2995⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3861,Z7392,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1403,(R (R Z5023 u76 76) u102 102),Z1403,Z1403⟩,⟨Z2401,Z5823,Z2401,Z2401⟩,⟨(R u127 Z3153 127),Z6712,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z694 u10 10),Z4184,Z7658,(R Z694 u10 10)⟩,⟨(R u88 Z1650 88),Z5188,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2598 49),Z6067,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3272 63),Z6844,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3542,Z7032,(R u65 Z27 65)⟩,⟨Z979,Z4688,Z7813,Z979⟩,⟨(R u104 Z2004 104),(R (R Z5349 u22 22) u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2870,Z6428,Z2870,Z2870⟩⟩,⟨⟨Z251,Z3733,(R Z7269 u82 82),Z251⟩,⟨Z1285,(R Z4916 u76 76),Z1285,Z1285⟩,⟨(R (R Z2264 u36 36) u42 42),Z5560,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3031 63),(R Z6584 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u74 Z491 74),(R Z3976 u76 76),(R Z7567 u94 94),(R u74 Z491 74)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5053 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2503 u108 108),Z5865,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3199,(R Z6752 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4266 u22 22) u86 86),(R Z7688 u94 94),(R u15 Z738 15)⟩,⟨(R Z1737 u42 42),(R (R (R Z5206 u22 22) u84 84) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2658,(R Z6172 u82 82),Z2658,Z2658⟩,⟨Z3322,(R Z6904 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3593,(R (R Z7191 u82 82) u94 94),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1063,(R Z4740 u76 76),Z1063,Z1063⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5371 u22 22) u86 86),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6464,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3764,(R Z7292 u82 82),(R u15 Z305 15)⟩,⟨Z1318,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1318,Z1318⟩,⟨Z2341,Z5659,Z2341,Z2341⟩,⟨Z3085,Z6620,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7595,(R u79 Z555 79)⟩,⟨(R Z1494 u94 94),(R (R Z5077 u22 22) u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2530 113),Z5984,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3232 63),Z6776,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4308 u22 22) u86 86),(R Z7710 u94 94),(R u15 Z759 15)⟩,⟨Z1817,(R Z5257 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R (R Z6215 u82 82) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3375,Z6924,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z7228 u82 82),(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),(R (R Z4784 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2170 106),(R (R Z5404 u22 22) u86 86),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2952 113),(R Z6511 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,Z3823,Z7341,Z353⟩,⟨Z1381,(R Z4973 u76 76),Z1381,Z1381⟩,⟨Z2368,Z5742,Z2368,Z2368⟩,⟨Z3112,(R Z6676 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z634 15),(R Z4108 u76 76),(R Z7635 u94 94),(R u15 Z634 15)⟩,⟨(R Z1526 u22 22),Z5134,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2547 49),Z6023,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3255 127),Z6821,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4436 u102 102),(R Z7743 u108 108),(R Z810 u76 76)⟩,⟨Z1892,(R Z5302 u84 84),Z1892,Z1892⟩,⟨Z2756,Z6256,Z2756,Z2756⟩,⟨Z3452,(R Z6984 u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R Z7011 u108 108),(R u1 Z12 1)⟩,⟨Z941,(R Z4620 u102 102),Z7786,Z941⟩,⟨Z1942,(R (R Z5332 u22 22) u86 86),Z1942,Z1942⟩,⟨(R u127 Z2834 127),Z6336,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3699,(R Z7251 u82 82),(R u1 Z213 1)⟩,⟨Z1238,Z4890,Z1238,Z1238⟩,⟨Z2230,Z5510,Z2230,Z2230⟩,⟨Z3004,Z6556,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z424 1),Z3868,Z7420,(R u1 Z424 1)⟩,⟨Z1407,(R (R Z5028 u76 76) u102 102),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5832,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),Z6718,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u74 Z702 74),(R (R (R Z4191 u22 22) u84 84) u86 86),(R Z7673 u108 108),(R u74 Z702 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5192,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z6079,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),(R Z6851 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,(R Z7173 u82 82),(R u65 Z31 65)⟩,⟨Z986,Z4704,Z7837,Z986⟩,⟨(R u104 Z2010 104),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6440,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u22 22),Z3741,(R Z7280 u82 82),(R Z270 u22 22)⟩,⟨Z1289,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),Z1289,Z1289⟩,⟨Z2300,Z5573,Z2300,Z2300⟩,⟨(R u127 Z3050 127),Z6592,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z3992,(R Z7578 u94 94),(R u106 (R u74 Z503 74) 106)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5060 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2514 49),(R Z5886 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3209,(R (R Z6759 u82 82) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z7693 u94 94),(R u79 Z743 79)⟩,⟨Z1782,(R Z5223 u84 84),Z1782,Z1782⟩,⟨(R Z2671 u36 36),(R Z6187 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3326,(R Z6908 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R Z7200 u82 82),(R u1 Z90 1)⟩,⟨(R Z1071 u86 86),(R Z4749 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2104 u42 42),(R (R (R Z5385 u22 22) u86 86) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2912,Z6480,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z318 15),Z3773,(R Z7321 u94 94),(R u15 Z318 15)⟩,⟨Z1341,(R (R (R Z4946 u22 22) u76 76) u86 86),Z1341,Z1341⟩,⟨Z2345,Z5695,Z2345,Z2345⟩,⟨Z3091,Z6628,Z3091,Z3091⟩⟩,⟨⟨Z583,(R Z4068 u76 76),Z7611,Z583⟩,⟨Z1499,(R (R Z5083 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z5992,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3236 63),(R Z6782 u94 94),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4336 u102 102),(R (R Z7724 u94 94) u108 108),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5266 u84 84),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2727 113),(R Z6223 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3393,Z6961,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R (R Z7233 u82 82) u108 108),Z141⟩,⟨Z1167,(R (R (R Z4790 u22 22) u86 86) u102 102),Z1167,Z1167⟩,⟨(R u106 (R u74 Z2180 74) 106),(R (R Z5408 u22 22) u86 86),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u113 Z2958 113),(R Z6523 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3830,(R (R Z7348 u94 94) u108 108),(R Z375 u40 40)⟩,⟨Z1390,(R Z4980 u76 76),Z1390,Z1390⟩,⟨(R Z2373 u42 42),(R Z5790 u102 102),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R Z3120 u108 108),(R Z6684 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4120 u76 76),(R Z7640 u94 94),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5143,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6035 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3259 127),Z6827,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4462,Z7747,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R Z5309 u84 84),Z1897,Z1897⟩,⟨(R Z2778 u22 22),(R Z6276 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3458,(R Z6989 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,Z7015,(R u65 Z19 65)⟩,⟨(R Z965 u84 84),Z4640,(R Z7790 u108 108),(R Z965 u84 84)⟩,⟨(R Z1950 u40 40),(R (R Z5337 u22 22) u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2846 127),Z6347,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R Z7255 u82 82),(R u65 Z227 65)⟩,⟨Z1260,Z4899,Z1260,Z1260⟩,⟨(R Z2238 u108 108),(R Z5533 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u106 Z3008 106),Z6564,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3880,Z7426,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1411,(R Z5034 u76 76),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5855,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,Z6722,Z3177,Z3177⟩⟩,⟨⟨(R u74 Z715 74),(R Z4230 u84 84),(R Z7680 u108 108),(R u74 Z715 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6084 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3296 127),(R Z6874 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R Z7178 u82 82),(R u1 Z36 1)⟩,⟨(R Z996 u24 24),Z4714,(R Z7847 u108 108),(R Z996 u24 24)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z5361 u22 22) u86 86),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u104 Z2888 104),Z6447,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z294 u86 86),Z3749,(R (R Z7284 u82 82) u108 108),(R Z294 u86 86)⟩,⟨Z1295,(R (R (R Z4928 u76 76) u84 84) u102 102),Z1295,Z1295⟩,⟨Z2317,Z5583,Z2317,Z2317⟩,⟨(R u127 Z3061 127),Z6600,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4028,(R Z7585 u94 94),Z512⟩,⟨Z1456,(R Z5065 u84 84),Z1456,Z1456⟩,⟨(R u49 Z2518 49),Z5955,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3217,(R Z6763 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4292 u22 22) u86 86),(R Z7697 u94 94),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),(R Z5229 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2684,(R Z6195 u82 82),Z2684,Z2684⟩,⟨Z3341,(R Z6913 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R Z7218 u82 82),(R u1 Z103 1)⟩,⟨Z1129,Z4764,Z1129,Z1129⟩,⟨(R u106 Z2110 106),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2926 49),Z6491,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3797,Z7330,(R u79 Z334 79)⟩,⟨Z1364,(R (R (R Z4950 u22 22) u76 76) u86 86),Z1364,Z1364⟩,⟨Z2351,(R Z5720 u102 102),Z2351,Z2351⟩,⟨Z3095,Z6660,Z3095,Z3095⟩⟩,⟨⟨(R Z588 u10 10),(R Z4080 u76 76),(R Z7624 u108 108),(R Z588 u10 10)⟩,⟨Z1506,(R (R Z5087 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2538 113),Z6000,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3247 63),Z6806,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4356,(R Z7729 u94 94),(R u15 Z767 15)⟩,⟨(R u100 Z1860 100),(R (R Z5280 u84 84) u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2738 113),(R Z6228 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3399,Z6974,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z153,Z3663,(R Z7237 u82 82),Z153⟩,⟨(R u88 Z1216 88),(R (R Z4795 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2189,(R (R Z5412 u22 22) u86 86),Z2189,Z2189⟩,⟨Z2978,(R Z6531 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3843,(R Z7352 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1395,(R Z5001 u76 76),Z1395,Z1395⟩,⟨(R u106 Z2380 106),(R Z5803 u102 102),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3124,Z6695,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4128 u22 22) u86 86),Z7644,(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5160 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),Z6043,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3263 127),(R Z6831 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z878,Z4492,Z7758,Z878⟩,⟨(R Z1918 u102 102),(R (R Z5314 u22 22) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2800 u102 102),Z6288,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3464,Z6993,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,Z6999,(R u1 Z4 1)⟩,⟨(R Z889 u22 22),Z4548,Z7764,(R Z889 u22 22)⟩,⟨Z1929,(R (R Z5324 u22 22) u86 86),Z1929,Z1929⟩,⟨(R (R Z2805 u86 86) u102 102),Z6311,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u100 Z174 100),Z3680,(R (R (R Z7243 u82 82) u94 94) u108 108),(R u100 Z174 100)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4820,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2198,(R (R Z5417 u22 22) u86 86),Z2198,Z2198⟩,⟨(R Z2991 u42 42),Z6540,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u88 Z393 88),Z3854,(R Z7365 u108 108),(R u88 Z393 88)⟩,⟨Z1400,(R Z5009 u76 76),Z1400,Z1400⟩,⟨Z2390,(R Z5810 u102 102),Z2390,Z2390⟩,⟨(R u63 Z3140 63),Z6707,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z685,Z4172,Z7650,Z685⟩,⟨(R Z1630 u24 24),Z5179,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),(R Z6060 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3269 63),(R Z6837 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3525,(R Z7029 u108 108),(R u65 Z24 65)⟩,⟨Z973,Z4680,(R Z7809 u108 108),Z973⟩,⟨(R Z1999 u40 40),(R (R Z5344 u22 22) u86 86),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2855,Z6412,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z3729,(R Z7266 u82 82),(R u65 Z239 65)⟩,⟨Z1274,(R Z4910 u76 76),Z1274,Z1274⟩,⟨Z2252,(R Z5554 u102 102),Z2252,Z2252⟩,⟨Z3018,Z6579,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z3885,Z7450,(R u65 Z449 65)⟩,⟨Z1424,(R Z5049 u76 76),Z1424,Z1424⟩,⟨(R Z2478 u40 40),Z5862,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3196,(R Z6748 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4256 u22 22) u86 86),Z7685,(R u15 Z731 15)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R (R Z5203 u22 22) u84 84) u86 86),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2647,Z6096,Z2647,Z2647⟩,⟨Z3317,Z6881,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R Z7185 u82 82),(R u1 Z45 1)⟩,⟨(R Z1045 u22 22),(R Z4733 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5368 u22 22) u86 86),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u104 Z2897 104),Z6456,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3761,(R Z7289 u82 82),(R (R Z299 u86 86) u102 102)⟩,⟨Z1306,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1306,Z1306⟩,⟨Z2330,Z5640,Z2330,Z2330⟩,⟨Z3073,Z6615,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z531 15),(R Z4052 u76 76),(R Z7592 u108 108),(R u15 Z531 15)⟩,⟨Z1491,(R (R Z5073 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z5968,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3227 u94 94),Z6769,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4302 u22 22) u86 86),(R Z7706 u94 94),(R u79 Z753 79)⟩,⟨(R u100 Z1798 100),(R (R Z5238 u84 84) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,(R Z6204 u82 82),Z2700,Z2700⟩,⟨Z3359,Z6920,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R Z7224 u82 82),(R u65 Z118 65)⟩,⟨(R Z1153 u24 24),(R Z4780 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2167 106),(R (R Z5395 u22 22) u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2943 113),(R Z6500 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3814,(R Z7338 u108 108),(R u79 Z344 79)⟩,⟨Z1375,(R Z4966 u76 76),Z1375,Z1375⟩,⟨Z2362,Z5739,Z2362,Z2362⟩,⟨Z3106,Z6669,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z621 15),(R Z4100 u76 76),Z7631,(R u15 Z621 15)⟩,⟨Z1516,Z5112,Z1516,Z1516⟩,⟨(R u49 Z2544 49),Z6016,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3252 127),Z6817,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4419,Z7739,(R u79 Z792 79)⟩,⟨Z1874,(R Z5291 u84 84),Z1874,Z1874⟩,⟨Z2750,Z6248,Z2750,Z2750⟩,⟨Z3434,Z6981,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3498,Z7007,(R u1 Z8 1)⟩,⟨Z938,(R Z4608 u102 102),(R Z7771 u108 108),Z938⟩,⟨Z1933,(R (R Z5328 u22 22) u86 86),Z1933,Z1933⟩,⟨(R u63 Z2814 63),Z6328,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3686,(R (R Z7247 u82 82) u94 94),(R u1 Z200 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4871 u102 102),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2214,Z5495,Z2214,Z2214⟩,⟨(R u106 Z2997 106),(R Z6551 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3863,Z7395,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1404,(R (R Z5024 u76 76) u102 102),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5824,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),(R Z6714 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,Z4188,(R Z7662 u108 108),Z695⟩,⟨(R Z1655 u94 94),Z5189,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2606 49),Z6068,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3273 63),Z6845,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3543,Z7034,(R u65 Z28 65)⟩,⟨Z980,Z4692,Z7815,Z980⟩,⟨(R u104 Z2006 104),(R (R Z5350 u22 22) u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2880 u40 40),(R Z6432 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z260,Z3735,(R Z7270 u82 82),Z260⟩,⟨Z1286,(R Z4917 u76 76),Z1286,Z1286⟩,⟨(R (R Z2266 u36 36) u42 42),Z5562,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3037 63),Z6587,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z3980,Z7568,(R u106 (R u74 Z492 74) 106)⟩,⟨(R Z1442 u84 84),(R Z5056 u76 76),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2509 49),Z5868,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3200,(R (R Z6753 u82 82) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4270 u22 22) u86 86),(R Z7689 u94 94),(R u15 Z739 15)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2665,(R Z6176 u82 82),Z2665,Z2665⟩,⟨Z3323,(R Z6905 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R Z7192 u82 82),(R u65 Z68 65)⟩,⟨Z1064,(R (R Z4742 u76 76) u102 102),Z1064,Z1064⟩,⟨Z2083,(R (R Z5372 u22 22) u86 86),Z2083,Z2083⟩,⟨(R u88 Z2903 88),Z6472,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3765,(R Z7296 u94 94),(R u15 Z308 15)⟩,⟨(R u74 Z1324 74),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2342,(R Z5676 u102 102),Z2342,Z2342⟩,⟨Z3086,Z6623,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4059 u22 22) u76 76) u86 86),Z7596,(R u79 Z556 79)⟩,⟨(R Z1495 u94 94),(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2531 113),(R Z5985 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3233 63),Z6777,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4310 u22 22) u86 86),(R Z7711 u94 94),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5259 u84 84) u102 102),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2712 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3378,Z6929,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R Z7229 u82 82),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),(R (R Z4785 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R (R Z5405 u22 22) u86 86),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u113 Z2953 113),(R Z6512 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z354,Z3826,Z7342,Z354⟩,⟨Z1387,(R Z4974 u76 76),Z1387,Z1387⟩,⟨(R Z2369 u42 42),Z5747,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3115,(R Z6679 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z645 79),(R Z4112 u76 76),(R Z7637 u94 94),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5135,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),Z6024,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3256 127),(R Z6824 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4448,Z7744,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1893,(R Z5303 u84 84),Z1893,Z1893⟩,⟨Z2767,Z6260,Z2767,Z2767⟩,⟨Z3454,(R Z6986 u94 94),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,Z7012,(R u1 Z15 1)⟩,⟨Z960,Z4628,(R Z7787 u108 108),Z960⟩,⟨Z1943,(R (R Z5334 u22 22) u86 86),Z1943,Z1943⟩,⟨(R u127 Z2837 127),Z6339,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3703,(R (R Z7252 u82 82) u108 108),(R u65 Z221 65)⟩,⟨Z1241,Z4892,Z1241,Z1241⟩,⟨Z2235,(R Z5512 u102 102),Z2235,Z2235⟩,⟨(R u106 Z3005 106),Z6559,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z426 1),Z3874,Z7422,(R u1 Z426 1)⟩,⟨Z1408,(R Z5030 u76 76),Z1408,Z1408⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5833,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),Z6719,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4202 u84 84),Z7676,(R u74 Z704 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z6080,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),(R Z6858 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R Z7175 u82 82),(R u65 Z32 65)⟩,⟨Z990,Z4708,(R Z7843 u108 108),Z990⟩,⟨Z2029,(R (R Z5355 u22 22) u86 86),Z2029,Z2029⟩,⟨(R (R Z2884 u24 24) u40 40),Z6444,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u22 22),Z3742,(R Z7281 u82 82),(R Z272 u22 22)⟩,⟨Z1290,(R (R Z4923 u76 76) u84 84),Z1290,Z1290⟩,⟨Z2313,Z5574,Z2313,Z2313⟩,⟨(R u127 Z3051 127),Z6595,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4000,(R Z7580 u94 94),(R u106 (R u74 Z504 74) 106)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5061 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2515 49),Z5890,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3211,(R Z6760 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4282 u22 22) u86 86),(R Z7694 u94 94),(R u79 Z744 79)⟩,⟨Z1783,(R Z5224 u84 84),Z1783,Z1783⟩,⟨Z2678,(R Z6188 u82 82),Z2678,Z2678⟩,⟨Z3327,(R Z6909 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R Z7215 u82 82),(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),(R Z4751 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2105 u42 42),(R (R (R Z5386 u22 22) u86 86) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2917 49),Z6483,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3774,Z7322,(R u15 Z320 15)⟩,⟨Z1343,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1343,Z1343⟩,⟨Z2347,Z5697,Z2347,Z2347⟩,⟨Z3092,(R Z6655 u108 108),Z3092,Z3092⟩⟩,⟨⟨Z585,(R Z4072 u76 76),Z7619,Z585⟩,⟨Z1501,(R (R Z5084 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u113 Z2535 113),Z5995,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3238 63),Z6783,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4340,(R (R Z7726 u94 94) u108 108),(R u15 Z764 15)⟩,⟨(R u100 Z1854 100),(R Z5267 u84 84),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2731 113),(R Z6224 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3394,Z6968,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z146,Z3649,(R Z7234 u82 82),Z146⟩,⟨Z1171,(R (R Z4791 u22 22) u86 86),Z1171,Z1171⟩,⟨(R u106 (R u74 Z2181 74) 106),(R (R Z5409 u22 22) u86 86),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z2961,(R Z6524 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3831,(R Z7349 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1392,(R (R Z4982 u76 76) u102 102),Z1392,Z1392⟩,⟨(R Z2374 u42 42),(R Z5791 u102 102),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R Z3121 u108 108),(R Z6688 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4125 u22 22) u86 86),(R Z7641 u94 94),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5144,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6036 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3260 127),Z6828,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4464,(R Z7754 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,(R Z5311 u84 84),Z1911,Z1911⟩,⟨(R Z2779 u22 22),Z6280,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3460,(R Z6990 u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,Z7025,(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z4644,Z7805,(R Z966 u84 84)⟩,⟨Z1977,(R (R Z5338 u22 22) u86 86),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6348,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R Z7256 u82 82),(R u65 Z232 65)⟩,⟨Z1262,Z4900,Z1262,Z1262⟩,⟨(R Z2240 u108 108),Z5536,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3009,Z6567,Z3009,Z3009⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3881,(R Z7429 u108 108),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1412,(R Z5035 u76 76),Z1412,Z1412⟩,⟨Z2454,Z5856,Z2454,Z2454⟩,⟨Z3182,Z6723,Z3182,Z3182⟩⟩,⟨⟨(R Z721 u94 94),(R Z4232 u84 84),(R Z7681 u108 108),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6087,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3297 127),(R Z6875 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R Z7179 u82 82),(R u1 Z38 1)⟩,⟨Z1023,Z4716,(R Z7848 u108 108),Z1023⟩,⟨(R u104 Z2064 104),(R (R Z5362 u22 22) u86 86),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u88 Z2889 88),Z6448,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z295 u102 102),Z3756,(R (R Z7285 u82 82) u108 108),(R Z295 u102 102)⟩,⟨Z1297,(R (R Z4931 u76 76) u84 84),Z1297,Z1297⟩,⟨Z2318,Z5595,Z2318,Z2318⟩,⟨(R u127 Z3062 127),Z6607,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4032,(R Z7587 u94 94),(R u15 Z518 15)⟩,⟨Z1464,(R Z5068 u84 84),Z1464,Z1464⟩,⟨(R u49 Z2520 49),Z5956,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3220,Z6764,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4294 u22 22) u86 86),(R (R Z7700 u94 94) u108 108),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),(R Z5230 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2685 100),(R Z6196 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3351,(R Z6914 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R Z7219 u82 82),(R u1 Z104 1)⟩,⟨Z1141,Z4767,Z1141,Z1141⟩,⟨(R u106 Z2112 106),(R (R Z5391 u22 22) u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2927 49),Z6492,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3799,Z7331,(R u79 Z335 79)⟩,⟨Z1366,(R (R (R Z4951 u22 22) u76 76) u86 86),Z1366,Z1366⟩,⟨Z2352,(R Z5723 u102 102),Z2352,Z2352⟩,⟨Z3096,Z6663,Z3096,Z3096⟩⟩,⟨⟨Z590,(R (R Z4086 u76 76) u102 102),(R Z7626 u108 108),Z590⟩,⟨Z1507,Z5104,Z1507,Z1507⟩,⟨(R u113 Z2540 113),Z6007,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3248 127),(R Z6807 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4364,(R Z7730 u94 94),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5281 u84 84) u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2739 113),(R Z6231 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3403,(R Z6977 u108 108),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z158,Z3665,(R (R Z7238 u82 82) u94 94),Z158⟩,⟨(R u88 Z1217 88),(R (R Z4796 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2191,(R (R Z5413 u22 22) u86 86),Z2191,Z2191⟩,⟨(R Z2986 u42 42),(R Z6532 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u88 Z382 88),Z3845,Z7354,(R u88 Z382 88)⟩,⟨Z1396,(R (R Z5003 u76 76) u102 102),Z1396,Z1396⟩,⟨(R u106 Z2381 106),(R Z5805 u102 102),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3125 63),Z6696,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4140,Z7646,(R u79 Z660 79)⟩,⟨Z1606,(R Z5161 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2573 113),Z6051,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3265 63),(R Z6833 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z879,Z4496,(R Z7759 u108 108),Z879⟩,⟨(R Z1919 u102 102),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2801 u86 86),Z6291,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3465,Z6995,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z7000,(R u1 Z5 1)⟩,⟨Z917,(R Z4592 u102 102),Z7766,Z917⟩,⟨Z1930,(R (R Z5325 u22 22) u86 86),Z1930,Z1930⟩,⟨Z2806,Z6312,Z2806,Z2806⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3682,(R (R Z7244 u82 82) u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4855,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2199,(R Z5422 u102 102),Z2199,Z2199⟩,⟨Z2992,Z6545,Z2992,Z2992⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3858,Z7375,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1401,(R Z5010 u76 76),Z1401,Z1401⟩,⟨(R u106 Z2393 106),(R Z5812 u102 102),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3151 127),Z6708,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z691,Z4176,Z7651,Z691⟩,⟨(R Z1631 u24 24),Z5183,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),Z6063,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3270 63),(R Z6838 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3536,(R Z7030 u108 108),(R u65 Z25 65)⟩,⟨Z974,Z4684,(R Z7810 u108 108),Z974⟩,⟨(R Z2001 u40 40),(R (R Z5346 u22 22) u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,Z6416,Z2859,Z2859⟩⟩,⟨⟨Z244,Z3730,(R (R Z7267 u82 82) u108 108),Z244⟩,⟨Z1282,(R (R Z4912 u76 76) u102 102),Z1282,Z1282⟩,⟨Z2261,(R Z5555 u102 102),Z2261,Z2261⟩,⟨(R u63 Z3024 63),Z6580,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,Z7451,(R u65 Z450 65)⟩,⟨Z1427,(R Z5050 u76 76),Z1427,Z1427⟩,⟨(R Z2479 u40 40),Z5863,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3197,(R Z6749 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4258 u22 22) u86 86),Z7686,(R u15 Z732 15)⟩,⟨(R Z1735 u36 36),(R (R (R Z5204 u22 22) u84 84) u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2652,Z6099,Z2652,Z2652⟩,⟨Z3318,Z6882,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R Z7186 u82 82),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),(R (R Z4734 u76 76) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5369 u22 22) u86 86),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u88 Z2898 88),Z6459,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z300,Z3762,(R Z7290 u82 82),Z300⟩,⟨(R Z1311 u10 10),(R (R (R Z4938 u22 22) u76 76) u86 86),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2338,Z5652,Z2338,Z2338⟩,⟨Z3079,Z6616,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4054 u76 76) u84 84),Z7593,(R u79 Z550 79)⟩,⟨Z1492,(R (R Z5074 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z5972,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3228 u94 94),(R Z6774 u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4304 u22 22) u86 86),(R (R Z7707 u94 94) u108 108),(R u79 Z755 79)⟩,⟨(R u100 Z1799 100),(R Z5245 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2705 49),(R Z6211 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3372,(R Z6921 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z7226 u82 82),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R Z4782 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2168 106),(R (R Z5396 u22 22) u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2946 113),(R Z6503 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3816,Z7339,(R u79 Z346 79)⟩,⟨Z1376,(R Z4968 u76 76),Z1376,Z1376⟩,⟨Z2363,Z5740,Z2363,Z2363⟩,⟨Z3108,Z6672,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z622 15),(R Z4104 u76 76),Z7632,(R u15 Z622 15)⟩,⟨Z1519,Z5124,Z1519,Z1519⟩,⟨(R u49 Z2545 49),Z6019,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3253 127),(R Z6818 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4422,Z7740,(R u79 Z793 79)⟩,⟨Z1875,(R Z5299 u84 84),Z1875,Z1875⟩,⟨Z2753,(R Z6252 u94 94),Z2753,Z2753⟩,⟨Z3437,(R Z6982 u94 94),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,Z7008,(R u1 Z9 1)⟩,⟨Z939,(R Z4612 u102 102),Z7774,Z939⟩,⟨Z1934,(R (R Z5329 u22 22) u86 86),Z1934,Z1934⟩,⟨(R u63 Z2815 63),(R Z6331 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3688,(R Z7248 u82 82),(R u1 Z201 1)⟩,⟨Z1235,(R Z4872 u102 102),Z1235,Z1235⟩,⟨Z2215,Z5497,Z2215,Z2215⟩,⟨Z3002,(R Z6552 u108 108),Z3002,Z3002⟩⟩,⟨⟨Z406,Z3864,Z7396,Z406⟩,⟨Z1405,(R (R Z5025 u76 76) u102 102),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5826,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),Z6715,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z696 u10 10),(R (R (R Z4189 u22 22) u84 84) u86 86),Z7663,(R Z696 u10 10)⟩,⟨Z1659,Z5190,Z1659,Z1659⟩,⟨(R u49 Z2610 49),Z6071,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3274 63),Z6846,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,Z7035,(R u65 Z29 65)⟩,⟨Z984,Z4696,Z7816,Z984⟩,⟨(R u104 Z2007 104),(R (R Z5351 u22 22) u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2881 u24 24),Z6436,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z262,Z3738,(R Z7271 u82 82),Z262⟩,⟨Z1287,(R Z4919 u76 76),Z1287,Z1287⟩,⟨(R Z2267 u36 36),Z5565,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3045 127),Z6588,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R (R Z3986 u22 22) u86 86),(R Z7573 u108 108),(R u106 (R u74 Z495 74) 106)⟩,⟨(R Z1443 u76 76),(R (R (R Z5057 u22 22) u84 84) u86 86),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2510 49),Z5869,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3201,(R Z6754 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4272 u22 22) u86 86),(R Z7691 u94 94),(R u15 Z741 15)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5208 u84 84),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R Z2668 u36 36),(R Z6183 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3324,(R (R Z6906 u82 82) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3602,(R (R Z7197 u82 82) u108 108),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1065,(R Z4745 u76 76),Z1065,Z1065⟩,⟨Z2096,(R (R (R Z5382 u22 22) u86 86) u102 102),Z2096,Z2096⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6474 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3767,Z7297,(R u15 Z309 15)⟩,⟨(R u74 Z1330 74),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2343,(R Z5678 u102 102),Z2343,Z2343⟩,⟨Z3087,Z6624,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4060 u22 22) u76 76) u86 86),Z7601,(R u79 Z557 79)⟩,⟨(R Z1496 u94 94),(R (R Z5080 u22 22) u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2532 113),(R Z5988 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3234 63),Z6778,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4312 u22 22) u86 86),(R Z7720 u94 94),(R u15 Z761 15)⟩,⟨(R u100 Z1848 100),(R Z5262 u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2717 49),(R Z6219 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3380,Z6930,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z7230 u82 82),(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),(R (R Z4786 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R (R Z5406 u22 22) u86 86),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u113 Z2955 113),(R (R Z6516 u94 94) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z364,Z3828,(R Z7343 u94 94),Z364⟩,⟨Z1388,(R Z4975 u76 76),Z1388,Z1388⟩,⟨(R Z2370 u42 42),Z5748,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3118 u108 108),(R Z6680 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4114 u76 76),(R (R Z7638 u94 94) u108 108),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5136,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6027,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3257 127),Z6825,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4456,Z7745,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1894,(R Z5306 u84 84),Z1894,Z1894⟩,⟨(R Z2776 u22 22),Z6264,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3455,(R (R Z6987 u94 94) u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3510,Z7013,(R u1 Z16 1)⟩,⟨Z961,Z4632,(R Z7788 u108 108),Z961⟩,⟨Z1944,(R (R Z5335 u22 22) u86 86),Z1944,Z1944⟩,⟨(R u127 Z2840 127),Z6340,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3704,(R Z7253 u82 82),(R u65 Z225 65)⟩,⟨Z1242,Z4894,Z1242,Z1242⟩,⟨(R Z2236 u108 108),Z5515,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3006,Z6560,Z3006,Z3006⟩⟩,⟨⟨(R Z429 u10 10),Z3875,(R Z7423 u94 94),(R Z429 u10 10)⟩,⟨Z1409,(R Z5031 u76 76),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5853,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),(R Z6720 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4206 u84 84),(R Z7678 u108 108),(R u74 Z708 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6081 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3294 127),Z6860,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R Z7176 u82 82),(R u65 Z34 65)⟩,⟨(R Z992 u24 24),Z4712,(R Z7844 u108 108),(R Z992 u24 24)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5359 u22 22) u86 86),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6445,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z3745,(R Z7282 u82 82),Z275⟩,⟨Z1292,(R (R Z4924 u76 76) u84 84),Z1292,Z1292⟩,⟨Z2314,Z5577,Z2314,Z2314⟩,⟨(R u127 Z3056 127),Z6596,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R Z4016 u102 102),(R (R Z7583 u94 94) u108 108),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1447,(R Z5062 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2516 49),(R Z5910 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3214,(R Z6761 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4284 u22 22) u86 86),(R Z7695 u94 94),(R u79 Z746 79)⟩,⟨(R Z1786 u36 36),(R (R Z5226 u84 84) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2679 100),(R (R Z6192 u82 82) u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3328,(R Z6911 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R (R Z7216 u82 82) u94 94),(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),(R (R Z4752 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2107 u42 42),(R (R (R Z5387 u22 22) u86 86) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2920 49),Z6484,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3793,Z7324,(R u79 Z328 79)⟩,⟨Z1355,(R (R (R Z4948 u22 22) u76 76) u86 86),Z1355,Z1355⟩,⟨Z2348,Z5704,Z2348,Z2348⟩,⟨Z3093,(R Z6656 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R Z586 u10 10),(R Z4074 u76 76),Z7622,(R Z586 u10 10)⟩,⟨Z1503,(R (R Z5085 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z5996,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),(R Z6788 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4348,(R Z7727 u94 94),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5277 u84 84) u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2732 113),(R Z6226 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3395,Z6970,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z147,Z3651,(R Z7235 u82 82),Z147⟩,⟨Z1174,(R (R Z4793 u22 22) u86 86),Z1174,Z1174⟩,⟨(R u106 (R u74 Z2182 74) 106),(R (R Z5410 u22 22) u86 86),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z2965,(R Z6527 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3832,(R Z7350 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1393,(R Z4989 u76 76),Z1393,Z1393⟩,⟨(R u106 Z2375 106),(R Z5792 u102 102),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3122 u108 108),Z6691,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4126 u22 22) u86 86),(R Z7642 u94 94),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5146,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z6039,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3261 127),(R Z6829 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4468,Z7756,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,(R Z5312 u84 84),Z1912,Z1912⟩,⟨Z2781,Z6283,Z2781,Z2781⟩,⟨Z3462,(R Z6991 u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z7026,(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z4648,Z7806,(R Z967 u84 84)⟩,⟨Z1989,(R (R Z5339 u22 22) u86 86),Z1989,Z1989⟩,⟨(R u127 Z2849 127),(R Z6408 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R Z7257 u82 82),(R u65 Z233 65)⟩,⟨Z1264,(R (R Z4904 u76 76) u84 84),Z1264,Z1264⟩,⟨Z2241,Z5538,Z2241,Z2241⟩,⟨(R u106 Z3010 106),Z6568,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3882,(R (R Z7439 u94 94) u108 108),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1413,(R Z5042 u76 76),Z1413,Z1413⟩,⟨(R Z2475 u40 40),Z5858,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3184,(R Z6726 u108 108),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z726 15),(R Z4246 u84 84),Z7682,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z6088,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3298 127),(R Z6876 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R Z7180 u82 82),(R u1 Z39 1)⟩,⟨Z1037,Z4720,Z7850,Z1037⟩,⟨(R u104 Z2065 104),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2891 104),(R Z6452 u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3758,(R (R Z7286 u82 82) u108 108),(R (R Z296 u86 86) u102 102)⟩,⟨Z1299,(R (R Z4933 u76 76) u84 84),Z1299,Z1299⟩,⟨Z2319,(R Z5599 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3063 127),Z6608,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4036,Z7588,(R u15 Z519 15)⟩,⟨Z1465,(R Z5069 u84 84),Z1465,Z1465⟩,⟨(R u49 Z2524 49),(R Z5963 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3224,Z6766,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4296 u22 22) u86 86),(R Z7701 u94 94),(R u79 Z750 79)⟩,⟨Z1791,(R Z5231 u84 84),Z1791,Z1791⟩,⟨(R u100 Z2687 100),(R Z6199 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3352,(R Z6915 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R Z7221 u82 82),(R u65 Z115 65)⟩,⟨Z1142,(R (R (R Z4768 u22 22) u84 84) u86 86),Z1142,Z1142⟩,⟨(R u106 Z2113 106),(R (R Z5392 u22 22) u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2930 49),(R Z6495 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3800,(R Z7332 u94 94),(R u79 Z340 79)⟩,⟨Z1369,(R Z4960 u76 76),Z1369,Z1369⟩,⟨Z2356,(R Z5724 u102 102),Z2356,Z2356⟩,⟨Z3097,Z6664,Z3097,Z3097⟩⟩,⟨⟨(R Z591 u10 10),(R (R Z4088 u76 76) u102 102),Z7627,(R Z591 u10 10)⟩,⟨Z1510,(R Z5106 u102 102),Z1510,Z1510⟩,⟨Z2541,(R Z6011 u108 108),Z2541,Z2541⟩,⟨(R u127 Z3249 127),Z6808,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4368,(R Z7731 u94 94),(R u79 Z786 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5283 u84 84) u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2743 113),(R Z6232 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3405,Z6978,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3668,(R (R Z7239 u82 82) u94 94),(R Z163 u36 36)⟩,⟨(R u88 Z1218 88),(R (R Z4797 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2192,(R (R Z5414 u22 22) u86 86),Z2192,Z2192⟩,⟨(R Z2988 u42 42),Z6535,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3847,Z7359,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1397,(R Z5004 u76 76),Z1397,Z1397⟩,⟨Z2384,(R Z5806 u102 102),Z2384,Z2384⟩,⟨(R u63 Z3127 63),Z6700,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,(R Z4156 u102 102),(R Z7647 u108 108),Z669⟩,⟨(R Z1627 u24 24),(R Z5163 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2575 113),Z6052,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3266 63),(R (R Z6834 u94 94) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z886 u22 22),Z4500,(R Z7761 u108 108),(R Z886 u22 22)⟩,⟨(R Z1920 u102 102),(R (R Z5319 u22 22) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6292,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3467,(R Z6996 u108 108),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,Z7001,(R u1 Z6 1)⟩,⟨Z922,(R Z4600 u102 102),Z7767,Z922⟩,⟨Z1931,(R (R Z5326 u22 22) u86 86),Z1931,Z1931⟩,⟨(R u63 Z2808 63),Z6315,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z194,Z3683,(R (R Z7245 u82 82) u94 94),Z194⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4857,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2204,Z5425,Z2204,Z2204⟩,⟨(R u106 Z2994 106),Z6547,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u88 Z396 88),Z3860,(R Z7389 u108 108),(R u88 Z396 88)⟩,⟨Z1402,(R Z5011 u76 76),Z1402,Z1402⟩,⟨(R Z2398 u102 102),(R Z5813 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3152 127),Z6711,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z693 u10 10),Z4180,(R Z7655 u108 108),(R Z693 u10 10)⟩,⟨(R u88 Z1649 88),Z5185,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2597 49),Z6064,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3271 63),Z6840,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3540,Z7031,(R u65 Z26 65)⟩,⟨Z978,Z4686,Z7812,Z978⟩,⟨(R Z2002 u40 40),(R (R Z5348 u22 22) u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2860,Z6420,Z2860,Z2860⟩⟩,⟨⟨Z247,Z3732,(R Z7268 u82 82),Z247⟩,⟨Z1283,(R Z4915 u76 76),Z1283,Z1283⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5556 u102 102),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3025 63),(R Z6583 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3911 u22 22) u86 86),(R Z7480 u108 108),(R u65 Z452 65)⟩,⟨Z1433,(R Z5052 u76 76),Z1433,Z1433⟩,⟨(R u104 Z2495 104),Z5864,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3198,(R Z6751 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4262 u22 22) u86 86),Z7687,(R u15 Z735 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5205 u22 22) u84 84) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2654,Z6100,Z2654,Z2654⟩,⟨Z3320,(R Z6901 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3591,(R Z7187 u82 82),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1048 u22 22),(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2076 104),(R (R Z5370 u22 22) u86 86),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u88 Z2900 88),Z6460,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3763,(R Z7291 u82 82),(R u15 Z302 15)⟩,⟨(R u74 Z1317 74),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2339,(R Z5654 u102 102),Z2339,Z2339⟩,⟨Z3082,Z6619,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4057 u22 22) u76 76) u86 86),Z7594,(R u79 Z551 79)⟩,⟨Z1493,(R (R Z5075 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2529 113),Z5979,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3229 u94 94),Z6775,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4306 u22 22) u86 86),(R Z7709 u94 94),(R u79 Z757 79)⟩,⟨(R u100 Z1800 100),(R Z5246 u84 84),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2706 49),(R Z6212 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3373,Z6922,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R (R Z7227 u82 82) u94 94),(R u65 Z127 65)⟩,⟨(R u88 Z1156 88),(R Z4783 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R (R Z5403 u22 22) u86 86),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u113 Z2947 113),(R Z6504 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,Z3817,Z7340,Z349⟩,⟨Z1377,(R (R Z4970 u76 76) u102 102),Z1377,Z1377⟩,⟨Z2364,Z5741,Z2364,Z2364⟩,⟨Z3110,(R Z6675 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z630 15),(R Z4106 u76 76),(R Z7633 u94 94),(R u15 Z630 15)⟩,⟨(R Z1522 u22 22),(R Z5129 u102 102),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2546 49),Z6020,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3254 127),Z6819,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4428,Z7742,(R u79 Z794 79)⟩,⟨Z1885,(R Z5301 u84 84),Z1885,Z1885⟩,⟨Z2755,Z6255,Z2755,Z2755⟩,⟨Z3451,(R Z6983 u94 94),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3501,Z7010,(R u1 Z10 1)⟩,⟨Z940,(R Z4616 u102 102),Z7775,Z940⟩,⟨Z1941,(R (R (R Z5331 u22 22) u86 86) u102 102),Z1941,Z1941⟩,⟨(R u63 Z2826 63),(R Z6332 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3697,(R Z7249 u82 82),(R u1 Z211 1)⟩,⟨Z1236,(R Z4875 u102 102),Z1236,Z1236⟩,⟨Z2229,Z5504,Z2229,Z2229⟩,⟨(R u106 Z3003 106),Z6555,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z421 1),Z3866,Z7413,(R u1 Z421 1)⟩,⟨Z1406,(R (R Z5027 u76 76) u102 102),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5828,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),Z6716,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z697 u10 10),(R (R (R Z4190 u22 22) u84 84) u86 86),Z7665,(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5191,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z6072,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),Z6847,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,Z7036,(R u65 Z30 65)⟩,⟨Z985,Z4700,Z7817,Z985⟩,⟨(R u104 Z2009 104),(R (R Z5352 u22 22) u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6439,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3739,(R (R Z7278 u82 82) u108 108),(R Z268 u22 22)⟩,⟨Z1288,(R Z4920 u76 76),Z1288,Z1288⟩,⟨Z2295,Z5572,Z2295,Z2295⟩,⟨(R u127 Z3049 127),Z6591,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u74 Z502 74),(R (R Z3988 u22 22) u86 86),Z7577,(R u74 Z502 74)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5059 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2511 49),Z5871,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3208,(R Z6756 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4278 u22 22) u86 86) u102 102),(R (R Z7692 u94 94) u108 108),(R u79 Z742 79)⟩,⟨Z1765,(R Z5222 u84 84),Z1765,Z1765⟩,⟨(R Z2670 u36 36),(R Z6184 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3325,(R Z6907 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R Z7199 u82 82),Z88⟩,⟨(R Z1070 u86 86),(R Z4747 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2102,(R (R (R Z5384 u22 22) u86 86) u102 102),Z2102,Z2102⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6476 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z315 15),Z3769,Z7304,(R u15 Z315 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2344,(R Z5679 u102 102),Z2344,Z2344⟩,⟨Z3088,Z6627,Z3088,Z3088⟩⟩,⟨⟨(R Z562 u76 76),(R Z4064 u76 76),Z7604,(R Z562 u76 76)⟩,⟨(R Z1497 u94 94),(R (R Z5082 u22 22) u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2533 113),Z5991,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3235 63),Z6781,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4320,(R Z7722 u94 94),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5264 u84 84),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2719 49),(R Z6220 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3392,(R Z6960 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z139,Z3645,(R Z7232 u82 82),Z139⟩,⟨(R u88 Z1162 88),(R (R Z4788 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2179 106),(R (R Z5407 u22 22) u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2956 113),(R Z6520 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3829,(R Z7345 u94 94),(R Z374 u24 24)⟩,⟨Z1389,(R Z4977 u76 76),Z1389,Z1389⟩,⟨(R Z2371 u42 42),Z5749,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3119,(R Z6683 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z647 79),(R Z4116 u76 76),(R Z7639 u94 94),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5139 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6028,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3258 127),Z6826,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4460,Z7746,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1896,(R Z5308 u84 84),Z1896,Z1896⟩,⟨(R Z2777 u22 22),Z6272,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3456,(R Z6988 u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,Z7014,(R u1 Z18 1)⟩,⟨(R Z964 u84 84),Z4636,(R Z7789 u108 108),(R Z964 u84 84)⟩,⟨(R Z1948 u40 40),(R (R Z5336 u22 22) u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2841 127),Z6344,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3706,(R Z7254 u82 82),(R u65 Z226 65)⟩,⟨Z1259,Z4897,Z1259,Z1259⟩,⟨(R Z2237 u108 108),Z5519,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u106 Z3007 106),Z6563,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3878,Z7424,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1410,(R Z5032 u76 76),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5854,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,Z6721,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z710 74),(R Z4222 u84 84),(R Z7679 u108 108),(R u74 Z710 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6083 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3295 127),Z6861,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R (R Z7177 u82 82) u94 94),Z35⟩,⟨(R Z995 u24 24),Z4713,(R Z7846 u108 108),(R Z995 u24 24)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5360 u22 22) u86 86),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2886,Z6446,Z2886,Z2886⟩⟩,⟨⟨Z284,Z3746,(R (R Z7283 u82 82) u108 108),Z284⟩,⟨Z1293,(R (R Z4926 u76 76) u84 84),Z1293,Z1293⟩,⟨Z2316,Z5580,Z2316,Z2316⟩,⟨(R u127 Z3057 127),Z6599,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u74 Z506 74) u76 76),Z4020,(R Z7584 u94 94),(R (R u74 Z506 74) u76 76)⟩,⟨Z1452,(R (R Z5064 u84 84) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2517 49),Z5950,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3215,(R Z6762 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4290 u22 22) u86 86),(R Z7696 u94 94),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),(R Z5227 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2681 100),(R Z6194 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3335,(R (R Z6912 u82 82) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,(R Z7217 u82 82),(R u1 Z101 1)⟩,⟨Z1075,(R Z4759 u102 102),Z1075,Z1075⟩,⟨(R Z2108 u42 42),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2921 49),Z6488,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3794,Z7329,(R u79 Z331 79)⟩,⟨Z1356,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1356,Z1356⟩,⟨Z2350,Z5707,Z2350,Z2350⟩,⟨Z3094,Z6659,Z3094,Z3094⟩⟩,⟨⟨(R Z587 u10 10),(R Z4076 u76 76),(R Z7623 u108 108),(R Z587 u10 10)⟩,⟨Z1504,(R (R Z5086 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z5999,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3244 63),Z6790,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4352,(R Z7728 u94 94),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5279 u84 84) u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2733 113),(R Z6227 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3397,Z6972,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z152,Z3661,(R Z7236 u82 82),Z152⟩,⟨Z1181,(R (R Z4794 u22 22) u86 86),Z1181,Z1181⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z5411 u22 22) u86 86),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2972,(R Z6528 u94 94),Z2972,Z2972⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3842,(R Z7351 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1394,(R Z4990 u76 76),Z1394,Z1394⟩,⟨Z2377,(R Z5802 u102 102),Z2377,Z2377⟩,⟨(R Z3123 u108 108),Z6692,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4127 u22 22) u86 86),Z7643,(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5159 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z6040,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3262 127),(R Z6830 u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4470,Z7757,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1917,(R (R Z5313 u22 22) u86 86),Z1917,Z1917⟩,⟨Z2790,Z6284,Z2790,Z2790⟩,⟨Z3463,Z6992,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R Z7027 u108 108),(R u65 Z22 65)⟩,⟨Z969,Z4676,Z7807,Z969⟩,⟨Z1990,(R (R Z5341 u22 22) u86 86),Z1990,Z1990⟩,⟨(R u127 Z2850 127),Z6409,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3725,(R Z7259 u82 82),(R u65 Z237 65)⟩,⟨Z1265,(R (R (R Z4905 u22 22) u76 76) u86 86),Z1265,Z1265⟩,⟨Z2248,Z5540,Z2248,Z2248⟩,⟨(R u106 Z3011 106),Z6571,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R Z7441 u94 94),(R u65 Z446 65)⟩,⟨Z1414,(R Z5046 u76 76),Z1414,Z1414⟩,⟨(R Z2476 u40 40),Z5859,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3194,Z6728,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z728 15),(R Z4250 u84 84),Z7683,(R u15 Z728 15)⟩,⟨Z1712,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z6092,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3299 127),(R Z6877 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3577,(R (R Z7183 u82 82) u108 108),(R u1 Z41 1)⟩,⟨Z1038,Z4724,Z7852,Z1038⟩,⟨(R u104 Z2066 104),(R (R Z5365 u22 22) u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u88 Z2892 88),Z6453,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3759,(R Z7287 u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨Z1301,(R (R Z4935 u76 76) u84 84),Z1301,Z1301⟩,⟨Z2326,Z5606,Z2326,Z2326⟩,⟨Z3068,(R Z6611 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z524 15),Z4044,Z7589,(R u15 Z524 15)⟩,⟨Z1470,(R Z5070 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R Z5964 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3225 u94 94),Z6767,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4298 u22 22) u86 86),(R Z7702 u94 94),(R u79 Z751 79)⟩,⟨(R u100 Z1796 100),(R Z5234 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2690 100),(R Z6200 u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3353,(R Z6916 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R (R Z7222 u82 82) u108 108),(R u65 Z116 65)⟩,⟨Z1145,(R Z4771 u84 84),Z1145,Z1145⟩,⟨(R u106 Z2115 106),(R (R Z5393 u22 22) u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2932 49),(R Z6496 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3810,Z7333,(R u79 Z341 79)⟩,⟨Z1370,(R Z4962 u76 76),Z1370,Z1370⟩,⟨Z2357,Z5726,Z2357,Z2357⟩,⟨Z3099,Z6667,Z3099,Z3099⟩⟩,⟨⟨Z618,(R Z4092 u76 76),Z7629,Z618⟩,⟨Z1512,Z5110,Z1512,Z1512⟩,⟨(R u49 Z2542 49),(R Z6012 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),Z6815,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4400,Z7733,(R u79 Z787 79)⟩,⟨Z1871,(R (R Z5284 u84 84) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z6236,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3432,Z6979,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3670,(R (R Z7240 u82 82) u94 94),(R Z164 u36 36)⟩,⟨(R u88 Z1228 88),(R (R Z4798 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2193,(R (R Z5415 u22 22) u86 86),Z2193,Z2193⟩,⟨(R Z2989 u42 42),Z6536,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u88 Z391 88),Z3848,Z7360,(R u88 Z391 88)⟩,⟨Z1398,(R Z5006 u76 76),Z1398,Z1398⟩,⟨(R u106 Z2386 106),(R Z5807 u102 102),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3128 63),Z6703,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,Z4160,Z7648,Z671⟩,⟨(R Z1628 u24 24),(R Z5164 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2593 u82 82),Z6055,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3267 63),(R Z6835 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z887 u22 22),Z4506,(R Z7762 u108 108),(R Z887 u22 22)⟩,⟨(R Z1922 u102 102),(R (R Z5321 u22 22) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6300,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3488,Z6997,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36734 ok36734)
