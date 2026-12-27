import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s16782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837768490630152232) (lf 57349) (lf 57349)) (node (lf 102816619585683) (lf 1004406083345154104) (lf 102816619585683) (lf 102816619585683)) (lf 1908965) (lf 89620398735384)) (node (node (lf 85771571773572) (lf 1135009369000722476) (lf 85771571773572) (lf 85771571773572)) (node (lf 101717040857240) (lf 891787497708224520) (lf 101717040857240) (lf 101717040857240)) (lf 2040051) (lf 112161125400640)) (node (node (lf 6107389979) (lf 927843783054721082) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 846770194608521258) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 14020102025498287898684) (lf 981863890047156240)) (node (node (lf 30239724216359) (lf 122606552645652) (lf 30239724216359) (lf 30239724216359)) (lf 925713) (lf 3195187) (lf 981870486713860124))) (node (node (node (lf 2483200005) (lf 6442975272) (lf 2483200005) (lf 2483200005)) (node (lf 103916265447603) (lf 14965948484) (lf 103916265447603) (lf 103916265447603)) (lf 1908841) (lf 102265520603176)) (node (node (lf 9731956873) (lf 113256140750892) (lf 9731956873) (lf 9731956873)) (node (lf 138001260109995) (lf 1044943972181000212) (lf 138001260109995) (lf 138001260109995)) (lf 2023543) (lf 119857706958938)) (node (node (lf 270363) (lf 1080977167783411776) (lf 270363) (lf 270363)) (node (lf 7047012421) (lf 8560181064089500958776) (lf 7047012421) (lf 7047012421)) (lf 2056415) (lf 918817891967893528)) (node (node (lf 31338833174537) (lf 12818677780) (lf 31338833174537) (lf 31338833174537)) (lf 104576584825608357357895706) (lf 3178821) (lf 6715425576528734748700))) (node (node (node (lf 13355901063) (lf 131948912312360) (lf 13355901063) (lf 13355901063)) (node (lf 100617327796375) (lf 6125057697579801018376) (lf 100617327796375) (lf 100617327796375)) (lf 16846250155) (lf 117658683621420)) (node (node (lf 10182836931263069331474) (lf 6863008549512073887796) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 33539064438813) (lf 7305739405685070168100) (lf 33539064438813) (lf 33539064438813)) (lf 13872528070710259417144) (lf 79169132494864)) (node (node (lf 1826967) (lf 1080976068271931468) (lf 1826967) (lf 1826967)) (lf 8634004080183119200394) (lf 17249050873) (lf 810731500105793560)) (node (node (lf 1053944578863022218) (lf 1044957720103157796) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 794719) (lf 3342691) (lf 927827290380304412))) (node (node (node (lf 1171595) (lf 1135006070465789996) (lf 1171595) (lf 1171595)) (node (lf 66524279136297) (lf 6789167505832317108232) (lf 66524279136297) (lf 66524279136297)) (lf 16040943791) (lf 927840490224205876)) (node (node (lf 14429905047) (lf 9150566944242804670516) (lf 14429905047) (lf 14429905047)) (node (lf 139100905971869) (lf 765703203366191142) (lf 139100905971869) (lf 139100905971869)) (lf 8389615675) (lf 7600878292670588829712)) (node (node (lf 417827) (lf 1004392885984198664) (lf 417827) (lf 417827)) (lf 6510207053) (lf 3490079) (lf 1116976278525181976)) (node (node (lf 11745452175) (lf 105014769631274) (lf 11745452175) (lf 11745452175)) (lf 1925349) (lf 3359103) (lf 1080949679992864796)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135006070465789992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8929061900174174208146) (lf 1004413779926663224) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7047274535) (lf 783715955829489692)) (node (node (lf 112160656195716) (lf 119852807749676) (lf 112160656195716) (lf 112160656195716)) (node (lf 136351858458776) (lf 891787499184635912) (lf 136351858458776) (lf 136351858458776)) (lf 1990837) (lf 131952334995520)) (node (node (lf 14698127515) (lf 1135009369000771642) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 93464662933546) (lf 1630403) (lf 1630403)) (lf 1056891) (lf 1134986279256850448)) (node (node (lf 88859811084653856798556166) (lf 105015708942356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16577650887) (lf 3359031) (lf 1134992876326158364))) (node (node (node (lf 11074084997) (lf 927853678659469352) (lf 11074084997) (lf 11074084997)) (node (lf 103916265447589) (lf 14966161476) (lf 103916265447589) (lf 103916265447589)) (lf 136905372803301) (lf 119857706909736)) (node (node (lf 1187977) (lf 131948912312364) (lf 1187977) (lf 1187977)) (node (lf 9224227824150620029098) (lf 6936723459416915230756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16712130803) (lf 1135039058432458864)) (node (node (lf 86441664369572614215221262) (lf 1117024657037197376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047012361) (lf 8560181066288524214332) (lf 7047012361) (lf 7047012361)) (lf 1958111) (lf 1116976278524985368)) (node (node (lf 57728185999397) (lf 860288694903832612) (lf 57728185999397) (lf 57728185999397)) (lf 1126021967331803290) (lf 3162443) (lf 8043591149838238384156))) (node (node (node (lf 22541666230281) (lf 1135039055815114792) (lf 22541666230281) (lf 22541666230281)) (node (lf 9076653869361651925142) (lf 738665110243147784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 62129722466349) (lf 136350381572140)) (node (node (lf 1237015) (lf 9150422829054728552500) (lf 1237015) (lf 1237015)) (node (lf 35738221977629) (lf 846766896073637924) (lf 35738221977629) (lf 35738221977629)) (lf 16712130793) (lf 1080943082922639376)) (node (node (lf 6509830173) (lf 9298239989218691383372) (lf 6509830173) (lf 6509830173)) (lf 6241755211) (lf 3162371) (lf 9297969744653746339864)) (node (node (lf 59927477723179) (lf 860288695038050342) (lf 59927477723179) (lf 59927477723179)) (lf 1827035) (lf 3252619) (lf 1134992876326354972))) (node (node (node (lf 11476787339) (lf 927841584031383596) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023605) (lf 765686709618032648) (lf 66524816023605) (lf 66524816023605)) (lf 1974385) (lf 927841589735833654)) (node (node (lf 10330428896601853558792) (lf 9298276004821570879540) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138551150149788) (lf 828753598149492774) (lf 138551150149788) (lf 138551150149788)) (lf 16980599003) (lf 927820693310537744)) (node (node (lf 1466531) (lf 1004400582565707784) (lf 1466531) (lf 1466531)) (lf 925775) (lf 3309861) (lf 8855355973274968883224)) (node (node (lf 16174669969) (lf 1004403883919212594) (lf 16174669969) (lf 16174669969)) (lf 1990887) (lf 89619861700624) (lf 98959536521256)))) (node (node (node (node (lf 1335429) (lf 100062001020968) (lf 1335429) (lf 1335429)) (node (lf 31339638579221) (lf 1044940129259290680) (lf 31339638579221) (lf 31339638579221)) (lf 15638257863) (lf 927831143905607708)) (node (node (lf 11745239183) (lf 138546787123244) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550665754) (lf 74774039199752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2040037) (lf 112161125564492)) (node (node (lf 8043618171440365453450) (lf 1116994970223116346) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 1044928579286925354) (lf 127008023109831) (lf 127008023109831)) (lf 115457138689183988937637950) (lf 8043483061248158040088)) (node (node (lf 127005338427527) (lf 12818350100) (lf 127005338427527) (lf 127005338427527)) (lf 2040023) (lf 3350935) (lf 918820090991181852))) (node (node (node (lf 4765048839) (lf 1117004865827602472) (lf 4765048839) (lf 4765048839)) (node (lf 846777897163571364) (lf 122609103372362) (lf 846777897163571364) (lf 846777897163571364)) (lf 136355549880550) (lf 138549404860456)) (node (node (lf 1812111379) (lf 1135039055815114796) (lf 1812111379) (lf 1812111379)) (node (lf 1548349) (lf 747687705345048612) (lf 1548349) (lf 1548349)) (lf 16577880247) (lf 9150269686876188377104)) (node (node (lf 1564833) (lf 8855365009061525962828) (lf 1564833) (lf 1564833)) (node (lf 860169) (lf 1044943972181000260) (lf 860169) (lf 860169)) (lf 8658067577) (lf 837753097467297816)) (node (node (lf 1400875) (lf 105014366863396) (lf 1400875) (lf 1400875)) (lf 68725718605901) (lf 3391835) (lf 819740898383806492))) (node (node (node (lf 84122371432581) (lf 95663954444332) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737953558581) (lf 738665112927502344) (lf 35737953558581) (lf 35737953558581)) (lf 110016824881924623227781164) (lf 95668450885678)) (node (node (lf 10268893331) (lf 1135006070465888308) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311901) (lf 1044925280483311652) (lf 68723839311901) (lf 68723839311901)) (lf 16712016057) (lf 918813493921415184)) (node (node (lf 6510092321) (lf 9150666037728258162766) (lf 6510092321) (lf 6510092321)) (lf 59929625468997) (lf 3277077) (lf 8855256894083166552088)) (node (node (lf 1351139265865949220) (lf 105014501195814) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 6510321697) (lf 3506553) (lf 918820092333621276))) (node (node (node (lf 13624500363) (lf 1116992771199516716) (lf 13624500363) (lf 13624500363)) (node (lf 35737953443865) (lf 6936804508817045258248) (lf 35737953443865) (lf 35737953443865)) (lf 140753663541480) (lf 102265520652346)) (node (node (lf 12416393367) (lf 100062001102902) (lf 12416393367) (lf 12416393367)) (node (lf 516143) (lf 1044926379994939430) (lf 516143) (lf 516143)) (lf 16846250203) (lf 7896125277042280857616)) (node (node (lf 88255274378863047984037892) (lf 122604673859592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7583948817) (lf 3424553) (lf 9298140881439586730008)) (node (node (lf 1966224) (lf 1004413779524010034) (lf 1966224) (lf 1966224)) (lf 1990819) (lf 89619862126608) (lf 112155286667304)))) (node (node (node (node (lf 1204363) (lf 102261024309288) (lf 1204363) (lf 1204363)) (node (lf 33538930286629) (lf 105015977672764) (lf 33538930286629) (lf 33538930286629)) (lf 16577781959) (lf 1134996726765027356)) (node (node (lf 11745222791) (lf 112156629106732) (lf 11745222791) (lf 11745222791)) (node (lf 103916399583387) (lf 1044938474622779412) (lf 103916399583387) (lf 103916399583387)) (lf 16980418741) (lf 113260637192270)) (node (node (lf 10478164998020239958042) (lf 1080976068271767616) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1035941177349128326) (lf 846777892263657528) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2105567) (lf 83565836828696)) (node (node (lf 1035927981061849222) (lf 14965948436) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16644751512) (lf 3473729) (lf 85768349777948))) (node (node (node (lf 13355786375) (lf 119853210615848) (lf 13355786375) (lf 13355786375)) (node (lf 101717107957911) (lf 127558314950748) (lf 101717107957911) (lf 101717107957911)) (lf 7315742763) (lf 102265520603180)) (node (node (lf 12013723795) (lf 819750796135940142) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 8560054952304818077732) (lf 68723839311931) (lf 68723839311931)) (lf 9150697582724241866934) (lf 702640713149677584)) (node (node (lf 1564827) (lf 8855401037858544992332) (lf 1564827) (lf 1564827)) (node (lf 129206509478091) (lf 7248511044) (lf 129206509478091) (lf 129206509478091)) (lf 8658034801) (lf 83569326522392)) (node (node (lf 129205167055019) (lf 105014366978084) (lf 129205167055019) (lf 129205167055019)) (lf 53332555702301) (lf 3408225) (lf 8855274910680699322396))) (node (node (node (lf 83572548509830) (lf 981883680853491756) (lf 83572548509830) (lf 83572548509830)) (node (lf 35737953558569) (lf 747672309497905160) (lf 35737953558569) (lf 35737953558569)) (lf 16175194343) (lf 95668451147822)) (node (node (lf 12282159251) (lf 8855355988668131672116) (lf 12282159251) (lf 12282159251)) (node (lf 68723570745373) (lf 1044925280752042020) (lf 68723570745373) (lf 68723570745373)) (lf 17249018041) (lf 1116971880478507024)) (node (node (lf 88521156264080) (lf 122609103093823) (lf 88521156264080) (lf 88521156264080)) (lf 999912930287337614) (lf 3490073) (lf 918817891968090136)) (node (node (lf 11142112669538808283150) (lf 860285396771553322) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 942181) (lf 3391869) (lf 927827291588378652))) (node (node (node (lf 10537279621) (lf 927843783054671916) (lf 10537279621) (lf 10537279621)) (node (lf 101717107974297) (lf 846751501300236296) (lf 101717107974297) (lf 101717107974297)) (lf 1990835) (lf 102265520914490)) (node (node (lf 828750302635278472) (lf 918834385984782390) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11806208975238779568160) (lf 6936804527508742930474) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 2072701) (lf 9298077826646756917264)) (node (node (lf 125356406513826) (lf 1044940126038065160) (lf 125356406513826) (lf 125356406513826)) (lf 7584096333) (lf 3359023) (lf 85764860084252)) (node (node (lf 92487031319405306755432466) (lf 1044940128856637490) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 7047258149) (lf 89620398571544) (lf 131948911886376))))) (node (node (node (node (node (lf 90117) (lf 98960341893160) (lf 90117) (lf 90117)) (node (lf 133603213631667) (lf 105015709040696) (lf 133603213631667) (lf 133603213631667)) (lf 15638241445) (lf 89620398997528)) (node (node (lf 112159850840196) (lf 112155286831148) (lf 112159850840196) (lf 112159850840196)) (node (lf 136351858475188) (lf 74772965261320) (lf 136351858475188) (lf 136351858475188)) (lf 16712097973) (lf 113260637044800)) (node (node (lf 10537361555) (lf 102261024358458) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 8560136020396645777450) (lf 565315) (lf 565315)) (lf 16980598973) (lf 9298140877041540218896)) (node (node (lf 30239724199943) (lf 105014500835348) (lf 30239724199943) (lf 30239724199943)) (lf 7584096273) (lf 3227955) (lf 85768349745180))) (node (node (node (lf 4630683653) (lf 131948912050216) (lf 4630683653) (lf 4630683653)) (node (lf 12416622771) (lf 14966030404) (lf 12416622771) (lf 12416622771)) (lf 7584161833) (lf 10939269160)) (node (node (lf 1187983) (lf 1117005965339246636) (lf 1187983) (lf 1187983)) (node (lf 138001260109979) (lf 127550597431316) (lf 138001260109979) (lf 138001260109979)) (lf 8121147479) (lf 131952334995552)) (node (node (lf 270359) (lf 131948912312384) (lf 270359) (lf 270359)) (node (lf 4765294601) (lf 891816085010546748) (lf 4765294601) (lf 4765294601)) (lf 2056383) (lf 927825091356852248)) (node (node (lf 57728185999399) (lf 860278799299035172) (lf 57728185999399) (lf 57728185999399)) (lf 138003407790235) (lf 3227973) (lf 6862999529118679597084))) (node (node (node (lf 13356032135) (lf 136347495694376) (lf 13356032135) (lf 13356032135)) (node (lf 135801968418967) (lf 6272631650169745866760) (lf 135801968418967) (lf 135801968418967)) (lf 15772246187) (lf 119857706909740)) (node (node (lf 10182836929063844724740) (lf 819754092523339828) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860077) (lf 8560118002699601379364) (lf 68723570860077) (lf 68723570860077)) (lf 1693423836756508728) (lf 918813493921382416)) (node (node (lf 8191210140627507527822) (lf 1117004865827766348) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 8634058123378647646346) (lf 17249050865) (lf 7527082313574408159256)) (node (node (lf 8633913991695749628042) (lf 105014367191076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 778331) (lf 3244397) (lf 85768349941788))) (node (node (node (lf 1269899) (lf 837769590141796396) (lf 1269899) (lf 1269899)) (node (lf 66524279136281) (lf 6936741458422261956616) (lf 66524279136281) (lf 66524279136281)) (lf 16040911055) (lf 98966986031156)) (node (node (lf 1253401) (lf 1080962874132398132) (lf 1253401) (lf 1253401)) (node (lf 103916332548252) (lf 6936777503711955402790) (lf 103916332548252) (lf 103916332548252)) (lf 8255135803) (lf 819734303461523472)) (node (node (lf 1351843) (lf 860278797419986952) (lf 1351843) (lf 1351843)) (lf 7583948877) (lf 3178789) (lf 1134990677303099416)) (node (node (lf 16040452267) (lf 105014769713194) (lf 16040452267) (lf 16040452267)) (lf 1990885) (lf 3383707) (lf 1134992876326617116)))) (node (node (node (node (lf 1106053) (lf 100059853537320) (lf 1106053) (lf 1106053)) (node (lf 8929061901273685835922) (lf 105015709155384) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 6912794663) (lf 819744752848519196)) (node (node (lf 3154255887) (lf 6442975276) (lf 3154255887) (lf 3154255887)) (node (lf 33539064487979) (lf 8560181037701221892104) (lf 33539064487979) (lf 33539064487979)) (lf 16980582629) (lf 138549404860480)) (node (node (lf 12550627475) (lf 918836585008037946) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1044928579018194986) (lf 1663171) (lf 1663171)) (lf 1056887) (lf 702645107438092312)) (node (node (lf 88859811120682653817520134) (lf 122607894986772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14430036119) (lf 3506487) (lf 810733698323677212))) (node (node (node (lf 1351813) (lf 981896874993221672) (lf 1351813) (lf 1351813)) (node (lf 12685090997) (lf 122608834805830) (lf 12685090997) (lf 12685090997)) (lf 1117024664621465828) (lf 10939531304)) (node (node (lf 1319057) (lf 136347495694380) (lf 1319057) (lf 1319057)) (node (lf 9224227824150620029082) (lf 747687702660694052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16712130791) (lf 684626310882066448)) (node (node (lf 1319067) (lf 1135043453861691456) (lf 1319067) (lf 1319067)) (node (lf 860229) (lf 103361341521980) (lf 860229) (lf 860229)) (lf 1958079) (lf 1134990677302902808)) (node (node (lf 57727112224777) (lf 1004403882979688484) (lf 57727112224777) (lf 57727112224777)) (lf 53332555817037) (lf 3162451) (lf 810733701276532764))) (node (node (node (lf 2751668233) (lf 1135043453861691432) (lf 2751668233) (lf 2751668233)) (node (lf 9076653869361651826838) (lf 7305649318299359805448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 68726792233005) (lf 138549404860460)) (node (node (lf 3691192343) (lf 9297996781644673400884) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311925) (lf 8560136017098110894116) (lf 68723839311925) (lf 68723839311925)) (lf 136905775456441) (lf 1116971880478474256)) (node (node (lf 4362346521) (lf 1080977167783559246) (lf 4362346521) (lf 4362346521)) (lf 59928551710789) (lf 3285391) (lf 819738699360550936)) (node (node (lf 59927477723173) (lf 860290894061338662) (lf 59927477723173) (lf 59927477723173)) (lf 1827031) (lf 3375481) (lf 7600977378459460927516))) (node (node (node (lf 13624270987) (lf 981884780365135916) (lf 13624270987) (lf 13624270987)) (node (lf 31339638497305) (lf 8560054936911655288840) (lf 31339638497305) (lf 31339638497305)) (lf 7584194665) (lf 981884785264377910)) (node (node (lf 10330428900450345598984) (lf 837769592691966006) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 532543) (lf 846767995585265702) (lf 532543) (lf 532543)) (lf 16980598971) (lf 79171280175120)) (node (node (lf 1351717) (lf 860288693024784392) (lf 1351717) (lf 1351717)) (lf 647185) (lf 3326245) (lf 9150503878454858579992)) (node (node (lf 1425552) (lf 860290894866645042) (lf 1425552) (lf 1425552)) (lf 1892515) (lf 837759150552727568) (lf 100059182366760)))) (node (node (node (node (lf 1138823) (lf 1080963973643681832) (lf 1138823) (lf 1138823)) (node (lf 33538661834789) (lf 1044957721445335096) (lf 33538661834789) (lf 33538661834789)) (lf 15638257831) (lf 981874339434151964)) (node (node (lf 13892722831) (lf 927853678659469356) (lf 13892722831) (lf 13892722831)) (node (lf 94905178124558541550600218) (lf 1044909887589253128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16711983285) (lf 112163273048140)) (node (node (lf 1286173) (lf 927853678659469376) (lf 1286173) (lf 1286173)) (node (lf 118211393151111) (lf 97862709444658) (lf 118211393151111) (lf 118211393151111)) (lf 2105595) (lf 702645111196188696)) (node (node (lf 819750800901554310) (lf 14965833748) (lf 819750800901554310) (lf 819750800901554310)) (lf 1761433) (lf 3375425) (lf 927827290380140572))) (node (node (node (lf 9597689991) (lf 1135019264605519912) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 12818546770) (lf 1499191) (lf 1499191)) (lf 136355549880548) (lf 95668450738220)) (node (node (lf 3422724115) (lf 1135043453861691436) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026805) (lf 6789167521225479897124) (lf 35738222026805) (lf 35738222026805)) (lf 16577781975) (lf 702640709660016656)) (node (node (lf 1826977) (lf 9150512914241415659596) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 108858899480644) (lf 1663051) (lf 1663051)) (lf 8658067569) (lf 83567179038744)) (node (node (lf 32438747504683) (lf 122606552907812) (lf 32438747504683) (lf 32438747504683)) (lf 51133398229021) (lf 3490139) (lf 837755296893321244))) (node (node (node (lf 684626317392527492) (lf 819754091852234796) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339772813353) (lf 6272640657369000624136) (lf 31339772813353) (lf 31339772813353)) (lf 7584211023) (lf 918829992434565166)) (node (node (lf 10268893319) (lf 7600977391653600460852) (lf 10268893319) (lf 10268893319)) (node (lf 33538661785629) (lf 90167201792036) (lf 33538661785629) (lf 33538661785629)) (lf 2039993) (lf 927820693310373904)) (node (node (lf 10805813401) (lf 9298239990318203011150) (lf 10805813401) (lf 10805813401)) (lf 1679562) (lf 3293461) (lf 9150404799263056248856)) (node (node (lf 1433647) (lf 105014501277734) (lf 1433647) (lf 1433647)) (lf 12987084341976450695200) (lf 3539321) (lf 8855355975473992138780))) (node (node (node (lf 10537279627) (lf 1135007169977434156) (lf 10537279627) (lf 10537279627)) (node (lf 66524816023593) (lf 828737102790721544) (lf 66524816023593) (lf 66524816023593)) (lf 7718199347) (lf 918836589504331834)) (node (node (lf 10805780617) (lf 1080963973643763766) (lf 10805780617) (lf 10805780617)) (node (lf 1564859) (lf 8560181054193896308774) (lf 1564859) (lf 1564859)) (lf 16846250171) (lf 8043699229632225706000)) (node (node (lf 88255274414891845003001860) (lf 1004411577682149384) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 794701) (lf 3244331) (lf 1116976278525444120)) (node (node (lf 1466419) (lf 105015306502194) (lf 1466419) (lf 1466419)) (lf 8929278100447367282850) (lf 107212048171024) (lf 113254932512808)))) (node (node (node (node (lf 1335435) (lf 112155286831144) (lf 1335435) (lf 1335435)) (node (lf 33538930286613) (lf 1044957721713770556) (lf 33538930286613) (lf 33538930286613)) (lf 16577781927) (lf 10939105320)) (node (node (lf 13892706439) (lf 1080976068271767596) (lf 13892706439) (lf 13892706439)) (node (lf 138001394393259) (lf 108856349327380) (lf 138001394393259) (lf 138001394393259)) (lf 2072757) (lf 113262784675918)) (node (node (lf 12684861595) (lf 1117004865827602496) (lf 12684861595) (lf 12684861595)) (node (lf 1035945575395639430) (lf 891813885987291192) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2105535) (lf 810731499300388888)) (node (node (lf 31338833174565) (lf 12818546708) (lf 31338833174565) (lf 31338833174565)) (lf 1794139) (lf 3506497) (lf 1080949679992438812))) (node (node (node (lf 11208351879) (lf 1080983764853276712) (lf 11208351879) (lf 11208351879)) (node (lf 101717107859607) (lf 127558314983528) (lf 101717107859607) (lf 101717107859607)) (lf 16040943819) (lf 10939269164)) (node (node (lf 12013756563) (lf 1135002771931004974) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504365) (lf 6936777502612443775012) (lf 33539064504365) (lf 33539064504365)) (lf 2039929) (lf 9297861653864642740240)) (node (node (lf 1826971) (lf 981896875395989580) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 127550597431364) (lf 129207314800843) (lf 129207314800843)) (lf 8658034785) (lf 1080947480969183256)) (node (node (lf 837765199679471754) (lf 122606553022500) (lf 837765199679471754) (lf 837765199679471754)) (lf 68725987057693) (lf 3440993) (lf 9150422815860589019164))) (node (node (node (lf 83572548509828) (lf 98962489376812) (lf 83572548509828) (lf 83572548509828)) (node (lf 35737953558553) (lf 747672311108517896) (lf 35737953558553) (lf 35737953558553)) (lf 16175194319) (lf 1135002774548742190)) (node (node (lf 14429642899) (lf 9150503893848021368884) (lf 14429642899) (lf 14429642899)) (node (lf 103916399665309) (lf 6789167522324991524902) (lf 103916399665309) (lf 103916399665309)) (lf 16712016057) (lf 6715398548333900709904)) (node (node (lf 303139) (lf 105012487421960) (lf 303139) (lf 303139)) (lf 1071978770998050958) (lf 3391773) (lf 927825091357048856)) (node (node (lf 11142328850567594852366) (lf 1004403883382341674) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 942183) (lf 3416479) (lf 8855364982673246896156))) (node (node (node (lf 13758505093) (lf 102261024309292) (lf 13758505093) (lf 13758505093)) (node (lf 136901614297269) (lf 7305757404690416893960) (lf 136901614297269) (lf 136901614297269)) (lf 16577880243) (lf 1080966176089964602)) (node (node (lf 1269787) (lf 9150503894947532996662) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 828755794488393770) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 68726792364093) (lf 927820694518611984)) (node (node (lf 125355399856260) (lf 1044957718224109576) (lf 125355399856260) (lf 125355399856260)) (lf 6510190609) (lf 3408175) (lf 819740897712603164)) (node (node (lf 102816619602099) (lf 1044957721042681906) (lf 102816619602099) (lf 102816619602099)) (lf 7315693637) (lf 107212584615960) (lf 136347495268392))))) (node (node (node (node (node (lf 155653) (lf 963869282075574312) (lf 155653) (lf 155653)) (node (lf 8929061901273753084066) (lf 122607895085112) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1876133) (lf 89620666974236)) (node (node (lf 112160656195722) (lf 113254932676652) (lf 112160656195722) (lf 112160656195722)) (node (lf 1116994424628740248) (lf 1044909887320522760) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 2072819) (lf 119857706909760)) (node (node (lf 10537361547) (lf 1080966172667019322) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 846770195682263082) (lf 614467) (lf 614467)) (lf 17249050813) (lf 1080943082923098128)) (node (node (lf 56628540203047) (lf 105014769303572) (lf 56628540203047) (lf 56628540203047)) (lf 12470512453668770955282) (lf 3277107) (lf 1080949679992406044))) (node (node (node (lf 4630814725) (lf 136347495432232) (lf 4630814725) (lf 4630814725)) (node (lf 12685058227) (lf 127558314950724) (lf 12685058227) (lf 12685058227)) (lf 8121032745) (lf 112161125400616)) (node (node (lf 9731956873) (lf 1080981565829988396) (lf 9731956873) (lf 9731956873)) (node (lf 138001260044443) (lf 6272640672762163413028) (lf 138001260044443) (lf 138001260044443)) (lf 8121147447) (lf 131954482479200)) (node (node (lf 221207) (lf 136347495694400) (lf 221207) (lf 221207)) (node (lf 860231) (lf 1044938474622844988) (lf 860231) (lf 860231)) (lf 2023663) (lf 83569326489624)) (node (node (lf 57727112241161) (lf 860280998322323492) (lf 57727112241161) (lf 57727112241161)) (lf 137453853434058) (lf 3293509) (lf 810733699129049116))) (node (node (node (lf 7305658333200028598407) (lf 138546787385384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7010591510958326464662) (lf 6789140484234552836104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 68727060930637) (lf 10939531308)) (node (node (lf 10182836931262867980292) (lf 9297978767246163886132) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860061) (lf 828752498637864996) (lf 68723570860061) (lf 68723570860061)) (lf 16712130793) (lf 927820693310341136)) (node (node (lf 2214830105) (lf 1135019264605683788) (lf 2214830105) (lf 2214830105)) (lf 8634058124478159274122) (lf 17249018097) (lf 8043591147639215128600)) (node (node (lf 33538124898341) (lf 860280998456541222) (lf 33538124898341) (lf 33538124898341)) (lf 778327) (lf 3285391) (lf 1080949679992602652))) (node (node (node (lf 1400971) (lf 100059853537324) (lf 1400971) (lf 1400971)) (node (lf 35737953542185) (lf 765686708007419912) (lf 35737953542185) (lf 35737953542185)) (lf 16040911023) (lf 837769597188259894)) (node (node (lf 31337759285257) (lf 1116991671688233012) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551150198964) (lf 828753595465138214) (lf 138551150198964) (lf 138551150198964)) (lf 16980599027) (lf 837748701971038224)) (node (node (lf 1368227) (lf 1004393985495842824) (lf 1368227) (lf 1368227)) (lf 5302231057) (lf 3227941) (lf 8043699234030272217112)) (node (node (lf 11745419407) (lf 1044957720505810986) (lf 11745419407) (lf 11745419407)) (lf 1876131) (lf 3408255) (lf 9298275991627431346204)))) (node (node (node (node (lf 1138821) (lf 918834384642424872) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 122607895199800) (lf 1482805) (lf 1482805)) (lf 16040927463) (lf 837759151358033948)) (node (node (lf 5301985295) (lf 131948912050220) (lf 5301985295) (lf 5301985295)) (node (lf 33539064422427) (lf 891787500258377736) (lf 33539064422427) (lf 33539064422427)) (lf 2072825) (lf 927853684363739212)) (node (node (lf 12550627467) (lf 8855355991966666555450) (lf 12550627467) (lf 12550627467)) (node (lf 11953940561512599404548) (lf 93465736675370) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1007735) (lf 702645107706527768)) (node (node (lf 100617059360903) (lf 105015977410580) (lf 100617059360903) (lf 100617059360903)) (lf 16577650839) (lf 3359035) (lf 837755296490553372))) (node (node (node (lf 1105927) (lf 112156629106728) (lf 1105927) (lf 1105927)) (node (lf 12416622757) (lf 1044957722384859206) (lf 12416622757) (lf 12416622757)) (lf 131957033582820) (lf 131952334995496)) (node (node (lf 10805715081) (lf 138546787385388) (lf 10805715081) (lf 10805715081)) (node (lf 9224227824150619963546) (lf 747687704271306788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16712130775) (lf 684626312492679184)) (node (node (lf 1319063) (lf 8043708269816829296716) (lf 1319063) (lf 1319063)) (node (lf 565257) (lf 1044938474891575356) (lf 565257) (lf 565257)) (lf 9445859000902036996286) (lf 810731499300421656)) (node (node (lf 57728185999369) (lf 860290893927120932) (lf 57728185999369) (lf 57728185999369)) (lf 68725987057755) (lf 3424599) (lf 9150395794262824747036))) (node (node (node (lf 79790579942186610048679940) (lf 95661806960684) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 9076653868811560468630) (lf 738665111853760520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 110016824881924623630434348) (lf 810743601377476654)) (node (node (lf 5838675991) (lf 918833285130879028) (lf 5838675991) (lf 5838675991)) (node (lf 35738221912093) (lf 846766897147379748) (lf 35738221912093) (lf 35738221912093)) (lf 16712130745) (lf 819734300642869264)) (node (node (lf 6509830169) (lf 1117005965339394126) (lf 6509830169) (lf 6509830169)) (lf 7315497029) (lf 3326211) (lf 7600878297068635340824)) (node (node (lf 1351112876580225060) (lf 122606687125542) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 1827023) (lf 3424633) (lf 7896125283639350624284))) (node (node (node (lf 11476885643) (lf 100062001020972) (lf 11476885643) (lf 11476885643)) (node (lf 66524279119913) (lf 765686710691774472) (lf 66524279119913) (lf 66524279119913)) (lf 16175194345) (lf 100066497658934)) (node (node (lf 10330428900450345582600) (lf 918834384642506806) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516155) (lf 8560136018197622521894) (lf 516155) (lf 516155)) (lf 16846315739) (lf 1116971880478670864)) (node (node (lf 29140078370853) (lf 1004403881100640264) (lf 29140078370853) (lf 29140078370853)) (lf 7584096335) (lf 3162407) (lf 9298077831044803428376)) (node (node (lf 1966254) (lf 1004406082942500914) (lf 1966254) (lf 1966254)) (lf 1990891) (lf 918841536031588368) (lf 102258474057768)))) (node (node (node (node (lf 1204359) (lf 1116992771199516712) (lf 1204359) (lf 1204359)) (node (lf 33538661834773) (lf 105015977590844) (lf 33538661834773) (lf 33538661834773)) (lf 16040911047) (lf 89620667432988)) (node (node (lf 11745222795) (lf 963882476215304236) (lf 11745222795) (lf 11745222795)) (node (lf 103916399648939) (lf 103358656905236) (lf 103916399648939) (lf 103916399648939)) (lf 2039989) (lf 1080976071694614604)) (node (node (lf 51131384569877) (lf 981896874993221696) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575865442498) (lf 846777889579302968) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 2105591) (lf 9150287705672744402968)) (node (node (lf 1035927981531652258) (lf 122608834625556) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 16711868569) (lf 3408193) (lf 963856087935975452))) (node (node (node (lf 10134560903) (lf 113256140750888) (lf 10134560903) (lf 10134560903)) (node (lf 31339772796967) (lf 127558314950738) (lf 31339772796967) (lf 31339772796967)) (lf 1925227) (lf 98966985670700)) (node (node (lf 5570207763) (lf 6715425586424339398702) (lf 5570207763) (lf 5570207763)) (node (lf 35738222026797) (lf 6936741473815424745508) (lf 35738222026797) (lf 35738222026797)) (lf 16577781943) (lf 7526974222785304559632)) (node (node (lf 1269911) (lf 9298086866831360507980) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 6174687300) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8658067553) (lf 918817891967926296)) (node (node (lf 25841543503883) (lf 1004411579561197604) (lf 25841543503883) (lf 25841543503883)) (lf 68725718605853) (lf 3318163) (lf 7600896313666168111132))) (node (node (node (lf 79174032212100) (lf 837768490630152236) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339772813337) (lf 6789149491433807593480) (lf 31339772813337) (lf 31339772813337)) (lf 7449731119) (lf 927837191689322542)) (node (node (lf 12282175639) (lf 8043699249423435006004) (lf 12282175639) (lf 12282175639)) (node (lf 68723570810925) (lf 8560181053094384680996) (lf 68723570810925) (lf 68723570810925)) (lf 17249018089) (lf 79171280011280)) (node (node (lf 10805813393) (lf 1117024657037197408) (lf 10805813393) (lf 10805813393)) (lf 131405532717255) (lf 3326229) (lf 837753097870065688)) (node (node (lf 25841409253391) (lf 1044940128051331110) (lf 25841409253391) (lf 25841409253391)) (lf 843877) (lf 3187075) (lf 9150503880653881835548))) (node (node (node (lf 13758505099) (lf 102258876825644) (lf 13758505099) (lf 13758505099)) (node (lf 66524816023577) (lf 8560117987306438590472) (lf 66524816023577) (lf 66524816023577)) (lf 2023667) (lf 927843788759089210)) (node (node (lf 12416458905) (lf 1116992771199598646) (lf 12416458905) (lf 12416458905)) (node (lf 1564855) (lf 1044926379995136038) (lf 1564855) (lf 1564855)) (lf 16846119099) (lf 918813495263854608)) (node (node (lf 88255274414894044026257412) (lf 105012487929864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 925773) (lf 3391789) (lf 1134990677303361560)) (node (node (lf 92484965266054652776169490) (lf 122607492546610) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7315726437) (lf 1080953530431176720) (lf 117653515894824)))) (node (node (node (node (lf 7158066364012550996100) (lf 113254932676648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638464533) (lf 122608834625604) (lf 31339638464533) (lf 31339638464533)) (lf 15503777959) (lf 95668450738216)) (node (node (lf 13892968591) (lf 1117004865827602476) (lf 13892968591) (lf 13892968591)) (node (lf 138001394393243) (lf 127550328700948) (lf 138001394393243) (lf 138001394393243)) (lf 1876149) (lf 1080977171206242382)) (node (node (lf 12684894365) (lf 1135019264605519936) (lf 12684894365) (lf 12684894365)) (node (lf 8486466157489704943750) (lf 1044936275599589432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056439) (lf 819738698689347608)) (node (node (lf 22542605918217) (lf 127556167467028) (lf 22542605918217) (lf 22542605918217)) (lf 51133398278219) (lf 3522881) (lf 1116978477548273692))) (node (node (node (lf 13355835527) (lf 1117012562409111592) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669479) (lf 74771354255368) (lf 135802102669479) (lf 135802102669479)) (lf 16040943787) (lf 112161125400620)) (node (node (lf 29139004497941) (lf 8855355985369596788782) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504349) (lf 6936804524210208047140) (lf 33539064504349) (lf 33539064504349)) (lf 1693423836756623416) (lf 79167790317584)) (node (node (lf 1237135) (lf 8855419052257054507084) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 1044943972181180486) (lf 120410416439435) (lf 120410416439435)) (lf 8658034753) (lf 1116976278525018136)) (node (node (lf 1053944579064422562) (lf 105014367060004) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 68725718491165) (lf 3490145) (lf 9297996768450533867548))) (node (node (node (lf 1138699) (lf 1080962874132037676) (lf 1138699) (lf 1138699)) (node (lf 66524816023607) (lf 8560036922513145774088) (lf 66524816023607) (lf 66524816023607)) (lf 16175194287) (lf 819754099167117364)) (node (node (lf 12282159239) (lf 9150512901047276126260) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021045) (lf 6936741474914936373286) (lf 139100906021045) (lf 139100906021045)) (lf 2056315) (lf 9150395787665754980368)) (node (node (lf 319523) (lf 122604673466376) (lf 319523) (lf 319523)) (lf 1071978770998018190) (lf 3490077) (lf 83569326686232)) (node (node (lf 11142328850567594819598) (lf 860290894329774122) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 106994141370981130044981282) (lf 3506557) (lf 8043744272225569259548))) (node (node (node (lf 13758603409) (lf 1080966172666970156) (lf 13758603409) (lf 13758603409)) (node (lf 136901614297241) (lf 8560136001704948105224) (lf 136901614297241) (lf 136901614297241)) (lf 16846315699) (lf 1116994973108994106)) (node (node (lf 3959660571) (lf 927841585239539766) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 828755797172748330) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 14020102025499227422780) (lf 9150512881256066826256)) (node (node (lf 1026919682161262724) (lf 105012488142856) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 925793) (lf 3440943) (lf 85766202261532)) (node (node (lf 100617462112403) (lf 105015306715186) (lf 100617462112403) (lf 100617462112403)) (lf 7315693605) (lf 819744752580083736) (lf 138546786959400))))) (node (node (node (node (node (lf 155655) (lf 1080962874132037672) (lf 155655) (lf 155655)) (node (lf 8929043885775664726162) (lf 1004411580903374904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7047274567) (lf 89620667007004)) (node (node (lf 112160656146564) (lf 117653516058668) (lf 112160656146564) (lf 112160656146564)) (node (lf 136351858475160) (lf 74774039003144) (lf 136351858475160) (lf 136351858475160)) (lf 16980533429) (lf 10939531328)) (node (node (lf 12550643867) (lf 1116994970222854202) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 891806189405896746) (lf 680003) (lf 680003)) (lf 140754468946108) (lf 1116971880478933008)) (node (node (lf 88859811120685952419553314) (lf 105015306240020) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 12618104422856248573974) (lf 3309875) (lf 1116978477548240924))) (node (node (node (lf 1122437) (lf 138546787123240) (lf 1122437) (lf 1122437)) (node (lf 12148170917) (lf 12818677828) (lf 12148170917) (lf 12148170917)) (lf 136905372803303) (lf 113260637044776)) (node (node (lf 10805715081) (lf 1080983764853276716) (lf 10805715081) (lf 10805715081)) (node (lf 7010609527555859234970) (lf 6789149506826970382372) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7986667575) (lf 138549404860512)) (node (node (lf 221199) (lf 138546787385408) (lf 221199) (lf 221199)) (node (lf 581641) (lf 103361341325372) (lf 581641) (lf 581641)) (lf 2023647) (lf 1080947480969150488)) (node (node (lf 31338833158153) (lf 860285396368900132) (lf 31338833158153) (lf 31338833158153)) (lf 137453853434010) (lf 3342661) (lf 7527082315773431414812))) (node (node (node (lf 1122313) (lf 1117024657037197352) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 6936714436824497684488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 68727060930605) (lf 131952334995500)) (node (node (lf 10182836931263069331460) (lf 837768491032854580) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35738221977645) (lf 846766894463025188) (lf 35738221977645) (lf 35738221977645)) (lf 16712130745) (lf 79171279978512)) (node (node (lf 4362346525) (lf 9150666036628746534988) (lf 4362346525) (lf 4362346525)) (lf 1679437) (lf 141304157634800) (lf 810731502253277208)) (node (node (lf 59926403964965) (lf 860285396503117862) (lf 59926403964965) (lf 59926403964965)) (lf 778319) (lf 3482023) (lf 1116978477548437532))) (node (node (node (lf 1663115) (lf 918834384642424876) (lf 1663115) (lf 1663115)) (node (lf 35737953542169) (lf 7305676339897124077576) (lf 35737953542169) (lf 35737953542169)) (lf 16040714415) (lf 100066497396790)) (node (node (lf 10330428900450345598996) (lf 9150666023434607001652) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138551150198940) (lf 8560118003799113007142) (lf 138551150198940) (lf 138551150198940)) (lf 16980599019) (lf 918813493921579024)) (node (node (lf 1400995) (lf 860280996443275272) (lf 1400995) (lf 1400995)) (lf 794703) (lf 3260709) (lf 918817893310365720)) (node (node (lf 8781505959233624260750) (lf 860288695843356722) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1925351) (lf 89619861667856) (lf 95660598984744)))) (node (node (node (node (lf 1204357) (lf 927841584031383592) (lf 1204357) (lf 1204357)) (node (lf 31339638579237) (lf 105015709237304) (lf 31339638579237) (lf 31339638579237)) (lf 16577798375) (lf 89620667170844)) (node (node (lf 9731956871) (lf 136347495432236) (lf 9731956871) (lf 9731956871)) (node (lf 67623924949035) (lf 1044909887320719368) (lf 67623924949035) (lf 67623924949035)) (lf 16980582581) (lf 927853686511222860)) (node (node (lf 14698373275) (lf 9298077849736501100602) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 891806190882308138) (lf 1630279) (lf 1630279)) (lf 974959) (lf 702645109048705048)) (node (node (lf 127005875364007) (lf 122608163454996) (lf 127005875364007) (lf 127005875364007)) (lf 1108007568553853078) (lf 3391803) (lf 85766202294300))) (node (node (node (lf 2617319431) (lf 1080976068271767592) (lf 2617319431) (lf 2617319431)) (node (lf 12685058213) (lf 1044957722653294666) (lf 12685058213) (lf 12685058213)) (lf 136355080093924) (lf 136350381572136)) (node (node (lf 1204243) (lf 1117024657037197356) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 8560036937906308562980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16712130743) (lf 7526956208386795044880)) (node (node (lf 1319055) (lf 927853679867445324) (lf 1319055) (lf 1319055)) (node (lf 7046995977) (lf 108857825738820) (lf 7046995977) (lf 7046995977)) (lf 2105473) (lf 819738698689380376)) (node (node (lf 10920940896786378440712) (lf 1004406082002976804) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 53332555816989) (lf 3490135) (lf 9297969746852769595420))) (node (node (node (lf 84122371432583) (lf 918829986595848236) (lf 84122371432583) (lf 84122371432583)) (node (lf 1515577) (lf 8560027915313891016712) (lf 1515577) (lf 1515577)) (lf 110016824868412175078228012) (lf 837765199141748782)) (node (node (lf 5838921751) (lf 1116991671687970868) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311917) (lf 891802890871013412) (lf 68723839311917) (lf 68723839311917)) (lf 2040041) (lf 79169132527632)) (node (node (lf 4362346513) (lf 1135020364117311566) (lf 4362346513) (lf 4362346513)) (lf 7315628109) (lf 3293449) (lf 819738701508034584)) (node (node (lf 1351139265865949226) (lf 1004411579695415334) (lf 1351139265865949226) (lf 1351139265865949226)) (lf 8657838173) (lf 3449251) (lf 8043699236229295472668))) (node (node (node (lf 13624369291) (lf 1080963973643681836) (lf 13624369291) (lf 13624369291)) (node (lf 66524279119897) (lf 801715507710803976) (lf 66524279119897) (lf 66524279119897)) (lf 17248952553) (lf 1135007172595253302)) (node (node (lf 10268893321) (lf 927841584031465526) (lf 10268893321) (lf 10268893321)) (node (lf 516151) (lf 846767996659007526) (lf 516151) (lf 516151)) (lf 16846315707) (lf 7600977371862391160848)) (node (node (lf 88253503491431971867082756) (lf 105012487815176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6510206993) (lf 3211559) (lf 981868288093667352)) (node (node (lf 16107552912) (lf 105015306387506) (lf 16107552912) (lf 16107552912)) (lf 1925283) (lf 927831143100301328) (lf 4295327784)))) (node (node (node (node (lf 1335431) (lf 1135007169977434152) (lf 1335431) (lf 1335431)) (node (lf 29140480991253) (lf 122608163635260) (lf 29140480991253) (lf 29140480991253)) (lf 16040911015) (lf 1080953531236483100)) (node (node (lf 13892706443) (lf 981896874993221676) (lf 13892706443) (lf 13892706443)) (node (lf 103916399648923) (lf 891816085010481172) (lf 103916399648923) (lf 103916399648923)) (lf 2072805) (lf 1117004868713644108)) (node (node (lf 10478020867438799962132) (lf 112156629106752) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 963883583311200390) (lf 8560136028093227171896) (lf 963883583311200390) (lf 963883583311200390)) (lf 2105583) (lf 9297861658262689251352)) (node (node (lf 1035923583015338118) (lf 122609103093780) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 2039961) (lf 3440961) (lf 981870486713892892))) (node (node (node (lf 11208302727) (lf 1080977167783411752) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407757334) (lf 14966161490) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315742795) (lf 100066497314860)) (node (node (lf 5570453523) (lf 6862999539014284247086) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026781) (lf 765702101170208804) (lf 35738222026781) (lf 35738222026781)) (lf 16577650871) (lf 8043483056850111528976)) (node (node (lf 1269903) (lf 963882476886474828) (lf 1269903) (lf 1269903)) (node (lf 120410416455883) (lf 127550328897604) (lf 120410416455883) (lf 120410416455883)) (lf 8658067521) (lf 927825091356885016)) (node (node (lf 90068884532266470469812234) (lf 1004413778584485924) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 68725987057741) (lf 3375457) (lf 837755299040804892))) (node (node (node (lf 83572078723204) (lf 98960341893164) (lf 83572078723204) (lf 83572078723204)) (node (lf 66524279136309) (lf 6936723444023752441864) (lf 66524279136309) (lf 66524279136309)) (lf 16175194347) (lf 981880387217866798)) (node (node (lf 14429659287) (lf 918833286473154612) (lf 14429659287) (lf 14429659287)) (node (lf 68723570810909) (lf 1044925280483508260) (lf 68723570810909) (lf 68723570810909)) (lf 141303956185273) (lf 1080943082922672144)) (node (node (lf 10805780625) (lf 1135039055815114848) (lf 10805780625) (lf 10805780625)) (lf 1071978770998051014) (lf 3424537) (lf 9150422813661565763608)) (node (node (lf 61026049810471) (lf 105014501408806) (lf 61026049810471) (lf 61026049810471)) (lf 876645) (lf 3219847) (lf 9298077833243826683932))) (node (node (node (lf 13758603403) (lf 918836583665713196) (lf 13758603403) (lf 13758603403)) (node (lf 66524279021593) (lf 828737105475076104) (lf 66524279021593) (lf 66524279021593)) (lf 2056435) (lf 981886984287633466)) (node (node (lf 12416393353) (lf 1135007169977516086) (lf 12416393353) (lf 12416393353)) (node (lf 1564847) (lf 1044926380263669798) (lf 1564847) (lf 1564847)) (lf 9298289549712696230074) (lf 8855355968876922372112)) (node (node (lf 98967120789636) (lf 122604674056200) (lf 98967120789636) (lf 98967120789636)) (lf 630801) (lf 3457325) (lf 9150666008041444212760)) (node (node (lf 92487031301390908245950482) (lf 105015306584114) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7047258181) (lf 1134996725959720976) (lf 6442811432)))) (node (node (node (node (lf 2483101701) (lf 119852807749672) (lf 2483101701) (lf 2483101701)) (node (lf 33538661720085) (lf 12818464836) (lf 33538661720085) (lf 33538661720085)) (lf 9076870068535266164902) (lf 100066497314856)) (node (node (lf 1187857) (lf 1135019264605519916) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 7248314388) (lf 102816351084699) (lf 102816351084699)) (lf 1135043461781422260) (lf 1135020366734786638)) (node (node (lf 103364831715482) (lf 113256140750912) (lf 103364831715482) (lf 103364831715482)) (node (lf 581701) (lf 101162318069816) (lf 581701) (lf 581701)) (lf 2056431) (lf 83567179005976)) (node (node (lf 57727112241189) (lf 127558314950676) (lf 57727112241189) (lf 57727112241189)) (lf 67626206978131) (lf 3547567) (lf 1134992876326191132))) (node (node (node (lf 11208417415) (lf 1135026961187029032) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669463) (lf 74774038609928) (lf 135802102669463) (lf 135802102669463)) (lf 16846250187) (lf 113260637044780)) (node (node (lf 10182728842672787832836) (lf 1116988373153349678) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860085) (lf 828752495953510436) (lf 68723570860085) (lf 68723570860085)) (lf 1693419988264484920) (lf 819734300642836496)) (node (node (lf 1564823) (lf 9298140910026889052236) (lf 1564823) (lf 1564823)) (node (lf 8043708269824413548682) (lf 108858899660870) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8657838145) (lf 1134990677302935576)) (node (node (lf 1053937981793255562) (lf 1044940127917113380) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1826911) (lf 3514795) (lf 918820090991345692))) (node (node (node (lf 5033517067) (lf 1116991671687872556) (lf 5033517067) (lf 5033517067)) (node (lf 31339772715033) (lf 747672312182259720) (lf 31339772715033) (lf 31339772715033)) (lf 16040943823) (lf 98966985769012)) (node (node (lf 14429642887) (lf 981883681256456244) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021021) (lf 8560054953404329705510) (lf 139100906021021) (lf 139100906021021)) (lf 8389615707) (lf 6863008529720864587792)) (node (node (lf 352291) (lf 860277697908342792) (lf 352291) (lf 352291)) (lf 647245) (lf 3522845) (lf 1080947480969347096)) (node (node (lf 11745452199) (lf 1004413778987139114) (lf 11745452199) (lf 11745452199)) (lf 1892581) (lf 3539325) (lf 963856088607408156))) (node (node (node (lf 13758603397) (lf 1116994970222805036) (lf 13758603397) (lf 13758603397)) (node (lf 136901614280857) (lf 846751503984590856) (lf 136901614280857) (lf 136901614280857)) (lf 16980582643) (lf 1135009371618508858)) (node (node (lf 6107144219) (lf 1116992771199860790) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 846770192997908522) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 114852675792889672121417788) (lf 9298086833846011674640)) (node (node (lf 1368103) (lf 105014366601236) (lf 1368103) (lf 1368103)) (lf 794641) (lf 3162419) (lf 918820090991149084)) (node (node (lf 133602945179827) (lf 860290895269298232) (lf 133602945179827) (lf 133602945179827)) (lf 6778560549) (lf 837759151089598488) (lf 819754091852234792))))))
set_option maxRecDepth 524288 in
private def p16782 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ed607e82b702312e361688b8c976714940f34bb1859a217a5d7c5d9075e141c27488e0975b03f42708292975714dc5d4c2ff09fe16ac2ca4ba783660a4a2efc0ff01fa238446484e90bbd2e962b585a6974704f407c4ba185fa15640754b9f969e092a5cec4f50751179606a82488bbf0cdc08783a88abf157c2ef45d991ca2e742f285d8973b23945cdc37311b50e8608083a0973301f41744b9781aa092a5cac33706a504860908292972711742384b918826065a5c7c0f700b12e3629b82fe971704241d44b69883a0c6a2eec33706b5139e27385dc96b306cc0db457582a214fc17f8595039b15d40e645e38aee16622ecc8e50bc617625a1c53f05fd2d062ad81188bc71eb447285e307720ebc46d88e106fa0d9c47388dd0ea7024c5a3471d880210ba2f2c07d0bb115662ac859a8bc70ac44678b7d11c917862e780548bb72df446745d986fe1b720eec45503b9175e2cd85bd170d175601380528b9f00cc01a81428b8f116c1ae45c18026014a2dfc077003916d622d84708b6714d42d8c3bb07a5139e2de83d28837059420d406b861601aa26ac26309a906e617b81b889af139c2da43c38e3a1d4a175c2eb09ad0c36181830c86030f0c5b442ef82b62d62053c027014d07d60b385d682c305840fa416f82b605ba0edc2eb060106de17881da82bf057c0db423785de08da0c5c15d0315061e0ae8186831305740c441dd85e207720ecc2f103b105ce0ad817282eb056c0ba41f982c207e22cfc2eb16810bf617582fc85f70bac17d42f985d60be21d0c3c3074116762cf859c825316fc094455d8b7e15722c8c5bf0b6515662df855880131644004456b8b2215aa2bbc5c70aed16b62e785ac8b57176c2ec458f8bb616c22c6c5db0b1d15d62ed85748a93178c2a445898bc616322b0c5e30b110bb62ea82ec8a9b17542d545118bca14422a4c5e10a210f762e083dc8253158409440098a9a0022176c54900110a4e1768292870f0f141c3433586ea2d0a182c30506690e16183838487a70f041e94b8782a22e1a5c1c2f317052d6e1798b5a82ef058c0bb4b5f8a7e2d7a0c8c09903210cfe185833e96cf0c2c5b3429185da0a420bcc16302f1079e17b81e68377059c0dd41bf82ce06fa0dec16703790e961e483a4868b0c2c1a24359879a0d621abc3cd06ad0d761e6835c848f0bd4123424b85ea092a126c2f504990abe17982ae85530bcc15442a785e60a9a0ccc165033106560b281948383059c0e0420782d2081a0c9c16503250c6e184831a871f0f2c1c7424585ea0912124c2f50491082e0b4820a840b05a4102420982d208220e1c16703850c76184831c86330c2418c431586120c5218bc309062d0d0e1858342968f116c5a343a787920e9a1d4c3c907512d161858b4497130c245c44b7582ce2dd25aac2f516a9155e2e785568b5f0fa424f45718b9e15c22c5c58b0b7e16ba5c4c043083a0c7204ac099012a00725c3c3c10a7e0f4a2afc59f0abd2df60a88b7c970b055c07c4b8389d60aa20dcc1b9055121fe209842e902b116422b83f290170bd406a82448e9716ec2e6c5cf0b991c763a5880b0e3e097438e480b84ea098c405474b84ee0984139874a8ea720543a947bb90fe1f1c3dd82b50f39106e2a185b508360fca5bec3c10a7e0f4c5b282fe90ff2df444782b710fd0aae17982aa91eb04ac09a80f8902b23d4138825b102923d6412825f11e92e06099814101f11d4e3a9872904b21d8220dc41b082e14b20fbc16103ed2dfe0a980f896fb0b04166890696b713ac15545b58a862d6a2a7c5b50a9d2dee184841106312de60b2841303290ab617982ac96ef0bcc27582ac96eb110c03881c088cb119423083f296e724f44a483ad128105f60b1817c861b0fec18645a58b6a16922a9c5b50aa52dc6237846d0a5905de015817682fb00ac0be45558b22155227bc3e707d213da5b7c3e107c613da5a4c41d16910646291851f0322079a26bc53705f90d0626584d70a5901ae0f3806b013a0d022bfc5d50afd1116222844708922512222c899088a22b25b6cb6d034e06845554b6d95ca067455f4b5f85d62d7a19fc067067d036e1e580db003a040c0a14b6b8b2615e62f185788ab716e4272c5db0ab5022627384e507e50216042800d0111065e0b28196969305945a44b6981fe0e821adc3cd013a0d6a5b3c06706852d962cd85bd8b7e16f25b1c40316c300ac0bd4b5f82a20c02148c4e302020a425aec2f309e62d6e22b852c96b30fe40b94b5789d614b22e4c3030619170e2e485c2814f0474053808096ab12dc07082488b8b159c2a8c5c50aa12d4e06684a301d613045a8c5590b7e174226ac2ef0196129411b84c10b12178c2e54179880605e2228c0650101016e0b181671485016602d800b00b1113626484d50a590f5e22883d70899175e03281df037d0d6e233835a8b53035413c80f88b0b0f341ad45838baa16a22a5c54b0b091606201817a8adf15bc2eb858082f7058c0bd456d8baa15b22b9c5830b9215ca06fc16302f9036e06d80df00392d3e06e80d900392d3606980d100392d2e2748109074d2d260218198968f0f2419b835a85ff0bac17f4251968e09a4128826510292d1e5a388f504a620925a3c25704da202a5a2c10502120d0a0b8c15b02e12d0e1be8369125d1bee1b9837706be1bea5a0c15105f9) (ReplayFast.packedGroup 6 0xece06280b513e50e161ff8025116d058605983ff004a033c2b185690afe15342a985a5018a17240c38235033605840fb41879416283c0c2c3b302b9058623980b3019e061c0b0852302720bd41d38a3313c20ecc0d9886a8307060c4d0821713f9060e1ff8025030617242d3856b070a261c4c281c703090e1610b83d913b1060e1a88385042e060a1ecc1c703050d464cd835113410f5611582f305ea0b942468282870b071c1a889e285db07cc01789ef019e264417682351406085c010838512b622da1c2c9ef132202cc10b80210ad2154c06180e305ea0a0424a828685db033c17b82ed033a22d44b742ed8042085c0598a1f08e607dc2a5856712b605ca107c57f0ac5061e107856302e60f641ea81f70ade061a107c56d0afe0f6a0e1c1471779057605b815c830b0ffc01280cf05ea05d40b8820d041e067c4c4828309a226720c1c3ff004a033c17a89f706a217242d3856b02ea05c410e819f13ce0a0c26889f882bb11cc1c2405d819e057417982f7030a060c1ee82ed086a01740e148b785ee05cc0ba896703d5200615c8856842b16742e941f3805e269c0f9897512fe26b410a80cf05e60bd417b8853134a0a2c45b8801118126c645b8801830220024bac9a7026204e408f89749347174c2ce81da92fb14f40ed4975935a214c4d2828b12ea126c179897d0f7a0b3c3d9497d85e60b3416c890892eb0bcc3c688750936258e168888083e700bc4d389b103e626a44bf822b004602cc17982f505c6258c08985a70aaa02fc071828092c726f44e1835106191e8617982f51182230c15b87a083e707cc1fd89c283e725fc4d381f313710f6e0c383db03ed161e24d82e683e7084401180b3019e08d423981f70b0e16942e4834d138500be01781f312c626c45e0820d044a268c4bf89ad13860d3401185c90b4e155406281151379258e17982f508f2089c10241f3805e07cc1fd82f305ea11e41028227138507ce0f989b1044e258a017c02f07fe256e1fe8a26805f00bc4c144a78026020a017c97d12b6129c4be80cf004a027c0cd821d02e615a42a7802f0b4a154c4ba85c8934702bc4d14975868e087401280a905e60bd44ba80b508f20314105811312f3003c00c8086894f25f4253897912b6009417982f5138a282c05a8479040a0834112817313fe15a42a980c5022a283a4adc0a9065a256a4e2c2f305ea27124bcc0cf033a02a44bc49c588f2088c102497985ea25ac4bc84d104460a0a4b3c853019e0674054896692fb26444c1809f03e625f401080cf12c6088c501819b02e615a42a7802f015225ba017c02f01ca01324bec20d12c5129e1958331138e25ba067c52b0a36033c253496792ce071c4be40038516000a4d1c2f305ea11e4105498385ee07aa4b1c2f305ea2efc4f740cf8b16033a1e3c3c7011a04a2177c0b3042e0bba2c5c2f505ee2de2067c0cf1305057e01c831a819f274c0af874913460084067820d138e258c2c585690aa60314061811501ca27222c5c9630e92268c010858b0e92268c067820d02ea05cc4e281a71393272c11589c8938f0bdc45a4573858a21d2253c2f7094d057e05a89d08007000c002815f0ae607e24e2c7491346072c4eb417b880a05ea45ac0a903d5214e17982f713a91d26295851b05ee17165b184a6850b134c14242ef8186171417747478042030c2e281728e8b1d1c3a283ad0e91033e0678bc1138d033e0bb89a317920bd417b80cf116a0bcc4608853036627144eac0650375201600780de8b170ff44eb44a788e207b2067c2f5179e0a041278bcd13462f2c5e384db01ee0e544ea896303560ca440284a7019e2ddc2c58386979f2f1c4e48bcf072e2f2a5e7cbcf04b2097c3a04bcf8e36096c4014bcd97962f1c09f8131080a260c06f802912c6134c4e480f901ca1c6c12c874097972f1c17a85d90506272412e826110052f2610b8982978f2f044e382f5130608444e48bc589a60a0a5e0c2f305ea2efe23c8204976b15842c9447b88fa11ea5d7c10f09ea0e9a5d6c10502060144027801c973712d41264b77894e033c11b4b6b85b206cc5d648e78776046239bc36d0e6d1116473844511512d0e1be83670fb52d065a083d291d3098c06584a5046d239e2228957089625023cbc3ad07761e5a472c0e1071d23861d6871691bb053407548db894612f2467c2f3020e050a271c1bf08be2f02149c467013a0d72080c15103660ad4271810116860a4c2c685948bc7178c0e741b796d606da464c2df16ed217e0a88b428743138c1d047ad8dfa1c1c1b5894c8dfb0dfc1b386fc8867041c5ad443188620f7c21946dd8882070227fc4df09fd177e06681288b7f041c08f40d181a6034403f85be8bb70cdc289851707530ea409b85848abf157c08c45d98bb2239436e807d1735176647288cf0f5a176446d83b90bb517665df88e90f5a233c0a385d910be0b345a1859b0aba177c47385430a0e2ebc2758bb51191177e46787ad0dba217c1668bbf11d214fc0a3836d11ba024c2ef8bbd075e238419b85850a2e2eba5d8c2cd1779176e5d885da9787155c2cb81da9783110c2c246dd8dba0dfc4724bbf8f5a233c2dcc147171a166c2de83bb170d163e2c785b8977b0bfc08c855d0b35036e03c80da9777040c082801c96ef041c5bb4bb98a2a1474283447b88f614b25dbc455036d)) (q (ReplayFast.packedGroup 6 0xc8c59b4a1980c601840a146c58d8e0d9c362443d887a06fa50ac06d0285284e0058013010d284600983188ab7032412642f78776156c17b49a1894a2682507c8c90fd9282e15987ec941310342164a0386fe1b4a4fec2670bb11e363c6878b056e215220dc52b0a3e14a429288150836059c0b489fc8f1b0b24159878c93ff092412380dd032d218e15c88628407147c292820313fb093409a82ae93f707ec15549f982ca05a412347dd88c61f724fbc79b05a222c221bc267086d172e16b878e886f052c05e82c9086d15862b085ca8bf717e42fd83f28a1709744c444c395aa0c8c56844bf8986142c25f46d386ce1b4a4f9c37306ce24d247ec0cb11f927be1b3882893d727ac450835f113127ae1b983671125279e168879889cf03841264385828a14c41dd84e70709156e2ad83d293cb0c7c568498d87760b444c6420f83f6083a4f1c28712ab04d4126495192a225541b08946870f128c1c349e1865e0ca456749d9804a17224ebc4a504c613024e9c0bb02852746070824a93970df436a49c9865a2a4a4e3c02502e5062620581888abf02ec4d244ff81fe157c27f412386c220ba076c4db086103a6076812301d115862b08b76938b14f44e049c384ee1d7a409c7271046096c40949c182962e824cdc0631335248648c892306c224824dec10f055d26e602181968ba714f40a585d29363052c4d6c2fd134f085426049a5852e08224d0c5cd0979152e005854a933f099c3f7459d957e1674522499d801626424cdc11b01012646031811b010d170600685c091d3035407c45d391d22ed417e459d86462b0211bc5cb0ba615842ce823702460bf2092c2990381045e0738125022d26365c38b650b3d262625284c0910300e45bd42bf857e0b2c1598880857f21d415f8890930f209c16c877c91cf1ff43bc82d10fdd0176239805c85df008417742f78292239a035c2f700d521ae0a4886a82330ebc08c474b80421d2a0fbc2f303ed0f1e17883c6930b051c5c641b989e606e22cfc53f0b3d25fe01485808b8f024c2e3497b87922d2a4bac97512f619fc15b861892f70ae4168860c92eb19c434582c50c1d25be192832b159d259e0b4816705ca0ba408382ae816f0ffc05b49658802133c43f495d881a103c296495b82120e9a47ec04b04be2372472c34506a5238602083168e0b105418c46fb807a050a377c6fb0dde1bd41b5892e8ddf0dfc1b386ee8def1c141bf837d06e61bda382c8e10e0a0dd437a48e187020ddc4a048db86d6247a46ac36b11f923060aa808f028522ee46088d511760c9454248d591aa230619688c091ab22ec54048c186620c9c59848bb86560c7c54548b7819e067c0cd8a1090d70ebc1e947df917e022c38347dd88be0fca3e6c1490a7e2ec205bc025016d1e9e03281c0823303fc0a481188f4314ec46d477587960f243e687dd07561f7a3b6c3ad0ed91dc605a80b313e908be23c849e82fb1014117817c8edf1014116817c8e9708740b94745880a08b406f4583864a160a388c3631069160e2c183b3139e00de01b85d7804e02a402a45a58042030a182c32b0609160e19883cb079a25cc5c489648a9b01940df44df80be0c361868992889f0e74504443781ce156417e417b805605ea186c30d06422652204c7ef080f054429f85d703b50d2e07b8398861b0f2c1e6832f062e00e44ae430587960f342048407139a2e2450e405f944a017c07183cb133e0e642698a1301ca25ec186803906090c361e58a25079a0c5c182c31f1459057629d83d30e96130202fc99f144a28e451a844f145e0e7451d834b086e008c05a830d0b42169c2c1854d0aaa0c140ae80bf0186017c4fd8113022a08344f284df14350ece1e583cd0765168e46b87a7075e23522bfc09f03d502de2e48ba5016d113e51a857f13ca0f241e6833f00ce28ec1a38345087228941f083ed07f6267c05a80230b92169c2d185550b86030c106817d138208740e38a13089e134c27c849e8aff0f241e6856f80e2110c1a2454b80260202291c3c90e8914061e584bb0731137e14a82e288ab0b8408f443587960e620fcc1f9086a1dbc1dd8770886b0ebc1da877487bb02345db43db811a11540db43d587920f3419f43b380720c5a1c2c5350a010d4625180cd0a7a09d40ed85970aae16b42e680eb070e0ca4260430389ea043c15642ed8a6e137c5d4428580862da2107c2dd16b507e638888e10e2507de2a18b56831300c40c441f3885a10bc22d8340830f147c1d241858a4a11c20c1c4e9074905d61f3819682c3110c1a140f581ea03c40a140c5896e239205bc02502e9017605b821303f2083c0ba402f83e600bc1768161070a01741098217131901761c283ff004a01744c688b70166158c2b4854d0aa6169406285c9142a061450c405d870a0ffc01280cf05ea22dc2b185690a9a154c2d285c900ba060c11a81f70166031406180e3050a061a0fbc0cf05e60bdc4298985051626c202ec02507fe22dc2b485a50b92154c2b1856b070a0d4424d857f06060bdc05980c5022a28cc23981f903ee0a2c16282b713c6017445d438587fe00944c389eb043e22dc2b48553076604544fb4183826204e408f87a082c30bb40f9802f07aa214c0b0820d030505861ff8025070a15a42d285c906a200941c285690aa6214c17981610766044c1ecc58705c5) (ReplayFast.packedGroup 6 0x8ce08382a68317081c119818a881707ec12382450a3a270a1bdc40b0b610d5e184830b06ad0d961bd83650d350d5e22d835686530ca45974bc182a6047a515c1fb145526364c6882c977f054c4674a1f84ee09cc3b1459f943e167a59ec5cd097d106620c824a931b1dfc4c6883295a707ec1444419883212dc0af42638196098c46e43fb84de200a1facb3d07f62b4c1fa8ad097531b0412e86be9467116c51948c381262ea2130c2611185139e25b84e6977b13cc157407180e2110c0df497b895e25ea27fc3b509fd2c9622d831306b928561f483e3085d07d60aa811e82eb077c0ba81f4938704d4155476b8a6e03fc1da81c283ff12c4125824d03fe0a22034c1bb00d2285226ac18109a91d0e3a189fd0ed51d0e13482750e8503a6074814b1785243e5928325164521de487889f057221da487c2cf056a243a494c27313851dde3bb827112512ede1f583e508552bde0b38af6945712bc1244a23833e0bba3a4c749005d25de267871c89231244511489387960f345db4881879a224a248c3cd06560c7c196805f145622044bb4481892212041f94b4182922d025aac22516a92ede208831496ef009c5bb438f871e0d725dac10f09ea0aaa5d9c40108e12ec6231831106b916062c083f2871f04f41c74b9d821e2e72276c4ed09e20fca5d4c45b0b092e86049835c971b00ac0404b8988b62e1e2a2847096ef019c00e406180c2019c2c24b6985ea12bc296416180e205825abc04316ad2786214842707e51b76008801b0105130e36e89e109852d5e20e83188dbb293c5248321149512ae14d86dc88ef0f9c1f0842e88eb11dc23a852c855b13ac15741dd96ce13cc22182ac811b02340ee44a9895612a41f9455984e21562594c4a30981268e13f843092f709f45cb4559809223742ac8b5e870f03341c347a18a7609a44d187a08b03006c1a144c58126116c2c285c70a8601f403c84c512f61604238497b879a116c0178b28898b1064262897b16cd13162a183e108e213142174b298a86135c29684e916cd07460b681d0964310642964af782ca079a42acbb3049900f601e831680730c2c1a9403380aa00cc01c835c90032154400886095eb00e402a49a7934e076a26ac42509a9289628f851308e10226214842701110f6e06a8288818f0f6c42f40c18b06017a002c0c7000a03023a7c27104b21d3a4e8c845076a1e0a4dcca25163a0c7c59043fb87fe0fea498c4b713a110ce20e89b885bf0b7c21941f3879a07ca47dc46708b607b2476c2711105203640688fb11da246a47dc25904e623ea476c26111d91c863908af51262246a57ac27304ee1d62557c53b07a524c6138876a86c70de41b186989127224c44c836d11350d7e0d785710b2d0cd6557833506be0d9c4984ae987220a1a557c33506be25024a5c375108120a618f832b16510d7e19a837306be252a388c0eb0ab20be2091c12310520de43884aad86ce22123b9c2730ee529365ab825904e623fa0d5ca4d155a06ac0ce8af4882f105c0ca48f191e2097c3ae48f391e6097c3af480d9062206c12e880c95271fbc38c82750ff5297e52f8ac51526294252fcaaf1526066c52f4aaf94ee06745744a93834e06845584123906e048c4204829905a0db4414490392062bdc56c819d1525240e4818a51033e297a481c1ab155d1ede3db890296cb1e1416687f896b720843c182cd0fed2d5e492826111e12d2e410881104ba210a59bc04b01d52b9e1b4837d10690d460a5835095af0e4418a4a5b8f722232526ca5b149a067c5474aad95ae06945564ac3969a2e12390c721106209d440d4aaf9562069456c4a5d84e609844324a41955e29745278a410346291252ecac30352066c52e4ac3966e29d2557cac3035a06840d38aae95872b9c55381a515852b9e0d5819d15cd0fee1fd83f715b12cf61fc83fd07fe2cea59bc19f14a92cc657481c715b529ae535819f14a52b2e5658a7d148e067c52b4acb96622b2c0d28aa8966306740d58aec8e0b1c1445d4a81856e2a0258dcb1b164f0dcc1be869496371a441ba86a2961b1fdc5be87ee928f0a1c11084e688471094211894695bf2b7c0d281ab15492b7e55c819d15bd248e4918a65065629aa491c33112452c2e5858a7d065629e2585c331065a2c9257dcad3161a07145934a3d804228f2560c3fd02e5240e48187c2951729840e38a44923f2bec0e38abe8e271c4c48f491992320dd41be8916950b15e41ee490392060b044454a8181fa070a512c32b064a2c6a48fca25123d28ee29e8a1f03b521f6251808e8f7321f43cd82b50f71021e008801b010d28e61d78b7c92470cb4585491992320dcc49147b794721edc15a879890fb0b3415b887c94730b3415b887a92a301d403d8b4e8e2728940a581470e2524ce4998950946b0ef437a4a1f842a12fa2d8c031031514c629885b082b304740ac49d3894a09740474117828a02f408b46ff86ce1bfa46dc8db0dd51a3e50f836706e61a3a4d2c52b0a5214941268143134a14ac29480b913a528ce20a831c945f02f43d84a2d88f2081a513c09306b126b61b187d892670de41b68932811f14f44d64045811e01124d8c53d136125264a483bb0fa528960a88149029a1c3a490c4150629247e3ae81450f85244e4908913123e0d8c48b491386da0de44894a1f8d260d7c34d4a1b967a))) (q (q (ReplayFast.packedGroup 6 0x217c0cd819f0b360f1443e86488233193c31b4087820205a40b3805d170602440d9867903e605a40b3805d170602440d9860d010e046442f8670823305a40b3805d1706166c2ae81190cee13a428385430bb619ec1b6867483e705a40b3805d170602440d9860d059a19c2080c10102d2059c02e8b830122074c0b2863b0c8a186c0f581ed0c9a14fc56e82ff0302164c31b857909ce0f7427085c70c7d04060b4816700ba2e0c08086710c9a1a3c0b3816900ba2e0c1198620820307cc160868f0122074c0f682330c4618ac42f81010b2618a42bc83dd0c4e1d4c043423382ce16aa0f9c61502d2059c02e8b830122058c1f2816507d6183c326885f0202277456e8ab50b26184c2bc84e90c0a0f740cd819f0c222be40f98b0280bb02440e981eb07061604154857f00ba024426e84e5036608cc2ca44e58c1a0eec33c44dd8c1e0eec34342338afe0e0c2c084dd0bbe0aa411984e500b9177e1c180868b2b0e0c15482330afe01740b38b05088e182435144e5812214dc17f85930af216241ee87530cea2dac308438381220e0c0e98a8e8707024402e84e5036608cc0b38b0507061b72272c581055215fc2728673076e19e2272c2a900fa139433c4581855215fc02e809103a616542c085df08962a3c33945df84662caa2c0c59504660174048816703662c1404881d303d60e0e02e8233012206cc2bf844b015201f41c185810c491656119805d02c616542ef81c71591177e00d80110102017415482330be11656119816716010aa6119857f02d2059c08782a70bde041c2ca82a90cd61dac30542a982d2059c1538107021e15fc15484dd8bd60eec2ef42a982d2059c153810700ba02442ca857f0a6e03ec15484dd0466058c0b281c30bee18140c085f48bef2eac0a886148bd7184c1d686148bbf0ed4350459582ce17bc333823300ba058c0b285eb0122060431142338afe01740b48167059e0b6430e82330c1d15fe02e816902ce1a2c2bf82b5059a19fc11986188aff15fc2fb805d0122059c3188595030219bc2f7867f036616ae2c080a914c5165602e816302ca059c2f5457f8122074c2bf455b8122074c0f5405d80ba02440e986070c8a07ac1b984fd80fa18f2270c01707d60c6a1b7c4a10ab50bfe0b4816505fe0bec42f814b049e18ac1b7860280bb017408989750c9618ec31c86450a6e261427083bb0b2a16ac27e43c581220bc40b481650302075431b84e712f619042fc83c50bbd11ce04881d303d90176325816902ce0a9c08386070c2e0b4431d400388e6000c02e464f8302186a30bc16902ce0a9c083810f0c9e18ea2facadd038e2aa22f8c09102c605940b38aef159a2c1405481b314fe067431045ef82d205940b382a9054e14744aa45eb95ba2aa40e38aee8b03058c0b2816715ba067455a44e586fe17aa1c1c09102ce0b0c0d98a6286df0964405866c8123139404883830b0217bc1b785e68b0316040f4862706da18b22f7c5810c4d0e0e315809189ca02440f48581070617c41b385ee8a2f0b845e0438389ca16041bf836b0d310dc615682e286c7150c2384091812213942c083630d221a341b6869486c713942c083630d3a0d84351436389ca16041b14091812217d4272858106e2145c2f8437189ca16041c183710d3117d627280910b0217d434e836f0d45145e1b685ee8123194408780910a2e1a8c03e86098d1214fc354867b0c2e0eec540451789ca160428b86090c7e0db4322460989ca1604223869f06da1a9a28bc6530a2e01f43044653821e01f4173451782c605945668aef033a02a453f40918ca213940488af70936043c28f85170a0e01f4171465180360fbc272858111c9193e303876b0c85182615886090c9a18ec30782c10ce119363268607056e18e2326c2b5059a1832319c16902ca059c09a813710a9187631d868b058619c2304c16902ce0a9c15481370a3e2bda2c0c09d08ce2bda272c1ed00721394329864d0c6619441f883e507de0fac04386dd0cb205441b08655118613142c0865b021e112c1db8a8b0c9d139630e8a8f09ca2a2408782e689cb1934328865909ca2a3c32c86090c3a193408c8657021e126c1714a8f80fa07aa544c65b0cae19443268659075a2df230ec1eb0c3a19340b18a89159a01f4329834f159118760f6864d02c6004400d80810c122cbc32d8659151202a45238651028e0594554861d1596068423782f90b36157408c8a8e965f193432885370ed6195c087864f15020eec32c4a8983d605943268633165e071c57780a9151229fa597c1eb0c9a059c0b28add0152298c544c19d0c3919363198651056a0b3c163864f0cb62a243264a8f8a0e13a432b4a8b89c22eaa347c01b00220202087c10f0d1d2a260b4816705ba2e0a230c46103cd2a0e0a48530840308041574a27807201e45dd49e18a762622155c2ab054e11042a646a583be07b2349c03909de13cc4f0468f82d2059c27a82ae8be72cc455345ed951629da1e9c4af04950d5e29a83d28617129412e84bc86132a0c5448321151d00e6184830b0be600e41c086a4807300e41ab869286170c241bf8373007217b2184c3090616289c01c868e86cb09ac13b85d886af0d5c1b245bf85b616fa17bc53502920bda4e3c2d10ed51396272859510bd270e09d852c8d370ffc4e34247895e091a2d8c56d06f5) (ReplayFast.packedGroup 6 0xf9400d83eb0022202c12389ff0bf212840a481ef0102021c24f40ff80ae05940b48091030218dc0e983eb00b617e407f824713fe12840f5814980ba015c32482b102c605940548a410842073431d40ff80ae05940b48091030218dc273864100b617e4066805d0562093c13d863b0c92052c0a484a3034a023a02dc16902ca09e4405405780ba095c1158057012206040b1816502ce2a9c12c805b036611cc07f810f0ce103fe0b1816702ca024402b81810ab62a9c12c805b0366095c02e82b1018e1a14338860f01fe0b7434382f70d15059e2ad80a90705016e04880570302058c0b28167034e2a9202bc05702d20594405855b04ae058c1f283eb02ce0a3c1228aa500b62acc16f842f085a19b41b386690b8e0e540af424580ba0914048428f80ae05a40b2880b04ae017404881a7048b06cc33283c505b6043c12241a78ab605940b3828f15b6069c054836e851f156c0b3819d033602a453042578122074c0f5805702d20594156880b00ba0ac404881d3051e05b4054825703660bc4332810f0cd607b433380c70c1628e433642f18122058c0b2818104a62a9a147c05702d20594156880b0cba0a3c32f42ad82ce05a402e809103a607ac0f680c705c60ba4156813b09d60bcc1f283eb05e211b41a0842e85e300e402e809103a607ac0f680c705c60ba42a1805707e20f94238841b072e0a0a02bc0570ab5095e0b1816502ce016c552405780ae0bfc04881d300ba05a40b381ed018e0b8c174810f05520ab412b80fb051e19ac305866d075e1f3202bc05707820bc21e2c05d0cca0b7433742458cce11243054057878a02440b1816502ce015c5538aa50366091412b828f04e217f202bc09103a607ac0f680c700ba060402b82dd021e0aa412b860b0cde11264e3866a855302440e9816902ca0fac0b382a880af02440c082f103a60f14210805d056205a40b283eb0892091c4ff84a100ae016c0d985ff0ce2073433e405b82c6059c55981a100b51126048816302ce095c33285fd036609c455943c58122074c0f582f101520e0c1e0c3e507d6136c217438382c605940b38a5f038e0dbc0ce81a716610dbe0b2816714c2066c5294057802e004402b42ff8122074c0f5809103a60dbc06381ec85e302440e982ff03da07ac063836f05e20e0c04881d311690e0e0b2816702c62b7c5358a4286df00e404881d300ba07b41f8816907ca0594140828905c60ba4257841b049a05040fb42f18122074c02e81eb03da031c2c3809103a60bfc0f580a903da0bc40b4816302ca059c48181c706de1454289854513c60aba1b7c01708e228cc0b184c28603052c38842ff802e058c0b2801105fd091604881d302d205941f58167048e09144ff81350a3a0abc33e82770bfd0b7e0b1816502ce0b7a178c165002e058c00882f105ff015c52042f182ca05a42738ae885bf2a940d18ab8855309144ff81350a3a0aba147c09102c605940b3818104b217ca12bc09102c605940b386670c02060412f85f28467139c1434201819e26fc0d189a8818f02a406341018272270a07ec16902ca0a0c0808200818f08cc043807d018e058c0b28257148206ac481824f07a20d3c07e8697084a28ea12bc3e507d610ba119c39702d2058c1f2816507d608cc2178a41050e139c1cc42338a8a08cc00b84710b6a1c12119c3eb12ed08064b3805c83e7042c10041d784f628aa0eac09b1649074603284aa812b00e40e980910129073e12b89a0839b09d44d8414984ea27120a2c1450a6104a612d85d2824314f428541018a3a0932063c0c7010e01f434886a7089604042bb85990d0e0174158853705fd040602e82b10122073c0e881b30cc60b6c33c40fd8d160edc34040c78c8a18ec043805d05622df432583b709f9021e04880870ab6131406381b30c8a18fc1b084fc818f156c0b482df098a01f40ea40878122074c0f5816905be017417082b101221314043810101fa18ec063863e81fb01740b482df098a0b84043810102da03f2080c05d0562024433c86870d3209941ee857b0af216342c982ff05f2142409040fd898a0174158809101fa1a0c1ee81cd0af503f602e82b10ae9021e02e82b10122198c32f80c70cc1017604881d301fa040409481b300ba08cc0f5405d8c560dfc02e81490bcd01761bf862506c2179c239808700ba131431341018ab6021c03e816902ce01745c181010cf619cc07e8639089217c2080c16902ce01745c181d7010d03f6043816902ce01745c1855b025201f407e82b50202075e26281d481fb156c043807d00ba03f43438681098a0d8434141d58cf219d41b08672829301f40434129829204a431e4149810e0174322855b06f20d8432384c50c7d04a6043807d0ab504660498584820319ec33983790cf103f6344868106f21a1a043c08701fa05a40b3805d1706193431d40fd810e1914303814902d2059c02e8b830c7203f4080811902d2059c02e8b830c72058c55d828f0122059455481d503ae07cc31b863b07820244178816902ca14fc42f859b0b2604a41b7854883e7193c0484119810e1914303814902d2059c02e8b830c7203f408081650d1e0464571828f0c0e02440b2863b10be166c2c985910af2023431f809308e6230c19981f30c862d1c31e83b915d507ce1d783008233024408c816902ca139c320863b0c36)) (q (ReplayFast.packedGroup 6 0x276c183802103f225b40ad8113068e28144ec83b30b42169c503856d0ad600c40c48171036a0022061c22509bd02be11284df005a149c0a08225018205fc125805f0046067c1fc874b043a1d1c2b485530ee20c3423c821e804705ec4d98225015e008c26f40af844a017c0fc80af12c20ecc05fc321136902be112805f0b0605fc01685270282092c11284df00be0fdc08983470b92169c2aa81f9015e045405f826f0166030c190821112da0b761d98a0684df05f44f640bf805a149c0a0824b044e09ba057c0bf000a02bc05980b5041a28b44fa41f9844a137c0998141008e00b407c822500be04ec1e482dd091a125419781f90a46281408f821d02fa26ca16ec1330282011c01680f908690a2e16e83bb075a1ea2112c2250516264c0108b6313650a2e011802516c62602112c22505160c144d9428b844a264c51080b5005a281426783cb043a0e6407185a512ca15444e6856703362b045144225863e0a2a10fc5a5015e1dc4112820684330d2c10f898b0432263a10fc21d043e28021a5c9ab1302086c4d7430d8b4a001405a834e8517224c14589b5060b133c01683cb073225fc5c0428b912628740168a0702260d1c1ff80250b92169c2b5828b0e962652145c02d1126281c0cd8965139d000e145800283170f845b0402d879600b4269834a805b00b43b783f0805b00b402f836f1126062c50e832d12e5062e016805f06de0e72016c30d0b060f2c269839901c603dc511802d066225c2016c3f90b06067c1828113068e0f2c1e6832113b20cfc19785a1041a25cc4b4856d062e11e4016801503150e7e1d68780872b0e5442c439d863e0c9c4b8439590b60eb4430436f81ee0f2c26d8398869302a45c7433f93b22e9434d42918d761adc1d686b884df101423c8805040d085e1fb80230b9105b634d83ff174a2762089c21702260d240b6849b11ad085e089834902da235c1e4893b028204cc09d8527079a085c08f8917067e089424a822b1286092447c825d089e28320b6c20d02ee0f241e6833f07920d24089893b11320a444db839d1375044e1ca811306920f240b6826f073e0f6c13883c084df05b40898349093612343a1891b0eb209bc466416d826604ec0b6845507a905b61a483cd07ca0f340b6836f075a27ca1b7c3c906920f341e2416d891a0fcc0898349079222740bb828906de05b44d543f382261402091c6f9075a1bca089c12302250fbe01384a700a9048e09d812307aa145c0bb834907de26ac07b83f192c20cb44d943ef879a27ac4f7816d07cb0d9c46943db922a0eb448e43d586920f241e689f3075a0f161b3892c878320cc1d6882a877f004c02a4123849e050409983cd01f202a4377411382260d241cb87d502461efc139877e8247044c1a481230f221efc10b83bf058e126c1ea43bf82a21dd41a483970faa128c2948519011e1084238411382260e561b38394873f1db43b2429182da20b210bc3490792085c4a2893b076a1f4210bc2170fae0eb43e7412386920f241e6833f0246265c1e0893b073a266210bc3af077624fa091c3c9079a0cfc1a485210a320f2c1df812307b6256451883c50a0e05f424d848d056226dc1e08937113224bc49d89411286235c0e3839f0a72114c251821713be14444f8858d052a0a4448543c187b60f241e6833f0a42146451883c50a0e0ac4246849b06920f2c48983c107a224cc134859f0f4211ac49c43db82460d241e483cd073a24f449d836d1259048e1a485210a320f3451b83c50a0e05f44dd849b02460f0446b412391020f340b6812287ab0d241e485a2878b0d241e483cd088a2dcc1e2844706da24d21e2c897075a227a1e0c8d906da234a1cac34907920f34496892f075e1f2a1a7c115142d0d261ea834f069228c2100c8b704010e0e1158b5486df20f41d5883085ff124c241801a85e30474228422f8802134411742df860601c45ce42dd8f560ed446f42ad87b60932154c31b11750a3e008861a84fb010437d425781360072129c07300f20122003c1091781000600080070185091e0088622848b14f4090825d094a08da0f7c415164100e601c8480834f00e45bb4169807213b206dc03901b5059e01c8bba811300e40444149807212a20a3c039173d043e01c8ac281ff00e44a840d180721f72063c0391759021e01c8464810300e4068405b80722052029c039169d012601c8b4c803b00e400e401b80720fca008c0110ab5005e19b81188023015c00881490122074c0f6849b01fd0046008805700ba0ac404881d30c6a094c0f681eb0c76031c1718607021e051c32182f90b3616f4322853f10d5004600d805702d2005c0b280110c6e016c31a80810552202c2fc826b08e6021c2f480530091016e02b816502d218dc273864100b603f40b386488093012452a416780ae0d4431d414980ba0b6c16e810f0c0e192c32189c70c75016e1f883e507de0fac31b805b0bf503fe02e80c705cd03f60b4816504f6091a043c0c705c60172040c05700ba0ac404881d3049e0bfc13e81ed03d618ec32480c70a7a0b8c30382fb021e051c2cd86430b7a19141d78aae803702440c0805700ba0ac40e983f102d2059431b84e70c8203fc00d824f05fe09f40f681eb0c76035432480c702ae028c07e89a50946181c1b181470842023a00dc05702ca05a404881d307e2) (ReplayFast.packedGroup 6 0x1345374005806211540c281e909be10cc5cb81f707ea02a4266890305620f641ce83cd00ae11d40248005069e03ec05882f7169502c63c3877b04ba1df2002c455015200c40c281e909be10cc5cb83cd04a2015c07180d711c216d422783f90a5e20343a585690aa61d1c00280b1077a070c5a0882083ef11540f484df014602ac1ec803107c210cc05484cd120606142a185b508e2116424d831d069e046c1018b9703ee0f321f0c0650a9a0f8427183e7063913362668455015213921ecc51b0a5611c2101c4550156028c0f484df08660d8c24d83d904060a0a272c369038e248a266c031014607a425384de863b010406b831c894f15341f3806509c6129a240c48115610ece26681c703962b721c6c3c306331394198832d1639092e1ce81bd06622c440e28b2c837b0e34536403182f611540c281e909be10cc0188287051206f4111824c837b00c4143818b81c20e62018c03108aa02a40c281e909be10cc0c5824b078617b41e6832d123d062e1cc838b09bd01a657c8abd038e2c62018c45503d215340c289d510a6030c1f380a300ca138c0c580ab0152137c2198319006206f4020810700d20a1c1e18a4106be0eca0c2c515030904a60c0812889cb29cc1958a7480d301a4270c24b15a6093226fc45509bb02a445d4247848e290c0e48a46848f071c0e58a6280af091c02b862f13f2097430f44d782360a5c173404f809e031c13182e689a3251c1444455899e11521c6c1c514fd090e13b82710f8d044e1a7838d069e0abc121811288970ba417382210895133655281c91551130e28182e689632bf40e28b1889032b840e28aee88ab2d8c22a80a90902104438e44a9868e05b2253c393062912461e1893107311206240848309220c9c56781c7160d124653281c71491120e543832716651206196831f151a292c0e38a6688ab11dc0f4854c88a7114c22a87b305861f2223dc7730eb908565af821513c111e638d871f04d21ca2130c1f70bb209cc1304475902e209c12e884a837b06f414c80308407080c4d2447381c212dc0fd824c88d7103c25c4465831a007222ac2b5059e1ef2229c2cd05b20b0448441bd837a06ec1f38a1088a30b1c16982d50f9104960368124827f0a5410283ed0f4d0286098813f01f101260398079005e043c02480a0889f01ec03a810e87ff0abc27783fe889b10040b5849e879b0f3453b43e187c201a21f1c3e3015d036e03980da889713d44de444992de279456a443f87120e6221ac009063510b601f81928857092c12682210511106e2a0815a882b09e42f244058dc6097437543ff89e6006a1f2c3e707c90fe65518a9f065e28fa1fbc2930add0fce25a84b100350fc621f80b487cb0fb425c43e3871a0e62089c0b5055e044c25c43e1853202ba1edc4cd09b202d20c5c18b0a990f5e1eb8a7b063e29e21ebc327065a2c8a1eac2d90ec50f361968b1e879729c41968b1487931f141608904878b20a448743c185b21ec21d9cb17066229c20ccc10713f5059e0cc816700a602ba1ceca5106622b621bdc8db06ce1ba21b7c137025e047a1b4c36914920cc4568436986560cb4527434580ca110c5ba8baf06890d7e4c382cd059e1e22077c0ef01e602ba041c17101050d3e05580a3015d0d2e1a58a0306d622821a5c6d30da90d065cb897b081e10ba19fc36906ce255a190c3690fb10c5e2368a08861b10fc1a2430789f60f5a182c2a503810bbe4c1815c85bb060429b825906be076a145c28b129e0dac384428b86fe1bfa13ec2f30d2602d2137c0750039098e086810b00390956362836b06fe20d20a1c143142502860a980c7014202ba11ac12f1745089e17a80d5015d08961968b6c843f087c1be83690d8e2e8441a421f90821b241b38ba1106d086613c8b7e842f02540f3421183be01c201fc03f007602ba0fcc53b13ae2d4413141f784a21ffc2ec825d10050026004827c83df00240f741b580122efa0c4c009089903d600480f480d300240344171801228620b5c00908e9057600485e082b700245b44143801223020a0c00912b904ee0048b70826700240fb4113801211ea072c009119d037e00485ce8187002426b40c180120d0205fc00916b902d6004852c815f00240a1405f86b6138a018c00904fa0c62016c14d09460572014c3e30855008e114817680131244004822509be008c072805f0182068c0188255005200b41d980af064a2872057c22500be044c1a383f7067e02fa016c22500be044c1a3897112c20fdc19f40298012008c0188225018208d40168527028205fc125805f09be03941e583cd005225c44b4822708f2081c00a8321062e25ca014c00901c60f2c1cc8029080a125406f40318046089402f80c10346002426f80e5006202bc4d9897107f21d2c1d985630b622872057c031015e008c112805f0182068c00484df01ca044c1a383f7042e0cfc2d089610ada0ecc1bd89b4815f008c112805f09be087419589b2806300b42938141044a03040bf824b0046137c0048133027605f408f803104ce28ba018c133027605f408f802d0a4e050411280c102fe092c00480e307960f241cc8495091a0a2c4624023805a2814112805f065e25b419082dc801300b40578023044a017c060819f01860bbc4f4816b07f2283405a87470432149c0a0817f049611e41068205052a)))) (q (q (q (ReplayFast.packedGroup 6 0x68c52b402b809a02a4055802b07ad02ae208897680a3088c273404d805602a4585404788e2115c22c8038805708a4000802b008e1fbc3f4804d01561fec29e826905f6165c2c985cd0af201440568421131213043f584a1172d02b61148047009a000405587fb0fde00ac3f482690a7a0bec2c9857900a202b43f58185172d02b600087ef04d214f417d85970b9a0c2a055c397009b000401580470fd21fbc11487190296099c17c85970b2615e4028804d0ff614f40e783510251013602380010fde00ac3f4871904ce052c17c85930af20144114804d0fe202ac06480cb07a61faa055c7e904ce052c17c85970aae039c05e84c880a300040f481cd0fcd013600087ef0e32099c0a582f90b2e155c02680e7019a0e443fa404d800202f43bc87f7161a0d841db87f3098a1ff2023c04d02ae08a405488e9009a08a401580ab02f202a4056846f08da011c000828f03d207dc17482e3026613ac2078b8511ea035c08980bf0a990136026802b015611b403e82e905c604cc2078976809b011c114802b015605e405480ad03d201340288b91001603744c8814280a300041c6842100a101360008047015202ac11481e9009902ae01580ab00020a3c2538b98815700ac0bb80a9045207a41008a410256150c2388459015504ae0f48229005602a40958a4104020ba41728155020e28940b983e70a9a0f8412082ae825729040c98195085a004c00a83e707d204ac0aa81bf040e0dc41744047805608a402381790152065c056c0cf015a06840cd895e832f00ac023846d00020a3c0cb846d00020a3c17286930311065e0448188808f08a40be81e90152290421988ba805700040238229032e00ac21081f90e32055c3fd87ef015208dc12e8202846f14f417d85970b9a0484101c8e90fd507e600087fb0fde14f40f487e704ea0bec2cb85930b9a15e459487f513ae1fac49881cd82fe10cc04685c70fe504a63fa89310fd5011e0cb822900020a3c02380a90252113c1c641a9864e2b3a094c0a9008e065c1148001051e04a42278383073104a6054804704520004147844f0452065c01580a903d211bc1cc846d0842000412281290966171c1888b6307160e2421780ad069e126c0d4412987ea04a20cfca5d111e0964438412984060c04122886503f21cca023c02b032e08a400081e90252055c0548b6311d22de4023880d14be08941a68a5903362922023cb7908422d8c0238a5f069a213c441889d10ce14f42528181046e2622094c1e90002105400081e90452065c01580a9009a0e342108b6300a324c40238a5f069a073444e84a3112901361c68b7902520144201804c815702ac0b940ad819e25ac0ce89a880a30e340948b61009b297c1a6804796da29ca015c197045200040f4802b093601443fd804d0fde0a3c023831904ea113c38c404d8002014417040478fde14f41478047015a0294026871904ea27044dc80c908661062028c02b032e08a400080a900a2126c06a8219030a067a028c38d06310136028804c871b0e3444782710e790e3613982770e6500ae0cb822900020a3c054838d089e02a411481e900020b842668157085a00ac1fc442d948208040c9899d08591336054819704520e32015c15716c20f7c01544c980fa1de2170c7f70fe22c341db83b90ffa0b843bc441f8a8616d2101c88f0e7a080c4384129909e220c44e886702521cd20cbc48f083e11b42a28001051e132413e82e700fa0e4420f854508da000414784c904fa0b9c20f81550a8a11b4000842703d20fe418d81970b8a00ba23ac3391185107e000828f0a8a11c422b845905fd08a61148543083e11d417184eb099a0bcc26bc14112ed1336000828f094f150c2538470848b222c42887f710da22ac0c0824489670f441b388851146274c43444a7892e121402d4475893608a220fc22905c2134c144828305ea03541f040bf87ce0fb425c80be845308a420f43e182360d3a114c3e101e208a417282f308ab041c1a742298452046c017834e8603101c1808739019621b21f0c3e1083f08ac17443e180fa0f84143828903d200041cc84b7128e105621983f98b8e27aa0d4c1a902010fd61f984070e72012c3fb43f38e66012c3f743e189b6151400085b513d50f662a2846d099609f20e6c7351106073444e43cd81aa0d3a016c88b110e223c01687328603101c1808738877b0fcc270439d88a21e9416787ae86cb0174513811e863b0b043d242f780e601e412842a383f60a9a0a4c3b702910a7615180bb0415098615a82cd0f45094617a8053003a02bc05d824c8497209c12f88f68407032c18041f78236070e129834e837b1c94410825b102106a614e82e702122dba0cfc2e905ce07ec20a4197801626440044173832e002c4c8803e82930ef43c1405786ca015c132826d0ec1015e02b85d881f712cc20f40b395ca2afc0cf8b1c8163068c0d48aaa80af09dc1398740809f263440d404d809e089a024c14904f900c6128826080031154000854508e211642da8ad709bd00060bd8000805700ac0b1802301f2043c18e8067118500060188455014602a40f484df00021334253824a804313941254005837a2942000c09f08aa137c05480a3006213340f48433120607dc00283f501c60f641ce83f901ea046c26b82e9041a00840b985690a9e154c3a380010166) (ReplayFast.packedGroup 6 0xfec41241a585b20b3446841a3976a05820d0c73511da1fc20b9c1a10e4e05cc41141a192521dda0cfc89b06fa2262014c3e900510666391880f04b620720cbcb4306421f82068c0d106b906563e987cb06da1f420b9c275108d056e06c842a829b151413e414b82961e32046c4510119052e1638260828f088c117414388fa0a72095c2770dd904a602d888e822b0e3454940e9801a0efa073c0e901cd03ae13a877c81d311ec13882771249039e410884304ea1c92072c9f9028d02ee05d80ae81bb06dc17e40cf87da110423580b481970b2c3fe40c181120302020c8610082215a056c2bf1001023606e85cb112101260ca888a805b09b405f888e8057039c3994001800200ac01687ef0092032c04687fd015a0bd407583cd0fd2041c50540cb800200b43f7802b0e32032c3fe80ad005a000406587fd0fde07a43f3802b098a1fdc3f980e50fd20acc13387ed16be2324067859281cb00b400080cb09361ff2065c049000200b43f781e900560ac416582d105721fa43bc87ed020e07ec1554049800200b43fb802d000200ac3f78049011a1ff4056802d000200ac3f78049011a1ff426287f300fa0d843f8408d851e0b4415c87790fda0bcc08381c2809300b400087eb0e32032c3f7825b029600ac3fb8b5f0b36164c2bc8049011a02b63bc82c909361fa2046c00103d200b43f3802b098a1fcc1ee83c703620a345074049800200b43fb8001005a00ac3f787fd05a21de416587e906e604aa016c02d005600040f480ad11160124447853b01ca215c0748543011a0bd408a81290f1e0af443a84eb09ad04a600081f6822b00040f4802b005a02b4024888b111e14ec072820101d1023600081e9005600b405680491116223c29d80e501d2215c136884d056221940c089a10afa16ec0468885098a1e3c15e886b10ea0b7c44440e990ae224415f82d705e61e3c08383cd109a03a41c9888681d70354054821881cb00040568197000202b4024802d1116055c05485a9111e109429d80e50ba20dcc2de8883150601f43c740e9911e128c0cf8865097a06042b040e5911e067c4c48864815b00ac0008049022a108423780e9017e02b409484eb028603ac072414390b60acc43d41298562141a072c15101c9045601582b1039a02b2075c4c5035903a624d80ac819f06c454240ad809200ac0008173015a065402d815104e6076c2cb85cd084a12fa056c049005a00ac1588001015a02fc00380e9080e033a074c2b1072a07d408382be817f099413985d8815b00b40ab802b00020a3c0f48253017e214445680ad0572115443d40bf86e604a202dc79d05a222ca028c2b712c501261cb802c80830b443c5402d80a211b4210802b000207a40208733109a222c0a6802d11220fcc267838d111e14ec26a8b5310ca221c25b813310ea01243c782bd0936215a024c001008200b444881f7111500b6000804111161ccc028802b051e01243c783bb058a21d40fc83d9050e00b425b80e103410126000804111161ccc0a6805100b601241c6405b800201041f9888b0a6a1ccc0a681e9109a0144210805b111e068c26a8b5310ca221c17a80e1069d016e0a6800100932ab4214846f08da000414788c306660dcc44184750ea601244448875075a0e842c783568083014423784210056000402080bf00b61c4c26780e58562141c2758a3b0f7502fe1c6827104ca123c396405b8082131400081ac808300ac0008041032a039c025853f04e203a4203811506ce0dcc3cf87910f261d4c3cb404180a200ac1588001051e01041c6827104ca09640a1872d0e5e1a4c0cc404182aa00ac00081a50002016c0b9802b01d6052c0ed85970aae0554028828f03d206b404985c706e610cc2088041017e0c4c14384b705ed016e028846f08da10840158001051e07a402d814b01ca2144456804b05720b7443d886d0d26056a072c42708de11b40158001051e06b42e38373008212b413e807d10ed01060498155063601f402080e510ed016e00080ea80a3000402d873300a2222c0e7878f03f22244100c41f155907e60a681e9000200ac15885b305ae0b141b385bb10ae21d444285570b8e23f4219840b10c907de2628aac839f000402d888b06e6073a02dc05b00020e3402880c981520c6205fc14b02aa00ac0f480010126171c2198931166e032406580e510c621ca02dc02b00020a3c02d81f70722039c1388195009602fa02dc54508fe122c02d847083ef00045c481ad80fa27aa0d2c8ad05960ae442d85bf10f503ae39c840700fa06b2016c001110e1ccc445814d111e07a44268aaf005a16ec44285ad0b8e0c3c1c3402d8e66221c066888b029a223c1c68aaf005a16ec2db85570af203ac0d2808c839f01f444141cd8a860d8c28f8506835b1cfc1db873483470534212810911120eb41ab8b3d0b7506860f48001109a1ccc447802b028a0b142db88750af213840bf8433011a171c4424197893622420a1c73f05721cc2028c4d3028607a40548050832b279c456405191760a1c144843300a105e60668b3682e714f429b88b28287134c1cc412b82aa04a603e85bf10ed044e0aa8364817f2d7c2cb8557080e14fc07480bf11b9039e39f82d10e19037616582c90f3d033e45682cb10b502fe06681150f2902b617a80cf030221b2026c04d14fa0684576404d835a)) (q (ReplayFast.packedGroup 6 0x32a031c4cf086101161d18342805f22143c982b710f1008e0178749014a008c07780b9018d00be011807300f200bc0b18745021d00be1cb802300e601e40ab8393000200bc07c810f01a60fac5db82a8805f028c011802f072e01f41c9800101ea0424022827903d6126c2a3810506b60cd2022c023005e028c07880f5021202bc08980f101460e5c011807d02ae0e4c14181eb031a01140b0811f062a0fa408140238152008a020c9ad0fc1008e1cb80010862008c06a82f5069e07ac319839300820a1445d40418082008c0f580d505ea0d3c0518157072605c40008063048a0c6c10283e717360a7c0e04063804603540ab839300820bd4051817100f6094425a82a88083008c0f580d505ea0d3c05181570b520e4c005818d142604340228205008200c4585404181aa2ee41a9824d068a0cdc03640238152008a018c08d0081008e011805d00020e4c0188063089e08d447a817b142625e4244823104162ebc0ee81ad0669018e018822d01e2055c018802f02e200044d183970726028c0f5834f117608140f18489093607d42a38111054a07ba018c397000210c45e280310631008e0548023072e000421881eb03a60244227831904ca0dcc4064023814602a4130802300c600bc07a426180020e5c011802f01ea098414c8b7500be0d4c19a4261800210c40f58393040a22ea0d2cb3b06622a1a020c1a5008109161498334844f066c578421390ea0af43c74205850a079c1368920821b0b8c14c810b021a0a5c23288548273098410c411f831a2e6c12240b9802218ac1be821280db0bd411380b900d9016e02d82cf059a1f92081c1b5040a047c09c810303d209e410542058442046c1138204851b1d240574245862a0112001c439000501b6036824483eb2ebc5ba81c109e20e92082c105168a0f940fa41c7838e2bfa0d2c1a5073909ae1dd83b90df109a635c86b5076e1aea0a4c14904d61e22091c1230e020a3437a412384d2048a146c3b10e1109ae1dc884484d30edc1d58702838b1d3c47840fd81fa0bfa001c1c50005089611282be819f118c06742138ab60004316416782ca059a001c213000509965268b4a84c30b4c0a582bb0f65095e0f180b4844b0b1c15d82d5121105860b0826c8433052c463831d10ad06b62c2835908c60c6a0d3c32b0359025e04b81a706b106ae1bf837d0d91035e02e833701a2035c27b4097812e095a098c2ad050503ee5a481aa819f0c4407d40cb85262d2413640bf84e61c52016c02d01950286036830480d302841cb8068814301a405080cf02a623a40008131014201a40a980cf017e23a4406413186ee0dcc09841378d8604941bf882c81af04dc153404981ae0122088c219002600540884131880a1c1a06bc0d7124e0b643e140d7859e0b343f140a180d2000404280a1030a0d4c5cb8067171a290418c829d06fe2d2a067c0a10631032e3f787fb04d21fa205fc1530002156c13040a1800201a42368131017e03e447a82350142035c13240bf80d204c4065846d000203e447a82350142035c14780be81970894034846d16c609ac098846f08da01a442980f911d2035c06787a7142a00c4235813b02660a6c065422580d200042ad822501022dfa112c13108da01a4112826b83d608d40f3422588de11b442980f90b52035c06782ab04d507b61b983770da906a60f681a9149107b618f832d149504c6146846d025e07ac0f3847702620a843d340cb83da089406542a188de11b44bb844d081e04ca146c46d025e07ac0f3813108de0a8414642ab92ee050414d84c28543074426b428d825e07ac0f38477026209ae5b187a704620a8426b4265851e0d743774261810203e20acc15904d61c3a0acc2cd07a904ae09582648197032c1e5406980d20564023c5450002156c02340cb84c21fa406587ee84d70b3c38b4159899e01a6248831916c601a2092c37706e61b1a034c49100d20c6204cc89906fe1b42034c1eb0e9211dc236800100d2056409281e704d602645bd825514be0aac1a581c70b3904960e8812503c20f8c09d406983d60e6400082b9051a01a412a81e105650ae60f5846d00020ae4135806906950ae60f5800103c20e64159834b044a07b2159cbb112ed09861308827058e2022130c2d5059e200a129c3bb073d01a6129826100d10abe2428497003504ae157827102550abe35682730d610aae5598adb033a298214ecba90d950a3e2088434817f0d741a5402d817e00b442b428d8fee0dfc35e427d8e721cdc39d426f80f609ba136c46704d702740f342658d561b2c13a86c0848f077c0f54005848e00120f7c0b503de12e2130c1c903962aca129c4b1158904460888008848b0a7c0884241888e0b641c241e383c610f211bc03f172108be1b6874c83ef0ed438041ed948a29c40e58a7683d302e410441b783ee07a40db41eb83da07aa114cb7506b5086610c831a84470cfc4a9837d129d080e10181f083db00040f6421989ee07ba0b0c16106b5081e0008203972607aa0e1c1c306e6252a100c37311c506660de881306da0662057c11d023602ba05dc3df0b5d02e605c80ba83f31ee41e48a5a83ef215c39682710fd107d60e6834283d309ac1328732839f1d6c3af836d0eb9073621d83f0838720bc1be882c836f267c38c41ad863e2a8202bc05708f206b413a89fc835b) (ReplayFast.packedGroup 6 0x2ec207840d00a901ae0ce80b4808b09e413f824f0046038c041804500d6022c04786d50db20854366408f86fe22ac0e0886c811706b4367408382a616fc13c824f0046020c048808b0a7a026c2cb85cd011e0484212809681372d7c17d82b50dc9023e29e86e30dbe1afc5af815106ce0ad421285930dc2023c2c4806d0a1a143c36d8ba70366049c06e408b8122020c13c824f00460dfc0a7897d0b2615e404d88eb10222354059806d0a1e22e40458b58813712940598097838e0952048c2790046071c0d5408384f209fc0118083124a0dfc3764083849e020c0e386fc810706dc38388ff12220dac0a782b5129a0be40368593117e1f7c2bc818103660762035c02301c6011421288ab06fe1b62022c7f706fe06fa012c543040500660e68044801b003400c401f804a007a025c3e901ad005e2928090801f049409b40098936001c00b8001000e088c1dd807d032d001e00380011232001c1b9804b001e002407c837306fa000459381ef012601ac49c8bb103060cec157406b86e6008c000837d0ed2078c24d80f0801f0024003800106fa0dcc4a44009800e07bc02580091742147c4ad400983de012c003809301060d540aa81090012044c19d833d00020df41b98b1b001e0a14105895b03a213d4069806b121a22f40d980a91245020e2c2851f1715003e04980da800f012c0f786f7000e13a422d83a90676156c15781f7094d001e1bf83730096037c37b855b03de030c003855b0186003c04d80ca801f042422d855b06ba025c09e836f001e020a04dc109082228941d3409788b60a4c1ae812f0136025c03481d31175032e0af828500d1030e22d895b0a3a144c1c78311176605a2003c13f07a20f3c0f786f701be012c373824f03b6165c2ab86c302f2065400380c303d60b6c13c806c8187012c5d782e48097012c0dd837f0002048a025c0c3004600041b9837d02860f3c1e8891903b6165c2ab8571004600040a1812903de070c025817912720e4421181eb02fe06ba061c1ef0dee07ac149835b02c2032c14280c316cd06ee1b9837d16e506de42181b706fa211a0dbc00106fe1b2a094c19502521da20bfc17f02c1065600086af06fe1d9a0c8c1ef17421bda00cc01900ca085a0b5c46d02d5039625780e4831301f406941678866105c1ae4141802a018a065c16103be032a08ec141085d01ae1a181f500d500ce22d80328107081408e8082827f1bc41bf893682530df43b3405b80b604a206cc35f11cd016614a87a700ca04fc1f680590412157c0f4800f01b208041784087898e015423f848b010d010e20e804302cd061e50f872b04ea209a0b8c1c50379050e246811f8936015a07cc0f900021ad41bf87d0811302240c4410f844208ca00fc01f147903ce14881710e060ebc38440df84d209ac51a8708814f170401385d51336029c06f4015802a000408f4015899e28542008015093e0d240878977072603cc4b2834108b200045b1823108de050c0c34015899e25dc23b80010a86050400a81ea830f009c17740e9891611fc043841a808301040ca40b58766120202cc1e1037501562828503016900d60c3837f070222a2016c1b7072e00b200ac0270bae03a400a8059006a01540c84213859e06aa0b5c40102d6006a0a1c46b028602d20d6c37f111504e6011800111e6008c000827104b21d42059c14f027102c605980b1035903063a480c082071d2408140918e920242041c749010507a63a481e884171d2414740db8e92036a0e6c749039908163a483e0807f1d2401f41678e92059a100c749069d00263a4800881eb1d2407a416b8e9205aa0a0c749028104ee3a4813a81bf1d2406f40b58e9202d20fbc7490a8613a40a041ab86f60dfc46d406f83561b1c1c0884080a3114c077805100dd06263a4818883df0cd400086ee83cf121c24c801a83c7033429f8436823f1d2408f41dd952a0cac54c831f01562a5a0c3c9cb0dad04e62128138802f005c19b818683a7162c11b41cf8a8a2e4a0acc15915f5072600080230e4d071e03681ea8383053c252813880e32dd40388bb507ed068e22181a30f4d05660ac81cb038d056655b81c9158d030e17a84b70185000e1fe800281af0f7c06b4097804e025a06dc15501b500ae0ac802a837f1c6401186bc808301041bc83610fb506d61b688ee835b089c568405580aa152a01ec28504da00f4102419f96722a441918b3e83372c3c5348323161105c61dd81f681d703ac3c3416383e207ac22e81e6815b089405688d110c20ad446540ad89f202b416182cf118d02c605880b282bb039c1bc817282af055c1388277120d055e3ab82730ea9052e0118001039d04e629e8273134d04c6218887f00d1047e013899b01d2029c0ae41118a2a04c2087c00110fe0164034410d85920b1c07740c18002156c26580c1029a0b92082c02303e103be3cc80ef06fe000435941038956095a02ac1c1037e02540da4015801e005402a410187160e62017c1f9005e1eda07cc7d306fa1f42078c0f106ea0802078c8d706fa2362077c37d0f350356166891280b7016c49582d90f8d034e0cf837306ea22a2063c9f7111900be1b6802f018e1ed415a87c0818f0b041668900815f052c09c821304310296011800104f902461ed843e80df15cc448404580de0114080408d9372066c224406d8452))) (q (q (ReplayFast.packedGroup 6 0x44143828900020024016804103f606e4085826f031a12740464009800a08040f5801f0046003c0088287051223ec1498119001201ec19c801504da01bc3d3801709c1005602e818d031e098c0f38050801323ec08c81eb0146007c011800f00220a1c1448001001208f400c849b012d002613680150f4e0a7c0d1400583d6007c02e8023001e00440028287001202a400080ff047608e4565802b04da0102015c01f0002068c1ad8040803f003c011801104560a22008c009001e07ac0088495003e021c174401f801e07ac0048011092a008c140802900ce00c2004c009093600da004c01f000200241be8844803f00bc27c802b003e2e54059402f89f200ac0a480388057008c389802b036213e40008009001e093c06c803b007e0de40178038807f0004004800f049e00ac0d880230e2613e406c803b088e1022017c0010012003c127802b0362008c38984f901b200ec1b680650a6600bc3be881d09fe028c02f8337103d00be017800e807713e441087f700aa178c175402b8002002429984f9001e008c015871306fa20845ad805505da2a0441c881908960c0a01cc00f049e013a01bc00f004612341444035821e0e62017c24f080d00b6000802e805302a4056401f809620fc1298838801f000c016801f005202cc315800f00ea01ec00080a90046027c1cc8039043e0a1407281710631007e1c880a9003e0c62016c02900020df4004402b86fa1e0a007c00f005302a40158029005a024c01a402d8052055403c8073008600b201ac07d03dd00b6000807d03de23ec0c8402b82f62902014c00101920134015803500522d2401d80a504be0282014c037000200ac01a804d02ca03240548023005a123c01480ad00a201240eb837901fe0682014c037005603240f5802d091e01340c7817d05ce00a40eb81fb026a2ef407e40378056032401181148057032401b8023023e03240268037015200ac056803f00ae10cc06280aa80af05940c6808905ce01ec07f8263040100fe01183c2806f03240268037009a02a401580ad02fa00a40b2803f091e0b9c0f581d703f6063c09a849307fd00fe02680a9005602b40b282e903d6140c074402b809a0594064802b006e00fc018808301d207aa01fc2b1091e114c0eb8135025a00fc0474037804605c45a4803b0162029a015c04d02ca032401582b10046015c04483c3006e03fc160809b03f6055a026c0c90152008c520817d009a022c08a8057078600dc20582c102ad00ae0118001022a016c0738173006e00ac1208186811703240548a4102fa0134011808b006200ac028827104be102c12583c110c900a60548001005102ce0008ae7001102c61388259004608bc09c40af815202bc19589c8815f02a40d2403988be118c01c40ad80062c2a04ec09d03dd009600180248157008c1cc40a7804605c40008199029604e412f81b4814321b41b68868803f008c00f409b97720922045c48f02ed02260118721004600040ae401f8002007a01fc03f02e9009e0a08001004d016612380590221009e0138af5006500960008024806f00dc12180ea80e30c2450d832f065101ae1458213069500ee149803a800f001c5be4067810603a2031c031020e02b202ac7f7088e2112025c39b13a2094c1d7878880531a94520401f82e60df4073401588861182002c22d0511000e0a08401099e04c44bb8015000611dc2188005017608ac0a380ab00e20d4a002c40d081e04cc3d3400380aa156c267800307d20fb404580288007133c2008063093e08340a08055002a133c20080ab12ee04c443f8147045608b42188469068e0f5c001840f06a60d1c0d4813b0096007c05b806b0009007e0ac834a800706a400f816d02b205bc2b285c300060c1c24140038336067c58980031669018e00a835300ce0054267840108620c5c04481ea802b005402ac00100c50056267809b00aa08ac00a8430813702140f7897707d60fa4055840106de034200ac97708260052044c0010ab6022423b85430802022c055811d03ee0d4c149830c802b0054034409789b2151a046c3bd050d020e05784eb0061003e041800e811711bc0b5403b832600ec0b340378e1e02fc385400983e2208c01b8785108200242dc88488013210401b802316ca217c5be85970b36155c2ae848d02e600dc3c281c90012045c4034009806e1e141d78009107500de03e808b105d00ce01981a7012d00ce0bd84dd1176009c0468033069200dc058408d82f622ec195831f01360d24046803715e5026e0bd84490136137445d84a907dd026e26e88bb013608741e289b901ee029a04dc8bb04360d244dc409795360c9454e40918002156c265814c80df1104050403380de00cc12a408f80a20a8c018404193d60354020403581a6023c04884bb006a0e62047c8af111a024445280350e7622a404780cd00fa1b5c2ac87f8811f22a4077808f07761234458408f911a02444528b7d011e101a01ac0230069024604883930e75024601a8189012e024445880ef111a26142cd85bd028a22a204bc391115d0246048849b10b9024645480ef017a08344468267021a101c1d788a7175e0b8c0ee408f911a043442e81f9018e22340478135020a1cec1a8825b115e075c437408f911a083c437825b04ba22bc1cb873a811704941a380838002070a02ac4cf12ee) (ReplayFast.packedGroup 4 0x1c00e81eb0036073c0ad400b802a1dbc0c28019004a002c009801d03d6006c0e78011085500760158aca8037011c1434019802a006400d8045001d006600d8015004a006400e80d9003d007600a801b003a007e1158b0a803b005400c801b04f208b4012802b009207ac1bf85dd004603ec038401b802a00640128031004a0ba405640158006011c00d81eb00d2077c00e8293007a0e4c00a837f01cd0076014801704e6007a00dc003063100660128003008a006415880631781006600d800d00320a3403f82e5072e0a0c512820703d601640f98094803703dc056400180360002006c00f001207ac00e802d050e00340c2802f03160a32017c13d03ca10aa006c01d001207ac0168289050e003c237800d03ca00d2016c45d039e030404881ef04f601b200ec1eb001e046c04e80f4801b00240f5845d051a08ec11f801d001a040a000c001013100ae000806a805300043d64023800203ca00fc001035500760008162803700040f640198172020200bc00104a90056000812a802302e4029400f80020212004c00103e1001e05c801c800b02e400d4001800a01f400780050152008c00081ef1232024c3b780d301da02bc0198369039600a4003828d088a1234080400580020044218801f015202b4002820103d6007c02e8023001e)) (q (ReplayFast.packedGroup 2 0x1c00b845b170e0a1c1448399093a038406781ff000a0ce41ad81ea800f00543b7818500320094005845b00c22e1c1438289073213440ea84e708e62b2c0fe805100fe001a005c0150032002c0088013002a1dbc012801c8027009417482e703d6006c23981cf0731004600a876f030a0064012807f00ee) (q (ReplayFast.packedGroup 1 0x343b78a25001e07bc0f5895b06b6058410880210001001600a8007003207ac00d81cf031e0a241cc849d018a12241a98b5706720012003c0150032) (ReplayFast.packedGroup 0 0x12009c0018015000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16782 : (runProg 6 (evenMask 217) (s16782,get4 s16782 0) p16782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  intro h36 h40 h70 h84 h86 h88 h96 h104 h106 h108 h112 h118 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u122 (R u108 (R u106 Z2165 106) 108) 122)
  have u110 := (R u122 (R u108 (R u106 Z2174 106) 108) 122)
  have u98 := (R u122 (R u108 (R u106 Z2176 106) 108) 122)
  have u74 := (R u122 (R u108 (R u106 Z2178 106) 108) 122)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s16782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5223 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1273,Z6452,Z1273,Z1273⟩,(R u122 (R u113 Z2569 113) 122),(R Z4078 u96 96)⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z5362 u86 86),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z6839 u98 98),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,(R u122 (R u106 Z2994 106) 122),(R Z4518 u96 96)⟩,⟨⟨(R u15 Z634 15),(R Z5655 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),(R Z7440 u110 110),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R Z3203 u58 58),(R Z4894 u112 112)⟩,⟨⟨Z922,(R Z6104 u74 74),Z922,Z922⟩,(R u40 (R u36 Z2049 36) 40),Z3555,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5264 u84 84) u96 96) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1315,(R (R Z6548 u98 98) u105 105),Z1315,Z1315⟩,Z2647,(R Z4206 u84 84)⟩,⟨⟨(R u70 Z380 70),(R (R Z5393 u86 86) u112 112),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1491,(R Z7142 u74 74),Z1491,Z1491⟩,Z3018,(R Z4694 u112 112)⟩,⟨⟨(R u15 Z726 15),(R Z5729 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1821 36),Z7657,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u127 Z3255 127),(R Z4928 u84 84)⟩,⟨⟨Z978,(R (R Z6162 u74 74) u118 118),Z978,Z978⟩,Z2319,Z3632,Z5102⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5307 u84 84) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1381,Z6748,Z1381,Z1381⟩,(R u113 Z2744 113),(R Z4290 u86 86)⟩,⟨⟨(R Z482 u42 42),Z5509,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1508,Z7229,Z1508,Z1508⟩,(R Z3096 u44 44),(R (R Z4773 u84 84) u96 96)⟩,⟨⟨(R u79 Z753 79),(R Z5811 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,Z1920,(R u127 Z3291 127),(R Z4968 u96 96)⟩,⟨⟨(R Z1074 u86 86),Z6224,(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u63 (R u15 Z2411 15) 63),Z3774,(R Z5140 u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5339 u86 86),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1403,Z6781,Z1403,Z1403⟩,(R u127 Z2847 127),Z4390⟩,⟨⟨(R u79 Z557 79),Z5579,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1545,(R Z7305 u118 118),Z1545,Z1545⟩,(R u63 Z3128 63),Z4830⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5964,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u40 Z2032 40),Z3465,(R Z5010 u96 96)⟩,⟨⟨(R u88 Z1158 88),(R Z6326 u105 105),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u113 Z2526 113),Z3880,(R Z5187 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5234 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1286,Z6464,Z1286,Z1286⟩,(R u49 Z2598 49),Z4130⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R Z5368 u86 86) u96 96),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z6852 u110 110),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,(R u122 (R u106 Z3001 106) 122),(R Z4542 u96 96)⟩,⟨⟨(R u79 Z648 79),(R Z5662 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7449 u98 98) u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3232 63),(R Z4900 u112 112)⟩,⟨⟨Z940,(R Z6122 u74 74),Z940,Z940⟩,(R u108 Z2223 108),Z3572,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5277 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1325,(R (R Z6564 u98 98) u118 118),Z1325,Z1325⟩,Z2684,(R Z4234 u84 84)⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R Z5412 u86 86) u112 112),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1495,Z7177,Z1495,Z1495⟩,(R u127 Z3045 127),Z4726⟩,⟨⟨(R u15 Z741 15),(R Z5750 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1828 36),Z7702,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z3260 127),(R Z4935 u84 84)⟩,⟨⟨Z985,Z6186,Z985,Z985⟩,(R Z2345 u110 110),Z3661,Z5110⟩⟩,⟨⟨⟨Z158,(R Z5311 u84 84),Z158,Z158⟩,⟨Z1390,(R Z6754 u98 98),Z1390,Z1390⟩,Z2769,(R Z4306 u86 86)⟩,⟨⟨Z512,Z5530,Z512,Z512⟩,⟨Z1512,(R Z7244 u110 110),Z1512,Z1512⟩,(R u108 Z3105 108),(R Z4781 u84 84)⟩,⟨⟨(R u15 Z762 15),Z5815,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u40 Z1926 40),Z3317,Z4978⟩,⟨⟨Z1085,Z6246,Z1085,Z1085⟩,(R u127 (R u79 Z2443 79) 127),Z3854,(R Z5147 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5344 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1407,(R Z6789 u110 110),Z1407,Z1407⟩,Z2859,Z4438⟩,⟨⟨(R Z589 u44 44),Z5586,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z7341 u118 118),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,(R u127 Z3153 127),(R Z4851 u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5980,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u40 (R u36 Z2036 36) 40),Z3495,Z5026⟩,⟨⟨(R u88 Z1218 88),Z6404,(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u113 Z2531 113),(R Z3986 u86 86),(R (R Z5194 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5243 u84 84) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1291,Z6482,Z1291,Z1291⟩,(R u113 Z2623 113),Z4158⟩,⟨⟨(R u79 Z334 79),(R (R Z5372 u86 86) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1470,(R (R Z6879 u110 110) u118 118),Z1470,Z1470⟩,(R u122 (R u106 Z3005 106) 122),(R Z4606 u112 112)⟩,⟨⟨Z669,(R Z5703 u112 112),Z669,Z669⟩,⟨Z1808,(R Z7486 u118 118),Z1808,Z1808⟩,(R u63 Z3247 63),Z4916⟩,⟨⟨Z962,(R (R Z6130 u74 74) u98 98),Z962,Z962⟩,(R u108 (R u106 Z2271 106) 108),Z3613,(R Z5079 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5283 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1335 u74 74),(R Z6624 u118 118),(R Z1335 u74 74),(R Z1335 u74 74)⟩,(R (R Z2698 u84 84) u100 100),(R Z4250 u84 84)⟩,⟨⟨(R u1 Z411 1),(R Z5416 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1500,(R Z7186 u118 118),Z1500,Z1500⟩,(R u127 Z3057 127),Z4749⟩,⟨⟨(R u79 Z745 79),Z5793,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z7738 u98 98),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,(R u63 Z3265 63),(R Z4940 u86 86)⟩,⟨⟨Z1023,(R Z6194 u98 98),Z1023,Z1023⟩,Z2356,Z3735,(R Z5116 u96 96)⟩⟩,⟨⟨⟨Z178,(R (R Z5323 u86 86) u112 112),Z178,Z178⟩,⟨Z1395,(R Z6762 u118 118),Z1395,Z1395⟩,Z2779,(R Z4326 u96 96)⟩,⟨⟨(R u79 Z539 79),(R Z5541 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1516,(R Z7254 u98 98),Z1516,Z1516⟩,(R u122 Z3112 122),(R Z4790 u86 86)⟩,⟨⟨(R u15 Z768 15),Z5835,(R u15 Z768 15),(R u15 Z768 15)⟩,Z1941,Z3417,Z4988⟩,⟨⟨(R (R Z1102 u6 6) u24 24),(R Z6270 u105 105),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,(R u40 Z2469 40),Z3863,(R Z5161 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5350 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1411,Z6818,Z1411,Z1411⟩,(R (R Z2906 u104 104) u118 118),(R Z4470 u96 96)⟩,⟨⟨(R u108 Z601 108),(R (R Z5604 u96 96) u112 112),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7359 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3164 127),Z4870⟩,⟨⟨Z887,(R Z5992 u98 98),Z887,Z887⟩,(R u40 Z2040 40),Z3510,Z5050⟩,⟨⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z6420,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,(R u113 Z2538 113),(R Z4034 u112 112),(R (R Z5199 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5254 u84 84) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1299,(R Z6518 u110 110),Z1299,Z1299⟩,(R u113 Z2634 113),Z4186⟩,⟨⟨(R u79 Z343 79),(R (R Z5386 u86 86) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1481,(R Z7125 u74 74),Z1481,Z1481⟩,(R u122 Z3009 122),(R Z4634 u112 112)⟩,⟨⟨(R Z695 u6 6),(R Z5722 u96 96),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1814 u100 100),(R Z7641 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z3251 127),(R (R Z4921 u84 84) u86 86)⟩,⟨⟨(R Z967 u84 84),(R (R Z6148 u74 74) u105 105),(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R u108 (R Z2293 u100 100) 108) u112 112),Z3617,(R (R Z5084 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5303 u84 84) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1370,(R Z6692 u110 110),Z1370,Z1370⟩,(R u49 Z2707 49),(R Z4266 u86 86)⟩,⟨⟨(R u65 Z446 65),(R Z5439 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,Z7199,Z1504,Z1504⟩,Z3068,(R Z4764 u112 112)⟩,⟨⟨(R u79 Z749 79),Z5804,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1900,(R (R (R Z7764 u98 98) u110 110) u118 118),Z1900,Z1900⟩,(R u63 Z3269 63),(R (R Z4948 u86 86) u112 112)⟩,⟨⟨Z1064,(R Z6210 u105 105),Z1064,Z1064⟩,Z2363,Z3759,Z5135⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z5335 u86 86),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1399,(R Z6769 u98 98),Z1399,Z1399⟩,(R u127 Z2837 127),(R Z4354 u112 112)⟩,⟨⟨(R u79 Z550 79),Z5556,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1520,(R Z7290 u118 118),Z1520,Z1520⟩,(R u108 Z3116 108),(R Z4797 u86 86)⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z5922,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,(R Z2025 u104 104),Z3437,(R Z5003 u96 96)⟩,⟨⟨(R Z1150 u24 24),Z6298,(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R u49 Z2511 49),Z3874,(R Z5168 u112 112)⟩⟩,⟨⟨⟨(R u70 Z284 70),(R Z5355 u86 86),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1423,(R Z6829 u98 98),Z1423,Z1423⟩,(R u122 (R u113 Z2947 113) 122),(R Z4498 u112 112)⟩,⟨⟨(R Z612 u74 74),(R Z5621 u112 112),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1627 u24 24),Z7423,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z3177,Z4875⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z6018,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,(R u40 Z2044 40),Z3536,(R (R Z5057 u84 84) u86 86)⟩,⟨⟨Z1260,Z6438,Z1260,Z1260⟩,(R u49 Z2545 49),(R Z4058 u86 86),(R (R Z5205 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5224 u84 84) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1274,(R Z6454 u98 98),Z1274,Z1274⟩,(R u113 Z2571 113),(R Z4106 u112 112)⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R Z5364 u86 86) u96 96),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z6844 u98 98) u110 110),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R u122 Z2995 122),(R Z4522 u96 96)⟩,⟨⟨(R u79 Z645 79),(R (R Z5659 u96 96) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7441,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u122 Z3210 122),Z4897⟩,⟨⟨Z934,(R Z6106 u74 74),Z934,Z934⟩,(R u40 Z2050 40),Z3557,(R (R Z5069 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5265 u84 84) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u122 Z1318 122),(R (R Z6556 u98 98) u110 110),(R u122 Z1318 122),(R u122 Z1318 122)⟩,(R u36 Z2666 36),(R (R Z4210 u84 84) u96 96)⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z5395 u86 86),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1492,(R (R Z7170 u74 74) u118 118),Z1492,Z1492⟩,(R u63 Z3024 63),(R Z4710 u112 112)⟩,⟨⟨(R u15 Z727 15),(R (R Z5747 u96 96) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1822 36),(R Z7688 u98 98),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u127 Z3256 127),(R Z4929 u84 84)⟩,⟨⟨Z979,Z6170,Z979,Z979⟩,Z2341,Z3635,Z5103⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5308 u84 84) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1383,Z6749,Z1383,Z1383⟩,(R u113 Z2745 113),(R Z4294 u86 86)⟩,⟨⟨(R Z483 u42 42),(R Z5510 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1509,Z7235,Z1509,Z1509⟩,(R (R Z3097 u44 44) u58 58),(R Z4775 u84 84)⟩,⟨⟨(R u79 Z757 79),(R Z5812 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,Z1922,(R u127 Z3292 127),Z4970⟩,⟨⟨Z1075,(R Z6226 u118 118),Z1075,Z1075⟩,(R u63 (R u15 Z2417 15) 63),Z3813,(R (R Z5144 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z5340 u86 86),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1404,Z6782,Z1404,Z1404⟩,(R u127 Z2849 127),(R Z4406 u112 112)⟩,⟨⟨Z565,(R Z5581 u112 112),Z565,Z565⟩,⟨(R (R Z1547 u86 86) u96 96),Z7321,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,(R u63 Z3140 63),(R Z4834 u112 112)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5966,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u40 Z2033 40),Z3488,(R Z5011 u96 96)⟩,⟨⟨(R u88 Z1159 88),(R Z6334 u110 110),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u113 Z2527 113),Z3881,(R Z5189 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5236 u84 84) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1287,(R Z6470 u105 105),Z1287,Z1287⟩,(R u49 Z2610 49),Z4138⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5369 u86 86) u96 96) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1452,Z6853,Z1452,Z1452⟩,(R u122 Z3002 122),(R Z4550 u96 96)⟩,⟨⟨(R u79 Z656 79),(R Z5676 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7450 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3233 63),(R Z4904 u84 84)⟩,⟨⟨Z941,(R Z6124 u74 74),Z941,Z941⟩,(R u108 Z2224 108),Z3578,(R Z5074 u86 86)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5280 u84 84),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u122 Z1327 122),(R Z6588 u110 110),(R u122 Z1327 122),(R u122 Z1327 122)⟩,(R Z2695 u84 84),(R (R Z4238 u84 84) u112 112)⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z5413 u86 86) u112 112),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1496,(R Z7178 u98 98),Z1496,Z1496⟩,(R u127 Z3049 127),(R Z4734 u84 84)⟩,⟨⟨(R u79 Z742 79),(R Z5752 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R (R Z7728 u110 110) u118 118),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,(R u127 Z3261 127),(R Z4936 u84 84)⟩,⟨⟨Z986,Z6188,Z986,Z986⟩,Z2350,Z3697,(R Z5111 u112 112)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5312 u84 84),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1392,Z6755,Z1392,Z1392⟩,Z2773,(R Z4310 u86 86)⟩,⟨⟨(R u15 Z518 15),Z5531,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1513,Z7245,Z1513,Z1513⟩,Z3106,(R Z4782 u84 84)⟩,⟨⟨(R u15 Z764 15),(R Z5832 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,Z1930,Z3324,(R Z4980 u96 96)⟩,⟨⟨Z1094,Z6250,Z1094,Z1094⟩,(R u127 (R u79 Z2446 79) 127),Z3858,Z5157⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5347 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1408,Z6790,Z1408,Z1408⟩,(R u40 Z2871 40),Z4450⟩,⟨⟨(R Z590 u44 44),(R Z5594 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7349 u110 110),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3154 127),(R (R Z4855 u96 96) u112 112)⟩,⟨⟨Z864,Z5982,Z864,Z864⟩,(R u40 (R u36 Z2037 36) 40),Z3496,Z5027⟩,⟨⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z6406,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,(R u113 Z2533 113),Z4002,(R (R Z5195 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5244 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1293,Z6484,Z1293,Z1293⟩,(R u113 Z2624 113),Z4170⟩,⟨⟨(R u79 Z335 79),(R Z5382 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1471,(R Z6881 u118 118),Z1471,Z1471⟩,(R u122 Z3006 122),(R Z4608 u112 112)⟩,⟨⟨Z671,(R Z5717 u96 96),Z671,Z671⟩,⟨Z1809,(R (R Z7593 u98 98) u110 110),Z1809,Z1809⟩,(R u127 Z3248 127),(R Z4917 u112 112)⟩,⟨⟨(R Z964 u84 84),(R (R Z6132 u74 74) u98 98),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u108 (R u106 Z2272 106) 108),Z3614,(R Z5080 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5284 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,(R (R Z6658 u105 105) u110 110),Z1341,Z1341⟩,(R (R Z2699 u84 84) u100 100),(R Z4254 u86 86)⟩,⟨⟨(R u1 Z414 1),(R Z5417 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1501,Z7190,Z1501,Z1501⟩,(R u127 Z3061 127),(R Z4752 u86 86)⟩,⟨⟨(R u79 Z746 79),Z5794,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R (R Z7739 u98 98) u118 118),Z1871,Z1871⟩,(R u63 Z3266 63),(R (R Z4941 u86 86) u96 96)⟩,⟨⟨Z1025,(R Z6196 u98 98),Z1025,Z1025⟩,Z2357,Z3739,(R Z5127 u96 96)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5327 u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1396,Z6764,Z1396,Z1396⟩,(R u63 Z2814 63),Z4334⟩,⟨⟨(R u79 Z543 79),Z5551,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1517,(R (R Z7255 u98 98) u118 118),Z1517,Z1517⟩,(R u122 (R u108 Z3113 108) 122),(R Z4791 u86 86)⟩,⟨⟨(R u79 Z785 79),Z5836,(R u79 Z785 79),(R u79 Z785 79)⟩,(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),Z3418,Z4989⟩,⟨⟨Z1129,(R Z6278 u110 110),Z1129,Z1129⟩,(R Z2477 u44 44),Z3864,Z5162⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z5351 u86 86),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1412,(R Z6819 u98 98),Z1412,Z1412⟩,(R u49 Z2932 49),Z4478⟩,⟨⟨(R u108 Z609 108),(R Z5605 u96 96),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7367,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3165 127),Z4871⟩,⟨⟨Z888,Z5996,Z888,Z888⟩,(R u40 (R u36 Z2041 36) 40),Z3521,(R Z5052 u112 112)⟩,⟨⟨Z1235,(R Z6426 u105 105),Z1235,Z1235⟩,(R u113 Z2540 113),(R Z4036 u112 112),(R (R Z5200 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5259 u84 84) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1300,Z6524,Z1300,Z1300⟩,(R u113 Z2635 113),(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R u79 Z344 79),(R Z5387 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1482,(R (R Z7128 u74 74) u98 98),Z1482,Z1482⟩,(R u122 (R u106 Z3010 106) 122),(R Z4636 u112 112)⟩,⟨⟨(R u70 Z705 70),(R Z5723 u96 96),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1815 u100 100),(R Z7643 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z3252 127),(R Z4923 u84 84)⟩,⟨⟨Z972,(R (R Z6154 u74 74) u110 110),Z972,Z972⟩,Z2295,Z3618,(R Z5085 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5304 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1375,(R Z6704 u118 118),Z1375,Z1375⟩,(R u113 Z2738 113),(R (R Z4270 u86 86) u96 96)⟩,⟨⟨(R u65 Z449 65),(R Z5463 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1505,Z7216,Z1505,Z1505⟩,Z3071,Z4767⟩,⟨⟨(R u79 Z750 79),(R Z5807 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,(R (R Z7766 u98 98) u118 118),Z1911,Z1911⟩,(R u63 Z3270 63),(R Z4949 u86 86)⟩,⟨⟨(R Z1070 u86 86),(R Z6212 u105 105),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2364,Z3760,Z5136⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z5336 u86 86) u112 112),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1400,(R Z6775 u110 110),Z1400,Z1400⟩,(R u127 Z2840 127),Z4366⟩,⟨⟨(R u79 Z551 79),Z5557,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1532,Z7295,Z1532,Z1532⟩,(R u108 Z3117 108),Z4800⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5958 u74 74),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R Z2027 u104 104),Z3452,(R Z5004 u96 96)⟩,⟨⟨(R Z1153 u24 24),Z6304,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2515 49),Z3875,Z5169⟩⟩,⟨⟨⟨(R u70 Z286 70),(R (R Z5359 u86 86) u112 112),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1424,Z6830,Z1424,Z1424⟩,(R u113 Z2953 113),Z4502⟩,⟨⟨Z618,Z5623,Z618,Z618⟩,⟨(R Z1628 u24 24),(R Z7424 u98 98),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z3197,(R Z4879 u112 112)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6020,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R u40 Z2045 40),Z3538,(R Z5060 u84 84)⟩,⟨⟨Z1262,Z6440,Z1262,Z1262⟩,(R u49 Z2547 49),(R Z4060 u86 86),(R (R Z5206 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5229 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1283,(R Z6456 u98 98),Z1283,Z1283⟩,(R u122 (R u113 Z2576 113) 122),(R Z4122 u84 84)⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R Z5365 u86 86) u96 96),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨(R Z1443 u96 96),(R Z6845 u98 98),(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u122 (R u106 Z2997 106) 122),(R Z4534 u96 96)⟩,⟨⟨(R u79 Z646 79),(R Z5660 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7442 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u122 Z3216 122),(R Z4898 u112 112)⟩,⟨⟨Z935,(R Z6110 u74 74),Z935,Z935⟩,(R Z2108 u42 42),Z3559,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5266 u84 84) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u122 Z1321 122),(R Z6560 u98 98),(R u122 Z1321 122),(R u122 Z1321 122)⟩,(R u36 Z2667 36),(R Z4218 u84 84)⟩,⟨⟨(R u88 Z385 88),(R Z5405 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1493,Z7173,Z1493,Z1493⟩,(R u63 Z3025 63),(R Z4712 u112 112)⟩,⟨⟨(R u15 Z731 15),(R (R Z5748 u96 96) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z7694 u98 98),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,(R u127 Z3257 127),(R (R Z4933 u84 84) u112 112)⟩,⟨⟨Z980,Z6174,Z980,Z980⟩,(R (R Z2342 u105 105) u110 110),Z3639,(R Z5104 u96 96)⟩⟩,⟨⟨⟨Z139,(R (R Z5309 u84 84) u112 112),Z139,Z139⟩,⟨Z1388,Z6752,Z1388,Z1388⟩,Z2767,(R (R Z4298 u86 86) u112 112)⟩,⟨⟨(R Z484 u42 42),Z5520,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1510,(R Z7236 u118 118),Z1510,Z1510⟩,(R u122 Z3099 122),(R Z4776 u84 84)⟩,⟨⟨(R u15 Z759 15),(R Z5813 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,Z1923,(R u127 Z3295 127),Z4974⟩,⟨⟨Z1081,Z6234,Z1081,Z1081⟩,(R u63 (R u15 Z2420 15) 63),Z3823,(R Z5145 u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5341 u86 86) u96 96),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1405,(R Z6783 u98 98),Z1405,Z1405⟩,(R u127 Z2850 127),Z4422⟩,⟨⟨Z579,(R Z5582 u112 112),Z579,Z579⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z7333 u98 98),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R u127 Z3151 127),(R Z4845 u112 112)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5968,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u40 Z2034 40),Z3491,Z5024⟩,⟨⟨(R u88 Z1161 88),Z6340,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u113 Z2529 113),Z3882,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5238 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1288,(R Z6472 u105 105),Z1288,Z1288⟩,(R u113 Z2621 113),Z4142⟩,⟨⟨(R u15 Z320 15),(R (R Z5370 u86 86) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1455,(R Z6854 u118 118),Z1455,Z1455⟩,(R u122 (R u106 Z3003 106) 122),Z4590⟩,⟨⟨(R u79 Z658 79),Z5677,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1737 u42 42),(R (R Z7451 u98 98) u118 118),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u63 Z3237 63),(R Z4905 u86 86)⟩,⟨⟨Z960,(R Z6126 u74 74),Z960,Z960⟩,(R u108 Z2225 108),Z3589,(R Z5076 u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z5281 u84 84) u112 112),Z88,Z88⟩,⟨(R u122 Z1329 122),Z6592,(R u122 Z1329 122),(R u122 Z1329 122)⟩,(R (R Z2696 u84 84) u100 100),(R Z4242 u84 84)⟩,⟨⟨(R u88 Z396 88),(R (R Z5414 u86 86) u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1497,(R Z7184 u110 110),Z1497,Z1497⟩,(R u127 Z3050 127),(R Z4740 u96 96)⟩,⟨⟨(R u79 Z743 79),Z5791,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z7730 u118 118),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,(R u127 Z3263 127),(R Z4938 u86 86)⟩,⟨⟨Z990,Z6190,Z990,Z990⟩,Z2351,Z3719,Z5113⟩⟩,⟨⟨⟨Z162,(R (R Z5316 u86 86) u96 96),Z162,Z162⟩,⟨Z1393,(R Z6760 u110 110),Z1393,Z1393⟩,Z2777,Z4314⟩,⟨⟨(R u15 Z519 15),(R Z5533 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1514,(R Z7246 u118 118),Z1514,Z1514⟩,(R u108 Z3107 108),(R Z4786 u86 86)⟩,⟨⟨(R u15 Z765 15),(R Z5833 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u40 Z1936 40),Z3327,Z4983⟩,⟨⟨(R (R Z1097 u6 6) u24 24),(R Z6256 u98 98),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,(R u127 (R u79 Z2447 79) 127),Z3860,Z5159⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5348 u86 86) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1409,(R Z6791 u118 118),Z1409,Z1409⟩,(R u88 Z2892 88),(R Z4454 u112 112)⟩,⟨⟨(R Z591 u44 44),(R Z5599 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7350,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3162 127),(R Z4857 u96 96)⟩,⟨⟨Z875,Z5984,Z875,Z875⟩,(R u40 Z2038 40),Z3498,Z5028⟩,⟨⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z6408,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,(R u113 Z2534 113),Z4016,(R (R Z5196 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5245 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1294,(R Z6510 u105 105),Z1294,Z1294⟩,(R u113 Z2632 113),(R Z4174 u112 112)⟩,⟨⟨(R u79 Z340 79),(R Z5384 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1478,(R (R Z7118 u74 74) u98 98),Z1478,Z1478⟩,(R u122 (R u106 Z3007 106) 122),Z4610⟩,⟨⟨Z690,(R Z5720 u96 96),Z690,Z690⟩,⟨(R Z1812 u100 100),(R Z7633 u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u127 Z3249 127),Z4919⟩,⟨⟨(R Z965 u84 84),(R Z6136 u74 74),(R Z965 u84 84),(R Z965 u84 84)⟩,(R u108 Z2278 108),Z3615,(R Z5082 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5288 u84 84) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1343,(R Z6664 u105 105),Z1343,Z1343⟩,Z2700,(R Z4258 u86 86)⟩,⟨⟨(R u1 Z415 1),Z5418,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1502,Z7191,Z1502,Z1502⟩,(R u127 Z3062 127),Z4759⟩,⟨⟨(R u79 Z747 79),Z5795,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,(R (R (R Z7755 u98 98) u105 105) u110 110),Z1896,Z1896⟩,(R u63 Z3267 63),(R Z4943 u86 86)⟩,⟨⟨Z1026,Z6200,Z1026,Z1026⟩,Z2358,Z3756,Z5130⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5328 u86 86),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1397,Z6767,Z1397,Z1397⟩,(R u63 Z2826 63),Z4338⟩,⟨⟨(R u79 Z544 79),Z5554,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1518,Z7262,Z1518,Z1518⟩,(R u108 Z3114 108),(R (R Z4795 u86 86) u112 112)⟩,⟨⟨(R u79 Z786 79),(R Z5869 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2015,Z3420,(R Z4991 u96 96)⟩,⟨⟨Z1141,Z6282,Z1141,Z1141⟩,(R u49 Z2509 49),Z3866,Z5163⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z5352 u86 86) u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1413,Z6826,Z1413,Z1413⟩,(R u122 (R u113 Z2940 113) 122),Z4482⟩,⟨⟨(R u108 Z610 108),(R Z5606 u96 96),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7392 u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3166 127),(R Z4872 u112 112)⟩,⟨⟨Z889,(R Z6006 u105 105),Z889,Z889⟩,(R u40 (R u36 Z2042 36) 40),Z3528,(R Z5053 u112 112)⟩,⟨⟨Z1256,(R Z6428 u105 105),Z1256,Z1256⟩,(R u49 Z2542 49),Z4038,(R (R Z5202 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5260 u84 84) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1302,(R Z6536 u98 98),Z1302,Z1302⟩,(R u113 Z2636 113),(R Z4194 u84 84)⟩,⟨⟨(R u79 Z346 79),(R Z5388 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1483,(R (R Z7134 u74 74) u98 98),Z1483,Z1483⟩,(R u122 (R u106 Z3011 106) 122),Z4638⟩,⟨⟨(R u70 Z711 70),(R Z5724 u96 96),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1817,(R Z7649 u98 98),Z1817,Z1817⟩,(R u127 Z3253 127),(R Z4924 u84 84)⟩,⟨⟨Z973,(R Z6158 u74 74),Z973,Z973⟩,Z2300,Z3619,(R Z5086 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5305 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1376,(R (R Z6738 u74 74) u98 98),Z1376,Z1376⟩,(R u113 Z2739 113),(R Z4278 u86 86)⟩,⟨⟨Z471,Z5478,Z471,Z471⟩,⟨Z1506,Z7227,Z1506,Z1506⟩,(R (R Z3094 u44 44) u58 58),(R (R Z4768 u84 84) u86 86)⟩,⟨⟨(R u79 Z751 79),Z5808,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,(R Z7791 u110 110),Z1912,Z1912⟩,(R u63 Z3271 63),(R Z4950 u86 86)⟩,⟨⟨(R Z1071 u86 86),(R Z6218 u110 110),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2368,Z3762,Z5137⟩⟩,⟨⟨⟨Z194,(R Z5337 u86 86),Z194,Z194⟩,⟨Z1401,Z6776,Z1401,Z1401⟩,(R u127 Z2841 127),Z4370⟩,⟨⟨(R u79 Z555 79),Z5564,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1533,Z7296,Z1533,Z1533⟩,Z3124,Z4824⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5960 u74 74),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2028 u104 104),Z3456,(R (R Z5008 u96 96) u112 112)⟩,⟨⟨(R Z1154 u24 24),Z6306,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2524 49),Z3878,Z5178⟩⟩,⟨⟨⟨(R u70 Z288 70),(R Z5360 u86 86),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1430,Z6836,Z1430,Z1430⟩,(R u113 Z2956 113),Z4506⟩,⟨⟨(R u15 Z621 15),(R Z5628 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R Z7432 u118 118),Z1629,Z1629⟩,(R Z3200 u58 58),Z4881⟩,⟨⟨(R Z915 u86 86),(R Z6022 u118 118),(R Z915 u86 86),(R Z915 u86 86)⟩,(R u40 (R u36 Z2047 36) 40),Z3539,(R (R Z5062 u84 84) u96 96)⟩,⟨⟨Z1264,(R Z6442 u118 118),Z1264,Z1264⟩,(R u49 Z2548 49),Z4070,(R (R Z5207 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5232 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1285,Z6460,Z1285,Z1285⟩,(R u49 Z2597 49),(R Z4126 u86 86)⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R (R Z5367 u86 86) u96 96),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z6846 u98 98) u118 118),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,(R u122 Z2998 122),(R (R Z4538 u96 96) u112 112)⟩,⟨⟨(R u79 Z647 79),(R Z5661 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7444 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z3227 u110 110) u118 118),(R Z4899 u112 112)⟩,⟨⟨Z939,(R Z6118 u74 74),Z939,Z939⟩,(R Z2214 u44 44),Z3560,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z5267 u84 84) u96 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u122 Z1323 122),(R (R Z6562 u98 98) u118 118),(R u122 Z1323 122),(R u122 Z1323 122)⟩,Z2678,(R Z4222 u84 84)⟩,⟨⟨(R u70 Z390 70),(R Z5409 u86 86),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1494,Z7176,Z1494,Z1494⟩,(R u63 Z3037 63),(R Z4718 u112 112)⟩,⟨⟨(R u15 Z732 15),(R (R Z5749 u96 96) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R (R Z7695 u98 98) u118 118),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,(R u127 Z3258 127),(R Z4934 u84 84)⟩,⟨⟨Z984,Z6182,Z984,Z984⟩,(R (R Z2344 u105 105) u110 110),Z3641,Z5106⟩⟩,⟨⟨⟨Z141,(R Z5310 u84 84),Z141,Z141⟩,⟨Z1389,Z6753,Z1389,Z1389⟩,Z2768,(R Z4302 u86 86)⟩,⟨⟨(R Z485 u42 42),(R Z5521 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1511,(R Z7238 u98 98),Z1511,Z1511⟩,(R u122 Z3101 122),(R (R Z4780 u84 84) u112 112)⟩,⟨⟨(R u15 Z761 15),Z5814,(R u15 Z761 15),(R u15 Z761 15)⟩,Z1924,(R (R Z3316 u96 96) u112 112),(R Z4975 u112 112)⟩,⟨⟨Z1083,Z6242,Z1083,Z1083⟩,(R u63 (R u15 Z2421 15) 63),Z3830,(R Z5146 u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5343 u86 86),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1406,Z6784,Z1406,Z1406⟩,(R u127 Z2852 127),(R Z4426 u96 96)⟩,⟨⟨(R Z588 u44 44),Z5584,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1550 u86 86) u96 96),Z7340,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R u127 Z3152 127),(R Z4850 u96 96)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5970,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u40 (R u36 Z2035 36) 40),Z3493,(R Z5025 u112 112)⟩,⟨⟨Z1181,Z6402,Z1181,Z1181⟩,(R u113 Z2530 113),(R Z3982 u84 84),(R (R Z5193 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5239 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1290,(R Z6478 u110 110),Z1290,Z1290⟩,(R u113 Z2622 113),(R Z4146 u96 96)⟩,⟨⟨(R u79 Z331 79),(R (R Z5371 u86 86) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1465,(R Z6878 u110 110),Z1465,Z1465⟩,(R u122 Z3004 122),Z4592⟩,⟨⟨(R u79 Z660 79),Z5679,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,(R Z7457 u110 110),Z1765,Z1765⟩,(R u63 Z3241 63),(R Z4910 u96 96)⟩,⟨⟨Z961,(R Z6128 u74 74),Z961,Z961⟩,(R Z2241 u105 105),Z3591,(R (R Z5077 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5282 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u122 Z1332 122),Z6620,(R u122 Z1332 122),(R u122 Z1332 122)⟩,(R (R Z2697 u84 84) u100 100),(R Z4246 u84 84)⟩,⟨⟨Z406,(R Z5415 u86 86),Z406,Z406⟩,⟨Z1499,Z7185,Z1499,Z1499⟩,(R u127 Z3051 127),Z4742⟩,⟨⟨(R u79 Z744 79),(R Z5792 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1834 36),(R (R Z7737 u98 98) u110 110),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z3264,(R Z4939 u86 86)⟩,⟨⟨(R Z995 u24 24),Z6192,(R Z995 u24 24),(R Z995 u24 24)⟩,Z2352,Z3722,Z5114⟩⟩,⟨⟨⟨Z172,(R Z5318 u86 86),Z172,Z172⟩,⟨Z1394,Z6761,Z1394,Z1394⟩,Z2778,Z4322⟩,⟨⟨(R u15 Z531 15),(R Z5540 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1515,(R Z7248 u98 98),Z1515,Z1515⟩,(R u122 (R u108 Z3111 108) 122),(R (R Z4788 u86 86) u96 96)⟩,⟨⟨(R u15 Z766 15),(R Z5834 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u40 Z1938 40),Z3357,(R Z4987 u112 112)⟩,⟨⟨(R (R Z1100 u6 6) u24 24),Z6260,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,(R u40 Z2468 40),Z3861,Z5160⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5349 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1410,(R Z6816 u118 118),Z1410,Z1410⟩,(R u88 Z2903 88),Z4466⟩,⟨⟨(R u108 Z600 108),(R Z5600 u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7351 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3163 127),Z4868⟩,⟨⟨Z885,(R Z5990 u98 98),Z885,Z885⟩,(R u40 Z2039 40),Z3500,(R Z5047 u112 112)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6410 u98 98),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u113 Z2536 113),Z4018,(R (R (R Z5197 u84 84) u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5246 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1296,(R Z6512 u105 105),Z1296,Z1296⟩,(R u113 Z2633 113),Z4178⟩,⟨⟨(R u79 Z341 79),(R Z5385 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1479,(R Z7119 u74 74),Z1479,Z1479⟩,(R u122 (R u106 Z3008 106) 122),Z4614⟩,⟨⟨(R Z692 u6 6),(R (R Z5721 u96 96) u112 112),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1813 u100 100),Z7640,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z3250 127),Z4920⟩,⟨⟨(R Z966 u84 84),(R Z6140 u74 74),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u108 (R u106 Z2284 106) 108),Z3616,(R Z5083 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5289 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1366,(R (R Z6668 u105 105) u118 118),Z1366,Z1366⟩,(R u49 Z2706 49),(R Z4262 u86 86)⟩,⟨⟨(R u1 Z426 1),Z5419,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1503,(R Z7192 u98 98),Z1503,Z1503⟩,(R u127 Z3063 127),Z4763⟩,⟨⟨(R u79 Z748 79),(R Z5803 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1899,(R (R Z7763 u98 98) u110 110),Z1899,Z1899⟩,(R u63 Z3268 63),(R Z4944 u86 86)⟩,⟨⟨Z1048,Z6204,Z1048,Z1048⟩,Z2362,Z3758,(R Z5134 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5329 u86 86) u96 96),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1398,Z6768,Z1398,Z1398⟩,(R u127 Z2834 127),Z4350⟩,⟨⟨(R u79 Z545 79),(R Z5555 u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1519,(R Z7287 u110 110),Z1519,Z1519⟩,Z3115,(R Z4796 u86 86)⟩,⟨⟨(R u79 Z789 79),(R Z5870 u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,(R Z2024 u104 104),Z3434,Z5000⟩,⟨⟨Z1142,(R Z6286 u118 118),Z1142,Z1142⟩,(R u49 Z2510 49),Z3868,Z5164⟩⟩,⟨⟨⟨(R u70 Z282 70),(R Z5354 u86 86),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1414,(R Z6827 u118 118),Z1414,Z1414⟩,(R u122 (R u113 Z2943 113) 122),Z4494⟩,⟨⟨(R u108 Z611 108),(R Z5607 u96 96),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7395 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z3175,Z4873⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z6016 u110 110),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,(R u40 (R u36 Z2043 36) 40),Z3531,Z5054⟩,⟨⟨Z1259,(R Z6434 u110 110),Z1259,Z1259⟩,(R u49 Z2544 49),Z4046,(R (R (R Z5204 u84 84) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5263 u84 84) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1305,(R (R Z6546 u98 98) u105 105),Z1305,Z1305⟩,Z2645,(R Z4202 u84 84)⟩,⟨⟨Z353,(R Z5389 u86 86),Z353,Z353⟩,⟨Z1490,(R (R (R Z7135 u74 74) u98 98) u118 118),Z1490,Z1490⟩,(R u122 Z3013 122),Z4646⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R (R Z5728 u96 96) u112 112),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z7650 u98 98) u118 118),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,(R u127 Z3254 127),(R (R Z4926 u84 84) u96 96)⟩,⟨⟨Z974,(R Z6160 u74 74),Z974,Z974⟩,Z2301,Z3620,(R Z5087 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5306 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1377,(R (R Z6746 u74 74) u118 118),Z1377,Z1377⟩,(R u113 Z2743 113),(R Z4282 u86 86)⟩,⟨⟨(R Z481 u42 42),(R Z5504 u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1507,(R Z7228 u98 98),Z1507,Z1507⟩,(R (R Z3095 u44 44) u58 58),(R Z4771 u84 84)⟩,⟨⟨(R u79 Z752 79),Z5810,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1919,(R (R Z7792 u110 110) u118 118),Z1919,Z1919⟩,(R u63 Z3274 63),(R Z4951 u86 86)⟩,⟨⟨(R Z1072 u86 86),Z6222,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2401,Z3763,(R Z5139 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5338 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1402,(R Z6777 u118 118),Z1402,Z1402⟩,(R u127 Z2846 127),(R Z4378 u96 96)⟩,⟨⟨(R u79 Z556 79),(R Z5577 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1536,Z7304,Z1536,Z1536⟩,(R u63 Z3127 63),Z4826⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5962,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u40 (R u36 Z2031 36) 40),Z3458,(R Z5009 u96 96)⟩,⟨⟨(R u88 Z1156 88),Z6320,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u113 Z2525 113),Z3879,(R Z5179 u112 112)⟩⟩,⟨⟨⟨(R u70 Z291 70),(R Z5361 u86 86),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1436,(R Z6837 u118 118),Z1436,Z1436⟩,(R u122 Z2992 122),Z4510⟩,⟨⟨(R u15 Z622 15),(R Z5648 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),(R Z7434 u98 98),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z3201,Z4882⟩,⟨⟨Z917,(R Z6102 u74 74),Z917,Z917⟩,(R u40 (R u36 Z2048 36) 40),Z3553,(R Z5064 u84 84)⟩,⟨⟨Z1265,Z6450,Z1265,Z1265⟩,(R u49 Z2551 49),Z4074,(R Z5222 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16782 ok16782)
