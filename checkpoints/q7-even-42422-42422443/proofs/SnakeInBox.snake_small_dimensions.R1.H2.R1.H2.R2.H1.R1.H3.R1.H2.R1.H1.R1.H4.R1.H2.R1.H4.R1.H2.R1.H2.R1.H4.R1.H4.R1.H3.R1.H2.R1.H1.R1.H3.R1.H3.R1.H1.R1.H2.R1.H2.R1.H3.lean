import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s19683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548666662936) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 97865662087176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327135043605) (lf 909824988512075826) (lf 64327135043605) (lf 64327135043605)) (lf 1056863)) (node (node (lf 684626317392527492) (lf 1116994970222805036) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 133603213598867) (lf 828739304498331660) (lf 133603213598867) (lf 133603213598867)) (lf 1990887) (lf 3309867)) (node (node (lf 9731948680) (lf 138553095848026) (lf 9731948680) (lf 9731948680)) (node (lf 32439015923739) (lf 81371108868116) (lf 32439015923739) (lf 32439015923739)) (lf 7181262891) (lf 3178857)) (node (node (lf 10537361547) (lf 15570108511) (lf 10537361547) (lf 10537361547)) (node (lf 1026937276495052932) (lf 103365502009386) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13724936103172250566740) (lf 119857706909736))) (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 9002857859474782650376) (lf 57727112224777) (lf 57727112224777)) (node (lf 12618104422856248672278) (lf 9003056044246666379320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8658034801)) (node (node (lf 13624270987) (lf 131953073193006) (lf 13624270987) (lf 13624270987)) (node (lf 16443187365) (lf 909804097791148044) (lf 16443187365) (lf 16443187365)) (lf 7315693605) (lf 3424567)) (node (node (lf 1220629) (lf 860277697908342792) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 108862657576996) (lf 68723839311931) (lf 68723839311931)) (lf 7584211047) (lf 3342709)) (node (node (lf 86322065875085) (lf 1044946171204460618) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829174300683) (lf 103366038880306) (lf 58829174300683) (lf 58829174300683)) (lf 16577781943) (lf 11678277678))) (node (node (node (lf 10000375941) (lf 360488) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 666609716033650700) (lf 59926403964965) (lf 59926403964965)) (node (lf 2039961) (lf 9003056050843736145988) (lf 2039961) (lf 2039961)) (lf 3326217)) (node (node (lf 85771571798154) (lf 119859250413626) (lf 85771571798154) (lf 85771571798154)) (node (lf 101717107859607) (lf 9002749779680795328532) (lf 101717107859607) (lf 101717107859607)) (lf 16040927463) (lf 3506497)) (node (node (lf 7822122132367603810436) (lf 945832893937762316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1135012671898730652) (lf 9002893903664964468772) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1974385) (lf 3383707)) (node (node (lf 86441664369572614215221262) (lf 8559919828922833928200) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695823) (lf 111063291478076) (lf 1695823) (lf 1695823)) (lf 1121531563521933496) (lf 116557896908816))) (node (node (node (lf 11208351879) (lf 14227767336) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 97865930522636) (lf 131403384971407) (lf 131403384971407)) (lf 1745053) (lf 3490077)) (node (node (lf 11745222795) (lf 117661569302606) (lf 11745222795) (lf 11745222795)) (node (lf 66524279021593) (lf 127553281785876) (lf 66524279021593) (lf 66524279021593)) (lf 13282196222757368004648) (lf 3277139)) (node (node (lf 10330428900450345598996) (lf 90167202013220) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953567420) (lf 111061815083046) (lf 12953567420) (lf 12953567420)) (lf 16846332147) (lf 981874338628845584)) (node (node (lf 319523) (lf 90169080578056) (lf 319523) (lf 319523)) (node (lf 7583965201) (lf 14093533264) (lf 7583965201) (lf 7583965201)) (lf 68727732084845) (lf 95667712540696)))) (node (node (node (node (lf 548875) (lf 9298086838244058185752) (lf 548875) (lf 548875)) (node (lf 1035927981531652258) (lf 9127460872) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14295916693) (lf 945853785531105330) (lf 14295916693) (lf 14295916693)) (lf 974959)) (node (node (lf 83572548509828) (lf 13825065004) (lf 83572548509828) (lf 83572548509828)) (node (lf 12416606357) (lf 846753703007846412) (lf 12416606357) (lf 12416606357)) (lf 1925315) (lf 3359023)) (node (node (lf 3422724115) (lf 7896161339924160348238) (lf 3422724115) (lf 3422724115)) (node (lf 103916399583387) (lf 91270471270436) (lf 103916399583387) (lf 103916399583387)) (lf 16846250155) (lf 3342697)) (node (node (lf 12550627467) (lf 16375513183) (lf 12550627467) (lf 12550627467)) (node (lf 12027664488512300269574) (lf 11409162282) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16712114405) (lf 138549404860456))) (node (node (node (lf 1409359877) (lf 113260167282716) (lf 1409359877) (lf 1409359877)) (node (lf 58827026571307) (lf 9002893888271801679880) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430134423) (lf 891816087560699964) (lf 14430134423) (lf 14430134423)) (lf 3187075)) (node (node (lf 1155085) (lf 9150449851752004452406) (lf 1155085) (lf 1155085)) (node (lf 16443023509) (lf 1098955282677628940) (lf 16443023509) (lf 16443023509)) (lf 16443580645) (lf 3359035)) (node (node (lf 10182981046451145187346) (lf 891817738707189768) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35738221912093) (lf 127554355527716) (lf 35738221912093) (lf 35738221912093)) (lf 7449731119) (lf 3424633)) (node (node (lf 103914386137229) (lf 115461539594322) (lf 103914386137229) (lf 103914386137229)) (node (lf 1053955576127045770) (lf 11946262578) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 66528440295481) (lf 1135007172595253302))) (node (node (node (lf 13221666949) (lf 11677319208) (lf 13221666949) (lf 13221666949)) (node (lf 33538124849165) (lf 90169349013516) (lf 33538124849165) (lf 33538124849165)) (node (lf 12765696389844703002650) (lf 1044946171204337738) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3490065)) (node (node (lf 1140973579) (lf 113262583201856) (lf 1140973579) (lf 1140973579)) (node (lf 9076653869361651826838) (lf 8560036929110215540756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040911047) (lf 3195205)) (node (node (lf 10268893331) (lf 81371108990996) (lf 10268893331) (lf 10268893331)) (node (lf 516143) (lf 1044925280483409956) (lf 516143) (lf 516143)) (lf 13577380161132323242088) (lf 89620667195420)) (node (node (lf 1237135) (lf 6124985639985762959368) (lf 1237135) (lf 1237135)) (node (lf 131405532717255) (lf 134153036005436) (lf 131405532717255) (lf 131405532717255)) (lf 8255135803) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 16643981352) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 108861046964236) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 778327) (lf 3490079)) (node (node (lf 13892968591) (lf 138552290541646) (lf 13892968591) (lf 13892968591)) (node (lf 12416639129) (lf 7453286327881157722132) (lf 12416639129) (lf 12416639129)) (lf 136905372803301) (lf 3424599)) (node (node (lf 10268893321) (lf 12819251250) (lf 10268893321) (lf 10268893321)) (node (lf 614467) (lf 134151559610406) (lf 614467) (lf 614467)) (lf 16577880243) (lf 837759151089598488)) (node (node (lf 1368227) (lf 8560027915313891016712) (lf 1368227) (lf 1368227)) (node (lf 102158438002440724053245970) (lf 14093746258) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 68727329366077) (lf 9150404799263056248856)))) (node (node (node (node (lf 1204357) (lf 864776894657396764) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 7453286321284087955464) (lf 31338833174565) (lf 31338833174565)) (node (lf 1745093) (lf 882806687403638840) (lf 1745093) (lf 1745093)) (lf 2056431)) (node (node (lf 2885804043) (lf 16107044908) (lf 2885804043) (lf 2885804043)) (node (lf 16443220147) (lf 882782498147827724) (lf 16443220147) (lf 16443220147)) (lf 8929278100447367282850) (lf 3522863)) (node (node (lf 10403094675) (lf 9298276019115222040654) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 8560036937906308562980) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 68726792478765) (lf 3285391)) (node (node (lf 15944730714125) (lf 891820484734795844) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575865442498) (lf 7231925411090868355114) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8121147479) (lf 1335340))) (node (node (node (lf 2483134469) (lf 136349911810076) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 945830695786921992) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761493) (lf 891820485607211076) (lf 1761493) (lf 1761493)) (lf 3285391)) (node (node (lf 3020038157) (lf 131953610063926) (lf 3020038157) (lf 3020038157)) (node (lf 1098979476094877844) (lf 1098955282677858316) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 16443547813) (lf 3506491)) (node (node (lf 86321931657363) (lf 74774039224328) (lf 86321931657363) (lf 86321931657363)) (node (lf 11658900734477227884572) (lf 801730898994544676) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 16175194319) (lf 3187075)) (node (node (lf 846763051944411276) (lf 6051162634893771505672) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5436432397) (lf 108863999754296) (lf 5436432397) (lf 5436432397)) (lf 13872528070710259417144) (lf 702640709391581200))) (node (node (node (lf 1543577607) (lf 1116992771199516712) (lf 1543577607) (lf 1543577607)) (node (lf 11068532865973856059404) (lf 6272640659568023879692) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16846119115) (lf 134148204101712) (lf 16846119115) (lf 16846119115)) (lf 3277077)) (node (node (lf 5301723147) (lf 131954281152576) (lf 5301723147) (lf 5301723147)) (node (lf 35737953558553) (lf 765693305882492948) (lf 35737953558553) (lf 35737953558553)) (lf 15503777959) (lf 3162439)) (node (node (lf 14429642899) (lf 882810541331480612) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 9003056033251550101540) (lf 1564847) (lf 1564847)) (lf 16175186152) (lf 138549404860483)) (node (node (lf 2214830105) (lf 6936642379230459625480) (lf 2214830105) (lf 2214830105)) (node (lf 130855776895174) (lf 127556503011396) (lf 130855776895174) (lf 130855776895174)) (lf 16980598971) (lf 10200875032))) (node (node (node (lf 22541666230281) (lf 1135039055815114792) (lf 22541666230281) (lf 22541666230281)) (node (lf 11289920813158002606098) (lf 9396125708) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 942183) (lf 3260709)) (node (node (lf 10035172900632860393480) (lf 136353669906516) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711688377) (lf 9002839851673342902292) (lf 16711688377) (lf 16711688377)) (lf 136355080093924) (lf 3391835)) (node (node (lf 12416393353) (lf 13154115652) (lf 12416393353) (lf 12416393353)) (node (lf 1663171) (lf 7748515307749944885286) (lf 1663171) (lf 1663171)) (lf 9224480056519836713138) (lf 819744752848519196)) (node (node (lf 10773348923201055662114) (lf 6789149491433807593480) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8929206034056162730178) (lf 16375513196) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 14020102025499227553852) (lf 7896071238244798824472)))) (node (node (node (node (lf 1204359) (lf 954848888547016732) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 9002839845076273135624) (lf 57728185999399) (lf 57728185999399)) (node (lf 14295802005) (lf 9002893914660080746552) (lf 14295802005) (lf 14295802005)) (lf 137455464202430)) (node (node (lf 10403029131) (lf 1135023662652096556) (lf 10403029131) (lf 10403029131)) (node (lf 12685090981) (lf 8560181039900245147660) (lf 12685090981) (lf 12685090981)) (lf 7047258181) (lf 3309875)) (node (node (lf 12013756563) (lf 1564767) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 97867541135396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8389500973) (lf 3178869)) (node (node (lf 10478020867438799962132) (lf 1044942872669577284) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8486466157489704943750) (lf 8560172049193664806954) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712130791) (lf 131952334995500))) (node (node (node (lf 9463472261) (lf 8855401011470265925660) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 6051198665889813790732) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16711868569) (lf 107759387934788) (lf 16711868569) (lf 16711868569)) (lf 3178761)) (node (node (lf 86321394720901) (lf 105565599039546) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339772796967) (lf 738671708118220820) (lf 31339772796967) (lf 31339772796967)) (lf 7986815079) (lf 3375425)) (node (node (lf 10537345173) (lf 12818939916) (lf 10537345173) (lf 10537345173)) (node (lf 16980091067) (lf 9002839860469435924516) (lf 16980091067) (lf 16980091067)) (lf 16040911055) (lf 3416479)) (node (node (lf 221207) (lf 7231754255613330292744) (lf 221207) (lf 221207)) (node (lf 7315529797) (lf 12348915768) (lf 7315529797) (lf 7315529797)) (lf 16712114409) (lf 864770297587662864))) (node (node (node (lf 9597689991) (lf 12885426216) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852390) (lf 6567806579146423091212) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 2072795) (lf 3490073)) (node (node (lf 9731956875) (lf 9298086860234290741312) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136281) (lf 107762072190996) (lf 66524279136281) (lf 66524279136281)) (lf 66527500754985) (lf 3359055)) (node (node (lf 1253401) (lf 105014366961700) (lf 1253401) (lf 1253401)) (node (lf 96718788228421268288241696) (lf 97867675353126) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7852679251) (lf 819744752043212816)) (node (node (lf 4362346521) (lf 666607518889443336) (lf 4362346521) (lf 4362346521)) (node (lf 1071970524325265550) (lf 13288439878) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16846250171) (lf 1134990677302902808))) (node (node (node (lf 9740061028098951421956) (lf 12214255660) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16308953267) (lf 9002812825677532119052) (lf 16308953267) (lf 16308953267)) (lf 1990885) (lf 3326247)) (node (node (lf 79724190736521) (lf 136353804124246) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 891794095449096212) (lf 1531963) (lf 1531963)) (lf 7449976939) (lf 3162467)) (node (node (lf 6107144219) (lf 1564752) (lf 6107144219) (lf 6107144219)) (node (lf 125908377182341) (lf 9002956955159259398182) (lf 125908377182341) (lf 125908377182341)) (lf 13724936103172250681444) (lf 100066497314856)) (node (node (lf 125355399856260) (lf 93467615510536) (lf 125355399856260) (lf 125355399856260)) (node (lf 1744981) (lf 882803388868755506) (lf 1744981) (lf 1744981)) (lf 16980549821) (lf 117657945423896))))) (node (node (node (node (node (lf 155653) (lf 7822347312344609701912) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 101164197019656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1745107) (lf 945853783786258482) (lf 1745107) (lf 1745107)) (lf 1007735)) (node (node (lf 79174032212100) (lf 12885426220) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929061901273685835922) (lf 9002839847275296391180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1892547) (lf 3326251)) (node (node (lf 9731932296) (lf 136355548954736) (lf 9731932296) (lf 9731932296)) (node (lf 94905178124558541550665754) (lf 1098959680724140052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040943819) (lf 3211625)) (node (node (lf 12550643867) (lf 1564780) (lf 12550643867) (lf 12550643867)) (node (lf 1026937276495052932) (lf 107763548586026) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712114419) (lf 131952334995496))) (node (node (node (lf 7158066364012550996100) (lf 7600923335263932383260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 7453367386077380771848) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248573974) (lf 1098979471933669432) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8658034753)) (node (node (lf 11476885643) (lf 136351119769646) (lf 11476885643) (lf 11476885643)) (node (lf 16443187349) (lf 9002920912068589207564) (lf 16443187349) (lf 16443187349)) (lf 7852564549) (lf 3473719)) (node (node (lf 46730922074131) (lf 860280996443275272) (lf 46730922074131) (lf 46730922074131)) (node (lf 33539064438813) (lf 111061680865316) (lf 33539064438813) (lf 33539064438813)) (lf 7584211023) (lf 3252619)) (node (node (lf 10537361557) (lf 111063493083210) (lf 10537361557) (lf 10537361557)) (node (lf 120410416439435) (lf 107764085456946) (lf 120410416439435) (lf 120410416439435)) (lf 16577650871) (lf 837769597188259894))) (node (node (node (lf 11074117765) (lf 116553870049320) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898317) (lf 8559955859918876213260) (lf 33538124898317) (lf 33538124898317)) (node (lf 136353804877976) (lf 1098986069003436100) (lf 136353804877976) (lf 136353804877976)) (lf 3293453)) (node (node (lf 85771370446980) (lf 131953878499386) (lf 85771370446980) (lf 85771370446980)) (node (lf 7010591510958326464662) (lf 91269397528596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577798375) (lf 3522881)) (node (node (lf 3691192343) (lf 76973062479884) (lf 3691192343) (lf 3691192343)) (node (lf 532543) (lf 7453376408669798318116) (lf 532543) (lf 532543)) (lf 62129856946281) (lf 3408255)) (node (node (lf 1269911) (lf 630578721870413832) (lf 1269911) (lf 1269911)) (node (lf 44535523139655) (lf 12617121852) (lf 44535523139655) (lf 44535523139655)) (lf 2056315) (lf 119856431841296))) (node (node (node (lf 13355835527) (lf 14362001448) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 101164465455116) (lf 855780147877691534) (lf 855780147877691534)) (lf 2072733) (lf 3522845)) (node (node (lf 13892706443) (lf 119860592590926) (lf 13892706443) (lf 13892706443)) (node (lf 11511056563710617518104) (lf 9932996628) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 13282196226605860044840) (lf 3293523)) (node (node (lf 10330428900450345598984) (lf 1098983323445657636) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953567416) (lf 11140726822) (lf 12953567416) (lf 12953567416)) (lf 16443662547) (lf 1134996725959720976)) (node (node (lf 352291) (lf 6789140484234552836104) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 15570108496) (lf 1728595) (lf 1728595)) (lf 68727732084797) (lf 7084369463003828371480)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855401009271242670104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 127552476479496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916741) (lf 1098976173398786098) (lf 14295916741) (lf 14295916741)) (lf 974943)) (node (node (lf 1138699) (lf 14227767340) (lf 1138699) (lf 1138699)) (node (lf 16443187379) (lf 9002857861673805905932) (lf 16443187379) (lf 16443187379)) (lf 1925283) (lf 3408175)) (node (node (lf 5570207763) (lf 9298113889528636407886) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393259) (lf 6789149506826970382372) (lf 138001394393259) (lf 138001394393259)) (lf 15772246187) (lf 3178861)) (node (node (lf 14698373275) (lf 103360469008444) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 127554758180906) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16980549861) (lf 100066497314860))) (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 909801898767892488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16577650887) (lf 103361341423676) (lf 16577650887) (lf 16577650887)) (lf 3195139)) (node (node (lf 1946263563) (lf 116560447045686) (lf 1946263563) (lf 1946263563)) (node (lf 846777896962130068) (lf 8560235083095773691916) (lf 846777896962130068) (lf 846777896962130068)) (lf 15638241477) (lf 3391803)) (node (node (lf 10182981044251920580612) (lf 909832137216704520) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311917) (lf 11006738468) (lf 68723839311917) (lf 68723839311917)) (lf 110620845065368920025317422) (lf 3449251)) (node (node (lf 10537312397) (lf 115455969452114) (lf 10537312397) (lf 10537312397)) (node (lf 1053962173196812426) (lf 134152364916786) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 70926621122665) (lf 864793393975787578))) (node (node (node (lf 13221798021) (lf 864791188308672552) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723173) (lf 7231862344203410636812) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698569931) (lf 111057922818122) (lf 14698569931) (lf 14698569931)) (lf 3522833)) (node (node (lf 3154255887) (lf 116561118134336) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 9002758786880050085908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040911015) (lf 3260741)) (node (node (lf 10268893319) (lf 860280998322323492) (lf 10268893319) (lf 10268893319)) (node (lf 1581247) (lf 1098968476817162276) (lf 1581247) (lf 1581247)) (lf 13577380161132323242064) (lf 102265520676922)) (node (node (lf 1564823) (lf 81372987424776) (lf 1564823) (lf 1564823)) (node (lf 113813078204559) (lf 111063828348996) (lf 113813078204559) (lf 113813078204559)) (lf 16980599027) (lf 83565836828696))) (node (node (node (lf 1122313) (lf 16912449576) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 9395896332) (lf 1466419) (lf 1466419)) (lf 778319) (lf 3522847)) (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 801722102901522452) (lf 16711622839) (lf 16711622839)) (lf 1117024664621465828) (lf 3473751)) (node (node (lf 12416393367) (lf 12819300408) (lf 12416393367) (lf 12416393367)) (node (lf 680003) (lf 7231952430489609371686) (lf 680003) (lf 680003)) (lf 16846315731) (lf 10939990040)) (node (node (lf 1400995) (lf 738665112927502344) (lf 1400995) (lf 1400995)) (node (lf 102158438020455122562727954) (lf 134154512400466) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 14020102025499227619436) (lf 102264782405656)))) (node (node (node (node (lf 1335429) (lf 10469310492) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 7748434226463977652232) (lf 22542605918217) (lf 22542605918217)) (node (lf 2007253) (lf 7748515317645549535288) (lf 2007253) (lf 2007253)) (lf 2023663)) (node (node (lf 5033385995) (lf 16643981356) (lf 5033385995) (lf 5033385995)) (node (lf 12013838485) (lf 7748515293456293724172) (lf 12013838485) (lf 12013838485)) (lf 1876069) (lf 3162419)) (node (node (lf 14161191059) (lf 8855419057754612645974) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 747687705345048612) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8389533805) (lf 3375473)) (node (node (lf 33537051025429) (lf 909834883244310596) (lf 33537051025429) (lf 33537051025429)) (node (lf 963883583311200390) (lf 7305793452179133595690) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121147447) (lf 1597484))) (node (node (node (lf 2483200005) (lf 138548935098396) (lf 2483200005) (lf 2483200005)) (node (lf 837765199679471754) (lf 9002956938666584981512) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430150809) (lf 909834882237677636) (lf 14430150809) (lf 14430150809)) (lf 3293443)) (node (node (lf 3020136461) (lf 136351656640566) (lf 3020136461) (lf 3020136461)) (node (lf 1098981675118133396) (lf 6125057704176870785044) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 15369543845) (lf 3178813)) (node (node (lf 10268876947) (lf 666609717040283660) (lf 10268876947) (lf 10268876947)) (node (lf 12953559227) (lf 7231952429390097743908) (lf 12953559227) (lf 12953559227)) (lf 16175194287) (lf 3219847)) (node (node (lf 270363) (lf 6272523563778688778248) (lf 270363) (lf 270363)) (node (lf 7315480645) (lf 111063023042616) (lf 7315480645) (lf 7315480645)) (lf 136905775554793) (lf 85771570872336))) (node (node (node (lf 2617319431) (lf 864793387331960872) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 91268860657676) (lf 1433647) (lf 1433647)) (node (lf 14698504347) (lf 1099005860212736104) (lf 14698504347) (lf 14698504347)) (lf 3293461)) (node (node (lf 3154239495) (lf 136352327729216) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023607) (lf 97866467393556) (lf 66524816023607) (lf 66524816023607)) (lf 1908841) (lf 3211591)) (node (node (lf 12282159239) (lf 882795693293994020) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 1098968476817391652) (lf 1581121) (lf 1581121)) (lf 1974510) (lf 734172510832263184)) (node (node (lf 2214830097) (lf 7231790284410349322248) (lf 2214830097) (lf 2214830097)) (node (lf 113813011087502) (lf 13154222148) (lf 113813011087502) (lf 113813011087502)) (lf 16846315739) (lf 954846689523728408))) (node (node (node (lf 9740061023700435124228) (lf 1135043453861691432) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11289920815357025861650) (lf 134149814779916) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 106994141370981130044981282) (lf 3309861)) (node (node (lf 10035389081661512728588) (lf 138552693194836) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16711622809) (lf 846758101054357524) (lf 16711622809) (lf 16711622809)) (lf 136355549880550) (lf 3490139)) (node (node (lf 828746454143238280) (lf 13289119814) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1728707) (lf 8560172046994641551398) (lf 1728707) (lf 1728707)) (lf 2007157) (lf 837759151358033948)) (node (node (lf 88255274378863047984037892) (lf 7231871349203642138632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8043744303020015894674) (lf 7231970451485188653106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 14020102025498824900668) (lf 9150449835259330035736)))) (node (node (node (node (lf 1335431) (lf 1116978477548273692) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 7231970428395444469768) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443416725) (lf 909828285167910968) (lf 16443416725) (lf 16443416725)) (lf 8658067577)) (node (node (lf 11476770955) (lf 1135039055815114796) (lf 11476770955) (lf 11476770955)) (node (lf 12685090965) (lf 9002902897670079692812) (lf 12685090965) (lf 12685090965)) (lf 7047258149) (lf 3326259)) (node (node (lf 14161240211) (lf 107764958093380) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 101166076067876) (lf 1548349) (lf 1548349)) (lf 110016824881924623630630956) (lf 3228021)) (node (node (lf 10478020867438799962124) (lf 107759387836479) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 6107553867) (lf 882798992701292586) (lf 6107553867) (lf 6107553867)) (lf 16712130743) (lf 136350381572140))) (node (node (node (lf 10000343173) (lf 9298122869240100470812) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 81373255860236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2040021) (lf 8560235113882099269700) (lf 2040021) (lf 2040021)) (lf 3211529)) (node (node (lf 702640716170477700) (lf 7600923351756606799930) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407855638) (lf 7748371182666264117268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047274567) (lf 3408193)) (node (node (lf 10268876933) (lf 882782497342480396) (lf 10268876933) (lf 10268876933)) (node (lf 12953559197) (lf 846766897147379748) (lf 12953559197) (lf 12953559197)) (lf 16040911023) (lf 3506557)) (node (node (lf 221199) (lf 7305541231908302716936) (lf 221199) (lf 221199)) (node (lf 5436383245) (lf 134152767569976) (lf 5436383245) (lf 5436383245)) (lf 136905641238713) (lf 9664036880))) (node (node (node (lf 10134560903) (lf 1116998268757737512) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 6789167508031340363788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1794205) (lf 3375389)) (node (node (lf 9731956871) (lf 9150539929242110165056) (lf 9731956871) (lf 9731956871)) (node (lf 35737953443865) (lf 111060607123476) (lf 35737953443865) (lf 35737953443865)) (lf 66528037642281) (lf 3457359)) (node (node (lf 13745439023113) (lf 945860936114782244) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705601568) (lf 101166210285606) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7852679219) (lf 837759150552727568)) (node (node (lf 4362346513) (lf 9002677715489687502856) (lf 4362346513) (lf 4362346513)) (node (lf 7583965263) (lf 13556645962) (lf 7583965263) (lf 7583965263)) (lf 16846119099) (lf 819738698689380376))) (node (node (node (lf 84122371432583) (lf 954863182198259756) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550824083) (lf 7231952416195958210572) (lf 12550824083) (lf 12550824083)) (lf 1876163) (lf 3162411)) (node (node (lf 79724123619464) (lf 138552827412566) (lf 79724123619464) (lf 79724123619464)) (node (lf 33539064487979) (lf 891794097328144404) (lf 33539064487979) (lf 33539064487979)) (lf 7315742795) (lf 3195235)) (node (node (lf 6107127819) (lf 778320) (lf 6107127819) (lf 6107127819)) (node (lf 125358554259650) (lf 9003056034351061729318) (lf 125358554259650) (lf 125358554259650)) (lf 13724936103172250681428) (lf 102265520603176)) (node (node (lf 1368103) (lf 7231889363602151653384) (lf 1368103) (lf 1368103)) (node (lf 64327135158341) (lf 882803390747803698) (lf 64327135158341) (lf 64327135158341)) (lf 139105000128700) (lf 119856968712216))))) (node (node (node (node (node (lf 155655) (lf 7896134288639582126104) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 103363220307976) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295916741) (lf 97863783284786) (lf 14295916741) (lf 14295916741)) (lf 1007727)) (node (node (lf 83572078723204) (lf 954868679756480556) (lf 83572078723204) (lf 83572078723204)) (node (lf 12685090995) (lf 7231970430594467725324) (lf 12685090995) (lf 12685090995)) (lf 1892515) (lf 3375405)) (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 1044916484659019796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040943787) (lf 3260777)) (node (node (lf 14698127515) (lf 884831) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 108863060230186) (lf 1630279) (lf 1630279)) (lf 16980549875) (lf 131948912074792))) (node (node (node (lf 1089541) (lf 7822284264148849655836) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 7748515291257270468616) (lf 1400875) (lf 1400875)) (node (lf 14430134471) (lf 882808886426894396) (lf 14430134471) (lf 14430134471)) (lf 8657969217)) (node (node (lf 13624369291) (lf 105565330604086) (lf 13624369291) (lf 13624369291)) (node (lf 12684927125) (lf 1044912086343876620) (lf 12684927125) (lf 12684927125)) (lf 7852564517) (lf 3522871)) (node (node (lf 46731190542357) (lf 12818907144) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860077) (lf 11006509092) (lf 68723570860077) (lf 68723570860077)) (lf 7584210991) (lf 3375481)) (node (node (lf 103914386186381) (lf 111057922941002) (lf 103914386186381) (lf 103914386186381)) (node (lf 1053962173398212802) (lf 11946033202) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2039929) (lf 864791194952532022))) (node (node (node (lf 13221601413) (lf 131948911886376) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723179) (lf 666609717912698892) (lf 59927477723179) (lf 59927477723179)) (node (lf 1794139) (lf 1044943972449714246) (lf 1794139) (lf 1794139)) (lf 3375377)) (node (node (lf 85771571798148) (lf 136351925076026) (lf 85771571798148) (lf 85771571798148)) (node (lf 9076653869361651925158) (lf 7231871355800711905300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15638257863) (lf 3547567)) (node (node (lf 5838675991) (lf 12819005460) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 891802891542118436) (lf 516155) (lf 516155)) (lf 70926084186217) (lf 3506559)) (node (node (lf 1269903) (lf 9002641686692668473352) (lf 1269903) (lf 1269903)) (node (lf 44535523106831) (lf 127555966140476) (lf 44535523106831) (lf 44535523106831)) (lf 8389615707) (lf 131951059927056))) (node (node (node (lf 11208417415) (lf 14630469672) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 103363488743436) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 138553096568988) (lf 3440927)) (node (node (lf 11745222791) (lf 131955220676686) (lf 11745222791) (lf 11745222791)) (node (lf 11511308765289750265880) (lf 134150351650836) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 13282196226605860028456) (lf 3342675)) (node (node (lf 10268893333) (lf 12819152934) (lf 10268893333) (lf 10268893333)) (node (lf 565315) (lf 127554489745446) (lf 565315) (lf 565315)) (lf 16443662515) (lf 89620398571544)) (node (node (lf 417827) (lf 7231862342004387381256) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 884816) (lf 50033618231379) (lf 50033618231379)) (lf 70926889558125) (lf 100065759117336)))) (node (node (node (node (lf 1106053) (lf 9298122867041077215256) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 9127690248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16443416787) (lf 846777892263657528) (lf 16443416787) (lf 16443416787)) (lf 115457138689183988937637950)) (node (node (lf 2885787659) (lf 14362001452) (lf 2885787659) (lf 2885787659)) (node (lf 12685041829) (lf 7305793435686459179020) (lf 12685041829) (lf 12685041829)) (lf 1990851) (lf 3457327)) (node (node (lf 5570453523) (lf 9150548944137946316878) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 6936723459416915230756) (lf 102816351084699) (lf 102816351084699)) (lf 7584194667) (lf 3244397)) (node (node (lf 8043618171440365453450) (lf 103361341284412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736550504384708614) (lf 11409391658) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16980549845) (lf 102265520603180))) (node (node (node (lf 4630585349) (lf 119857237147676) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 74774039101448) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14430036119) (lf 1044938474891575356) (lf 14430036119) (lf 14430036119)) (lf 3219847)) (node (node (lf 24740957921293) (lf 117659958689846) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675520901284) (lf 1044912086612508684) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 15638241445) (lf 3440955)) (node (node (lf 10182981046450943836164) (lf 945860934235734024) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311901) (lf 134151425392676) (lf 68723839311901) (lf 68723839311901)) (lf 16175194347) (lf 3506553)) (node (node (lf 12684861589) (lf 127550597431391) (lf 12684861589) (lf 12684861589)) (node (lf 5436432453) (lf 103366441533496) (lf 5436432453) (lf 5436432453)) (lf 66528306077753) (lf 14227767331))) (node (node (node (lf 1105927) (lf 12214255656) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 8560027917512914272268) (lf 59926403915789) (lf 59926403915789)) (node (lf 16846119123) (lf 1044946171472969802) (lf 16846119123) (lf 16846119123)) (lf 3178773)) (node (node (lf 5301739535) (lf 117660629778496) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 93468420816916) (lf 1515577) (lf 1515577)) (lf 16577781959) (lf 3293509)) (node (node (lf 12282175639) (lf 12819136548) (lf 12282175639) (lf 12282175639)) (node (lf 1564859) (lf 9002956954059747770404) (lf 1564859) (lf 1564859)) (lf 13577380161132323209296) (lf 105564055560256)) (node (node (lf 1564815) (lf 6567707497755597504520) (lf 1564815) (lf 1564815)) (node (lf 131405532717199) (lf 13153992772) (lf 131405532717199) (lf 131405532717199)) (lf 16980599019) (lf 819738698689347608))) (node (node (node (lf 13745036271623) (lf 1135023662652096552) (lf 13745036271623) (lf 13745036271623)) (node (lf 32439284424723) (lf 115458116829196) (lf 32439284424723) (lf 32439284424723)) (lf 843877) (lf 3178789)) (node (node (lf 44531361898509) (lf 119860995244116) (lf 44531361898509) (lf 44531361898509)) (node (lf 136901614297241) (lf 7231952420594004721684) (lf 136901614297241) (lf 136901614297241)) (lf 1117024664621465828) (lf 3539287)) (node (node (lf 10268876937) (lf 12819333180) (lf 10268876937) (lf 10268876937)) (node (lf 1614019) (lf 8560118003799113007142) (lf 1614019) (lf 1614019)) (lf 16846315699) (lf 89620666974236)) (node (node (lf 1466531) (lf 9002749773083725561864) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222074355730) (lf 15570141288) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 114852675792889672658419772) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 1134992876326158364) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 7231952413996934955016) (lf 57727112241189) (lf 57727112241189)) (node (lf 1745045) (lf 8560172056890246201400) (lf 1745045) (lf 1745045)) (lf 2023615)) (node (node (lf 5033517067) (lf 16912449580) (lf 5033517067) (lf 5033517067)) (node (lf 16443138213) (lf 8560172032700990390284) (lf 16443138213) (lf 16443138213)) (lf 7315726437) (lf 3227955)) (node (node (lf 12013723795) (lf 9298140915524447191126) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 9002758795676143108132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 68727060930605) (lf 3482023)) (node (node (lf 33537319477269) (lf 107764957970500) (lf 33537319477269) (lf 33537319477269)) (node (lf 1035941177349128326) (lf 7453367404769078444074) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7986667575) (lf 117658683621420))) (node (node (node (lf 4630683653) (lf 7896134290838605381660) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422562) (lf 1044909887589253128) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 2040023) (lf 8560199085085080240196) (lf 2040023) (lf 2040023)) (lf 3326211)) (node (node (lf 80999653353768227677749252) (lf 7896134305132256542774) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1098981675520786580) (lf 90169885884436) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 1892455) (lf 3277117)) (node (node (lf 10537312403) (lf 860277698176778252) (lf 10537312403) (lf 10537312403)) (node (lf 139101174472891) (lf 8560118002699601379364) (lf 139101174472891) (lf 139101174472891)) (lf 16040943823) (lf 3375485)) (node (node (lf 270351) (lf 76974940848136) (lf 270351) (lf 270351)) (node (lf 5033730061) (lf 12348686392) (lf 5033730061) (lf 5033730061)) (lf 16712130793) (lf 9664004112))) (node (node (node (lf 4764803079) (lf 12482723880) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 747674511205515276) (lf 61026049777679) (lf 61026049777679)) (lf 120410684874907) (lf 3326229)) (node (node (lf 5301723143) (lf 138551351017536) (lf 5301723143) (lf 5301723143)) (node (lf 31339772715033) (lf 101165002326036) (lf 31339772715033) (lf 31339772715033)) (lf 66528037642343) (lf 3293511)) (node (node (lf 14429642887) (lf 891817740586237988) (lf 14429642887) (lf 14429642887)) (node (lf 11806208975238779568160) (lf 93469628776486) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16175186152) (lf 89619861667856)) (node (node (lf 4362346525) (lf 7453151213295266594824) (lf 4362346525) (lf 4362346525)) (node (lf 130855776895118) (lf 134153572876356) (lf 130855776895118) (lf 130855776895118)) (lf 16846315707) (lf 963853888912687128))) (node (node (node (lf 9740061028098481635332) (lf 11677319212) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550856883) (lf 7231925394598193938444) (lf 12550856883) (lf 12550856883)) (lf 1892581) (lf 3326245)) (node (node (lf 10035389081661512728584) (lf 119861129461846) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 136902151184537) (lf 7453367392674450538516) (lf 136902151184537) (lf 136902151184537)) (lf 136355549880548) (lf 3318163)) (node (node (lf 1269787) (lf 13557555274) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 882796793678037030) (lf 1613893) (lf 1613893)) (lf 66528306159701) (lf 864780749122306076)) (node (node (lf 10773348921001831055364) (lf 8560036922513145774088) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8929188018558074372242) (lf 846774593728774194) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16980599029) (lf 113259898847256)))) (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 7453331357280361742344) (lf 31338833158153) (lf 31338833158153)) (node (lf 134704470204565) (lf 101162318168120) (lf 134704470204565) (lf 134704470204565)) (lf 8658067569)) (node (node (lf 13624254603) (lf 105564793733166) (lf 13624254603) (lf 13624254603)) (node (lf 16443220153) (lf 909804095912099852) (lf 16443220153) (lf 16443220153)) (lf 7852630117) (lf 3359031)) (node (node (lf 14161436819) (lf 12818677855) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026797) (lf 103365099356196) (lf 35738222026797) (lf 35738222026797)) (lf 1957999) (lf 3277173)) (node (node (lf 10478020865789331144716) (lf 107759388057668) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7181295691) (lf 891806191956049962) (lf 7181295691) (lf 7181295691)) (lf 16577880279) (lf 138549404860460))) (node (node (node (lf 11074084997) (lf 100059182366760) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898341) (lf 7305577262904345001996) (lf 33538124898341) (lf 33538124898341)) (node (lf 1745049) (lf 945863681135755332) (lf 1745049) (lf 1745049)) (lf 3260681)) (node (node (lf 702640716170477700) (lf 7896071256936496496698) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407757334) (lf 8560027921910960783380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047274535) (lf 3440961)) (node (node (lf 10537312389) (lf 882782499154460684) (lf 10537312389) (lf 10537312389)) (node (lf 16980123837) (lf 7748515306650433257508) (lf 16980123837) (lf 16980123837)) (lf 16040714415) (lf 3539325)) (node (node (lf 778267) (lf 7453115184498247565320) (lf 778267) (lf 778267)) (node (lf 7315529741) (lf 107764756545596) (lf 7315529741) (lf 7315529741)) (lf 16712114361) (lf 95667175669776))) (node (node (node (lf 11208302727) (lf 1135012667535654952) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 7231889365801174908940) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16980336797) (lf 3391773)) (node (node (lf 11745239183) (lf 9298113881832055013440) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023593) (lf 9932767252) (lf 66524816023593) (lf 66524816023593)) (lf 108807751488355205487820840) (lf 3162451)) (node (node (lf 18143619751945) (lf 1044940127917113380) (lf 18143619751945) (lf 18143619751945)) (node (lf 11806492703664705568800) (lf 103365233573926) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7718199347) (lf 864780748316999696)) (node (node (lf 1335331) (lf 6125057697579801018376) (lf 1335331) (lf 1335331)) (node (lf 5436465169) (lf 127556905664586) (lf 5436465169) (lf 5436465169)) (lf 9298289549712696230074) (lf 864774695634173976))) (node (node (node (lf 84122371432581) (lf 12482723884) (lf 84122371432581) (lf 84122371432581)) (node (lf 16308986035) (lf 7453313345080875483148) (lf 16308986035) (lf 16308986035)) (lf 1876131) (lf 3244331)) (node (node (lf 79724123619464) (lf 131956025983066) (lf 79724123619464) (lf 79724123619464)) (node (lf 33539064487963) (lf 909808495837659156) (lf 33539064487963) (lf 33539064487963)) (lf 7315742763) (lf 3260771)) (node (node (lf 6107389979) (lf 14094426194) (lf 6107389979) (lf 6107389979)) (node (lf 116561454579844) (lf 97867943788586) (lf 116561454579844) (lf 116561454579844)) (lf 13724918087124272316500) (lf 105564055535656)) (node (node (lf 30239724216359) (lf 7453250292487068925960) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734814781461) (lf 7453376416366379712562) (lf 46734814781461) (lf 46734814781461)) (lf 1056891) (lf 131951596797976))))) (node (node (node (node (node (lf 155659) (lf 9150512885654113337368) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 111059801817096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16443416787) (lf 1098976173398556722) (lf 16443416787) (lf 16443416787)) (lf 1007711)) (node (node (lf 83572548509830) (lf 1116998268757737516) (lf 83572548509830) (lf 83572548509830)) (node (lf 12416606373) (lf 846753701128798220) (lf 12416606373) (lf 12416606373)) (lf 1990891) (lf 3457325)) (node (node (lf 1812111379) (lf 138555109113976) (lf 1812111379) (lf 1812111379)) (node (lf 103916399648939) (lf 1098959680724369428) (lf 103916399648939) (lf 103916399648939)) (lf 16846250187) (lf 3309929)) (node (node (lf 12550627475) (lf 16376127604) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504854511682) (lf 111062083518506) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16980582645) (lf 136347495456808))) (node (node (node (lf 872488965) (lf 9150449837458353291292) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 882780301003620360) (lf 32438747504683) (lf 32438747504683)) (node (lf 16577650899) (lf 882808888305942588) (lf 16577650899) (lf 16577650899)) (lf 3162371)) (node (node (lf 13624500363) (lf 7822284278442500816950) (lf 13624500363) (lf 13624500363)) (node (lf 16443220133) (lf 76973062357004) (lf 16443220133) (lf 16443220133)) (lf 6778560549) (lf 3277113)) (node (node (lf 10182728842672787832836) (lf 860288693024784392) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 115459727441956) (lf 68723570860061) (lf 68723570860061)) (lf 7449960527) (lf 3408249)) (node (node (lf 10537361549) (lf 12818677840) (lf 10537361549) (lf 10537361549)) (node (lf 981897982089117834) (lf 127555295051826) (lf 981897982089117834) (lf 981897982089117834)) (lf 66528440393833) (lf 981884785264377910))) (node (node (node (lf 11074183301) (lf 138546786959400) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 9002677717688710758412) (lf 59926403964941) (lf 59926403964941)) (node (lf 12765696389844703002698) (lf 1098987168515063878) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3457297)) (node (node (lf 1171471) (lf 138550948364346) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 7748380189865518874644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15638257831) (lf 3178821)) (node (node (lf 5838921751) (lf 882786897200971796) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 891802893421166628) (lf 516151) (lf 516151)) (lf 62129722695761) (lf 3539327)) (node (node (lf 1564827) (lf 6051198663690790535176) (lf 1564827) (lf 1564827)) (node (lf 100949364644900102929465358) (lf 12617351228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389615675) (lf 136349106503696))) (node (node (node (lf 13355901063) (lf 16107044904) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 107761535320076) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 778331) (lf 3473695)) (node (node (lf 13892706439) (lf 136353267253326) (lf 13892706439) (lf 13892706439)) (node (lf 12953526455) (lf 7231925398996240449556) (lf 12953526455) (lf 12953526455)) (lf 136905372803303) (lf 3359063)) (node (node (lf 101715094462601) (lf 12819185706) (lf 101715094462601) (lf 101715094462601)) (node (lf 581699) (lf 11140956198) (lf 581699) (lf 581699)) (lf 16577880275) (lf 107212584615960)) (node (node (lf 1351843) (lf 738665111048454152) (lf 1351843) (lf 1351843)) (node (lf 102158438020456222141603906) (lf 16375513168) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 70926889558077) (lf 7600878297068635340824)))) (node (node (node (node (lf 1138821) (lf 837755296490520604) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 6936777487219280986120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916693) (lf 7453367412465659838520) (lf 14295916693) (lf 14295916693)) (lf 2056439)) (node (node (lf 5033271307) (lf 14630469676) (lf 5033271307) (lf 5033271307)) (node (lf 12685041813) (lf 7453367388276404027404) (lf 12685041813) (lf 12685041813)) (lf 1990819) (lf 3506479)) (node (node (lf 10134659219) (lf 9298122896727891165262) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 7231871364596804927524) (lf 138001260109995) (lf 138001260109995)) (lf 8389501035) (lf 3211631)) (node (node (lf 1286173) (lf 103361341546556) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 134151828045866) (lf 127008023109831) (lf 127008023109831)) (lf 9298276040563618513108) (lf 105564055535660))) (node (node (node (lf 1409392645) (lf 131951865233436) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 1098953083654373384) (lf 102816082649227) (lf 102816082649227)) (node (lf 1108003719927611542) (lf 1098981670956924988) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260675)) (node (node (lf 1946296333) (lf 119858981978166) (lf 1946296333) (lf 1946296333)) (node (lf 1098981675520901268) (lf 9003056020057410568204) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 16443547845) (lf 3473723)) (node (node (lf 10182981046451145187332) (lf 105012488142856) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723570745373) (lf 7453286336677250744356) (lf 68723570745373) (lf 68723570745373)) (lf 16175194343) (lf 3539321)) (node (node (lf 12684861581) (lf 5460866824533992112136) (lf 12684861581) (lf 12684861581)) (node (lf 7315529803) (lf 107764488110136) (lf 7315529803) (lf 7315529803)) (lf 13872528070710259515448) (lf 16107462768))) (node (node (node (lf 1006706695) (lf 963870381587218472) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723149) (lf 9002749775282748817420) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698569883) (lf 1099005860212703312) (lf 14698569883) (lf 14698569883)) (lf 3195157)) (node (node (lf 3154239499) (lf 119859653066816) (lf 3154239499) (lf 3154239499)) (node (lf 35737953558569) (lf 7231889370199221420052) (lf 35737953558569) (lf 35737953558569)) (lf 16577781927) (lf 3342661)) (node (node (lf 12282159251) (lf 860288694903832612) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 1044925280752042020) (lf 1564855) (lf 1564855)) (lf 16175186152) (lf 119857706909763)) (node (node (lf 104463940632718) (lf 6789068426640514777096) (lf 104463940632718) (lf 104463940632718)) (node (lf 131405532684431) (lf 115461874925636) (lf 131405532684431) (lf 131405532684431)) (lf 16980599003) (lf 864774695634141208))) (node (node (node (lf 22541666164743) (lf 1135024762163740712) (lf 22541666164743) (lf 22541666164743)) (node (lf 11289668611578869858322) (lf 127552744914956) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 942181) (lf 3195173)) (node (node (lf 44531361882121) (lf 131955623329876) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953526425) (lf 7748461254658811691028) (lf 12953526425) (lf 12953526425)) (lf 131957033582820) (lf 3359067)) (node (node (lf 12416393365) (lf 13154902084) (lf 12416393365) (lf 12416393365)) (node (lf 1630403) (lf 9002839861568947552294) (lf 1630403) (lf 1630403)) (lf 16309182643) (lf 89620667007004)) (node (node (lf 55528357437477) (lf 91268592222216) (lf 55528357437477) (lf 55528357437477)) (node (lf 133605092909203) (lf 134155988795496) (lf 133605092909203) (lf 133605092909203)) (lf 14020102025499227619388) (lf 7600923333064909127704)))) (node (node (node (node (lf 1138823) (lf 10469343260) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 8560117987306438590472) (lf 31338833174537) (lf 31338833174537)) (node (lf 16443416773) (lf 882806689282687032) (lf 16443416773) (lf 16443416773)) (lf 1958079)) (node (node (lf 9597722763) (lf 1117009263874179116) (lf 9597722763) (lf 9597722763)) (node (lf 16443138197) (lf 882782500026875916) (lf 16443138197) (lf 16443138197)) (lf 7852597349) (lf 3277107)) (node (node (lf 14161207443) (lf 9298239994716249522262) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 93469494558756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7584194605) (lf 3539313)) (node (node (lf 33537050976269) (lf 1044942878508122180) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575395639430) (lf 7748515309948968140842) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16712130803) (lf 119857706909740))) (node (node (node (lf 4630814725) (lf 9298113862040845713436) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981793255562) (lf 1098953083654602760) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761433) (lf 909834884116725828) (lf 1761433) (lf 1761433)) (lf 3350935)) (node (node (lf 86321394720907) (lf 9150539923744552026166) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499191) (lf 7231862348601457147924) (lf 1499191) (lf 1499191)) (lf 7449944167) (lf 3350935)) (node (node (lf 86321931657349) (lf 738667311078342668) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685107357) (lf 828752498637864996) (lf 12685107357) (lf 12685107357)) (lf 16040943791) (lf 3391869)) (node (node (lf 778273) (lf 6936606350433440595976) (lf 778273) (lf 778273)) (node (lf 7315480589) (lf 127555697705016) (lf 7315480589) (lf 7315480589)) (lf 136905775456441) (lf 1116971880478474256))) (node (node (node (lf 4765048839) (lf 1135009369000722472) (lf 4765048839) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 93467883945996) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1794261) (lf 3424537)) (node (node (lf 5301985295) (lf 7896134310629814681664) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136297) (lf 103364025614356) (lf 66524279136297) (lf 66524279136297)) (lf 62129454243881) (lf 3342663)) (node (node (lf 14429905047) (lf 909832139095752740) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601592) (lf 765703203366191142) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1974504) (lf 89619861700624)) (node (node (lf 2214797329) (lf 7748299118475156291592) (lf 2214797329) (lf 2214797329)) (node (lf 130855776862350) (lf 13288210502) (lf 130855776862350) (lf 130855776862350)) (lf 16846250203) (lf 1116976278524985368))) (node (node (node (lf 9740061028098951421958) (lf 864791188308672556) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12282388627) (lf 801717706734059532) (lf 12282388627) (lf 12282388627)) (lf 1925349) (lf 3162407)) (node (node (lf 10035389081661512712200) (lf 131955757547606) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1116998273120780440) (lf 882786898073387028) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1925227) (lf 3514795)) (node (node (lf 3959660571) (lf 655423) (lf 3959660571) (lf 3959660571)) (node (lf 11953940565910645915652) (lf 9002893904764476096550) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68727597867093) (lf 10939105320)) (node (node (lf 10773348923200854310916) (lf 9002758780282980319240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8929206032956583854226) (lf 7453367409167124955186) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139105067245757) (lf 116558433779736)))) (node (node (node (node (lf 1335435) (lf 9150422815860589019164) (lf 1335435) (lf 1335435)) (node (lf 57728185999397) (lf 846751503984590856) (lf 57728185999397) (lf 57728185999397)) (node (lf 1761367) (lf 9002956965054864048184) (lf 1761367) (lf 1761367)) (lf 8658067521)) (node (node (lf 11476787339) (lf 116559910174766) (lf 11476787339) (lf 11476787339)) (node (lf 12416491669) (lf 8560199054298754662412) (lf 12416491669) (lf 12416491669)) (lf 7315693637) (lf 3408183)) (node (node (lf 7748434236364146507923) (lf 630578720997998600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 107763145932836) (lf 35738222026781) (lf 35738222026781)) (lf 7584211051) (lf 3309941)) (node (node (lf 10478020867438799912972) (lf 108858899685446) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 6107521035) (lf 101167015591986) (lf 6107521035) (lf 6107521035)) (lf 16577880247) (lf 138546787147820))) (node (node (node (lf 13221568645) (lf 105557411594280) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 7453151215494289850380) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711852185) (lf 1044942872938086468) (lf 16711852185) (lf 16711852185)) (lf 3293449)) (node (node (lf 79174300680324) (lf 9150449853951027707962) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957927) (lf 738671709997269012) (lf 101717107957927) (lf 101717107957927)) (lf 6912794663) (lf 3473729)) (node (node (lf 14295474325) (lf 891789698409218060) (lf 14295474325) (lf 14295474325)) (node (lf 16980091037) (lf 8560172045895129923620) (lf 16980091037) (lf 16980091037)) (lf 8855513644349823500462) (lf 3359103)) (node (node (lf 778263) (lf 7748263089678137262088) (lf 778263) (lf 778263)) (node (lf 7315431437) (lf 108864268189756) (lf 7315431437) (lf 7315431437)) (lf 16712016057) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 13825065000) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 9002776796880513089548) (lf 96218744414351) (lf 96218744414351)) (lf 2072789) (lf 3440925)) (node (node (lf 13892722831) (lf 116562057658446) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023577) (lf 115458653700116) (lf 66524816023577) (lf 66524816023577)) (lf 13282160193960349040680) (lf 3195219)) (node (node (lf 31337759285257) (lf 105014367191076) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115624304824) (lf 107763280150566) (lf 106115624304824) (lf 106115624304824)) (lf 16577896691) (lf 10939924496)) (node (node (lf 303139) (lf 6272631650169745866760) (lf 303139) (lf 303139)) (node (lf 62127843434513) (lf 13556875338) (lf 62127843434513) (lf 62127843434513)) (lf 2072701) (lf 10200907800))) (node (node (node (lf 684626317392527492) (lf 1080966172666970156) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16308920467) (lf 828739302619283468) (lf 16308920467) (lf 16308920467)) (lf 1925351) (lf 3260715)) (node (node (lf 9731948684) (lf 136354072559706) (lf 9731948684) (lf 9731948684)) (node (lf 67624059232307) (lf 1044916484390387732) (lf 67624059232307) (lf 67624059232307)) (lf 8255266891) (lf 3342691)) (node (node (lf 10537361555) (lf 15570821224) (lf 10537361555) (lf 10537361555)) (node (lf 125357547602052) (lf 101166478721066) (lf 125357547602052) (lf 125357547602052)) (lf 13724936101522781798484) (lf 1335336)) (node (node (lf 56628003282983) (lf 765686710691774472) (lf 56628003282983) (lf 56628003282983)) (node (lf 64327135158293) (lf 8560199075189475590194) (lf 64327135158293) (lf 64327135158293)) (lf 1056879) (lf 136349643374616))))))
set_option maxRecDepth 524288 in
private def p19683 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aa2387c7110e391ad638886b48d4f1c44353452b8e6614aa335c7310cd5189e39886268dbb1cc436e460d8e8e183237fc7430c191bf63a2860c8df71cfc306452b8e1e14aa239c6fd08e51be637d84728cd71be423946698dfe11ca0e0c6690381199e33381c08ccb19ac0e046358cca0702005c635001518ce319800a8c5f18bc005462b8c56002a313c627001532960ef849d19490c161a283048893119c224442188d21082211c46908450fae1b583ea91530d34454438186da0e021c1c36d070533de1a68cf69a030dcc6804d1985de0d7a661c4d11985337e2808cde997b0dc465e4cb786e232da64dc4a119350c0e1a2830298970dc46254caf86ce32ba643c351190d345e0228c6a98cf12ac6334c71809231c2132c35104c908ce0f58232846f07ac11b423583d608d21bec36d06f90dee1b6837a874f0dc41d343a586e20e92162c34f05890b261a782c885970d3c16543f186e60fc218cc34d06310c4e1a6831286230d34188420d83d20832104c1e90411083e0f4820e847307ac11c43f386e60fca103c1e9040d0e5e1b7839685870d3c16142c7869e0b1a141c1ed050508ee0f5823a872b0dbc1ca439186de0e421c9c36f07250ea61b883a887570dc41d543f786e60fda0c2c37103090e661b7839899d707ac6754c97869e325a637c04518dd32060f48c80883b012420e4d15821209c4665812c9a270404030820a8caf1cac32b4d11844e2c5a133c207041a132c1334d0f806a0dda686c12d19b20dda350c72b0d41342e29985509a1315f41bb8d078d9a1c7a562c1090fd1221e56288869a0b194c38f4d0380c22b1c105439980d213441cc4ac781ca0384011437786ca0dda3f2cac70fca1f44168884c8fcb0b6c3f24ac78fda229416a885887eb0dcc1fa4ac5958a2b1c2008b70958b0ffc1fd8ac499af0d4406e8c86987711d40624b7983aa0c7c565c177033122fe20083ff1875198e3628662915317441894381807e0e02425c4c709e1209e297852d09211f8e1a7814d05851ca639587288f9f1f8c41387cf05a61f32413c2df05b2212a3f1c2e105ae0b743f1481f898e13b240dc4b319ad1fa61b28035025633641bb43f58ade0fd23ebc7e90fad1fce3f98827103e0c7440d488795962de41fe8b7691032f5457283fd17d50fd608e83f48fe722fc443831f11010c561a683148387070c0b946838d6e1a0a3f4c7e905b60b4442847e990b60b5445447d78fd21f5c16787f29a03044c1fb4cff99fa01741064cfd899e132c30c427183ca09c245fc323065222fa67dc24f149133e61b9811307e933de2e8831499eb0dcc1fa47e58fca0b3c3f647078e0e18fe37a863e99e70b240a68cf182a60212677c36f098a0e52368c1e9098e08221afc34b067a0d7a344c6d10d1133b6065825c862f0d3418b4ceb8a16029c11c426986a209a2674ca5714ca09145384ce789321382672c53b0a6e1242671c1e3011a08b2670c49906ed337e0f1809504591b3637a86cc99bb042c01983ff1926323409546538dea194a66dc2e10af9336636786558d6e195266bc04b018930ce2688c3299ab0d2c1af4cd38a4a0d24065825a99a3037407f4ccf8a4a14542a54ccd8c3e0d62665c6930c99172e2e58618999316dc30c46938e621a4a663ccc7043a085c5874cc796d6084c59942bb868e0aea662c4ad0189330e15f8c32998312b465fc043018932f604e83a699731d04344465d8e7219722e5c5cd0b961242631c0dd020107e65928b6304262822062c1e703f10306060800f0189082e0f4820a989702741d44c3383d2318a553cbe507662f6a54eca9d187232e46194a9d953a0ed41d98aa6953b312c1df8a9c99770d2c1b14cb9876e0ecc5484c7b81d231ea65bc09d07550c0e2e4817d060532d6296861899671004084812c9963126c0fa4caf897e015c1c64cad83e632ae0398ca98cde18ee399863a994f14cc2a94ca5849607da651c18f08c932860ef866d03e9327e2e88618993b08840f94c9b83be00c412681f68e470c240e7470d8e461c3264cc5e90afd18c6318871d0afd325e2d18157058d32561ff810b0259324e25281f699230dac2ac810b07d5323e0968c8d8ce2194638886508b6716cc30c4c8b8cb21bdc3964c898a62154a643c53304d132161a381430b260af42d8869d8d3a1d043924089813602ea043c089001a021a641c5b50c3131fe1b88c7e9903131c1608065041931fe28580a707510446088810f039d31f634987310e3131d6270867798ea19da63dc53d07a931e61a882668cf3053417481728c6f18dc33c46d58dea1b52368c7410e2518a631486d098ef1b4463ac7310e0110761b6841c8cf71cc433d4c7389fa13ec5ca46e18c621b82381c4bb071518b631687028d2f18c434b46d38c5a1b4a638c36d08320df21bfc36d09660dfa20ec4af083931be1b684ab06fd107620e838084c70d441314c67883229361b683809497319c52584ab149931b6398867698d70db41bf4c698d2a19f6391867c98cf12b42598a948c8f1c54323414b82a20554011414982960524011436186960d82632c0cb01e9318e034820c98c31aa43a0873486b70d0c1ad4c5f815a03c262eca57049a2e3262dca491656091c58b4185830206141d541f383be07ca62ccba90a8e2e9a1c1c0450705315e127824514ad3156122824b162d) (ReplayFast.packedGroup 6 0x256c1a78351077e24d4206844b013a0fdc1d5801908fe083a36cc4bb00aa00ac36c86f50cda19cc33786290c7e18b4381807309be0f7c4ca49a78056380236cc02b134e0ee41df83b30dea12ec02a866d0ce619bc314863f0c5a1c0c03a807309be075c06685430db1269e01580551c0e18a438186f50ce618fc03983dd134d381e015866d0de938161a683511c07142c053823a9c031b3c33a86f49bff00ac37a4dfb92ca37ec1a8834f08ea08226fdc9651bf631aa6b0c49b1ac21bd26fec6d30c5537560848dd49bf70d3c1a8800d040d37e61a783511bef1344034820e9beb00cc0af8dd49be70d3c1a883a5074e11fc00b820e9be3005c05e4def89760e1a6f6c44b196d37ae2128de980be0e5a6f3c4af06f537962b1858e8e73186c39c4de3869a0d3c6f0c11d0ade0a0a6efc4ab1b81319e25583828d230124633460d8d2218326eec04b0966293266dc55b0212377413886990d26194c38c8cdb0255377616a82d71bb704ac682857c9bb30bec27e8ce29baf026c1194dd58256323437a4dd38976374602a838c9b9f00cc0958c8d03e9373625d8ce69b97109467c4dc9884a13141cb4dc78aba04341f44381895e105c1c04dc583ee15f46e1c70f0ce1370601f8c6a9b7f156c2be4dbd89560e0269dc34f06a2017410346fb8a4a152a1a2c3450b8e1bea2b6c1db1a7509960f581e904c90fbe1f7842e8ad315b42b445f18b8e17c213fc27f023e158c1584dbb895e345a6dcc6130aa1108e2c88145084536de015821d094a32a603a8ca903e936d606c80db004536ce0c0817f00fa01ec0114d259a4a0d721b1c595028e0af2133c34b01ba33441b182669b6305142c884209b430bbc65d4d9f86760d821b1c0dd19a2026c6d0834b06c20d8c19d833305ce367a6d7c33306c136b633a86689b5709ac2b982b29b5308745944da7894e0dda6d2c2f11975198e19386629b47280c5db8221163536861b083331a95367e11c847f041a00340614d9d8136030a6cdc2d90286164c15e4d9982ae10ba6cbc5910b5d365608d8117039d364e00780170109364619e836084cf098c1b08cbb06760b9c1338d8f801a005c0614d8d869a060c0e74d8b83060c5a6c4c53d01d20f5a6becb1d14ca08fc5c04687828e35f2342c30506b61aac35d42518a4a0c7411382510d0a1a1c65c86bf04b606d46934cd383b6334c3128cb90d720d726b1c0ad149113d637d8d6289e713cc23a84f48ccf199c0794d8780a6080a6bfc53d1afd361628482389b0717142f84d81828a0702352c6a50c1935fe07482689afb165415d4d7b8b92066a331c1770b8e198c0cd4d798b9217ba6bbc03b00b6008a6bac1c5020135ce01f837c9ae3195c35e835c9adf062c18a4d6d954e2f3236cc6d9078d35ae1ad819b1ad319843604d479a8e0dda6b3cbe504962c926acc177064e35626b2c14302c5199e32386669ac71c4c2a545698ad218626b0c4e11abf18b43374d5d8c4e19b40fb4d5b865a187c1ad46d98db203ca6acc5c70609355e30f8d5586b617c46a9c7110d75354609b81310045353e11383049a8b02b46a24d4d808a0df26a5c26304d214dc11c4d49837634ea6a3c6750d9d3516065822701e6334c322ccb90c89350e0e481729a8304940b04d3f829a0b1a69ec0cb1a770d6c69280f285031754140473d81b60402140c18705020c62331c5f10b93198c39e417d82fa17241824d39842603c269bc14d059134d602e820a9a6709045aa4d31898e082a697cd2506b534b626883968e83171c3a08525044e33ce3898cb90d5233cc12d4d2b824a0662694c1d51a4f18941ad4d258c921b02691c0dd19c1348625484f09a3f05dc0cd4d1d8072346e04e80c29a130ee453345fd8bfa0d6a681c6c30e2d33fe16d835499f719643604cf383760c12676c05b010511261f284488db31b643224ce18a6631e266ec52904b9333e26284f08c9712ac1bd454d81ea192c2a64ccd8dc21b2a65ac21b16511a0e341866880b7016402d81ce8dfb070437e4cb381e6152c325c64b0e2d32c629883d69943005c03f4c9389463422642c5310a9d317e1fd8ad88faf14cc13247cf89463282133c1e904cd1d1e1a78cf28e8b07a467f474383d2340a3a0c61d199d1cfe2528c988e730b64642473783a6317a399c02d19c117362e68cb48e63092c67d472b869233b238ec7cf0fad0d0e1a18ccc8e2b077c66e470386ce1c0a37bc03319251bd60ef8cb08de700d4659426f83ca09ba1aec34306b9096e1a4825a845b078c116422b83c608aa362c1db18c90e1e1b38386871b0d9c1c642bd868e0af2101c1e1040508060f0820084bb0d2412e42578692095a12cc34904b107d60ef81f483e3077c0f841f783be07da139c1e504e50d661a1835886af0d0c1ab435586860d521f4c36b07d10e261b3838887170d9c1c543e786d60f9a1f6c36b07d90f1e23583c6888f119c22346658d8a1992361c6c50d851a9636286a48d231b14348464b8d8a192a0e0c6f70381198637b86608d6f1bdc37946498dee192232cc6f70cb1002e35b800a8ceb1adc33a46418d6e190234dc6b70d3518ce37a86328c871bd432146e38dea1b8a36dc7150db51a3638a868c8d0f1c5434346e98e561ba2388c7390e6d1bc639c86f08d571ce435546fb8e821bea377c7410ddd1b9e3a086e68db31d0436c46a98e82)) (q (ReplayFast.packedGroup 6 0x19b457e86dd073e0eaa287c3b11601136623b849308ea0ef455c83bd160613641db8ada89b31564110824d03e619b436e8629077a0eac1d4844507820fac1f38005083e0e5c3818af8873f11141f340d388ee124c4ec89c713b626bc2ac8c9b0cda19c436e870f0afa1cfc2d689d1139e0a144e68e0d088a0eac1db89d4815711dc2498475004a003c00688430156034c4d889eb077a279a069c55902160dac0ef80d313860e7c1f483eb083e11141cb83ab137626f425d84fb08e61c3c328857f192a177c651439f83be1b9437086dd0cea1c6437a86f70afe15f426c851108e5034e0ef839f0e2a156408583eb088a0eac51583b1145902ae2ac810b092627045568a990ab2042c23b849308ea0dac59583bd0a1e079406986530dc632545a18055015618ca287c3bd166108ae25d80550715034e38f8b2b0ab20dac2bf857d0b4a034c32686dd155e13643d6892c81a71c7c2ac857d0b4e16b42d28b2b0afe17844cb83bd02160dac64a812b032205640ad822b0dc22cc434c81e504e2034c139422b9c3e0fa2069c0d3097a143c23940d38d020af434f86a30d561a3418284fd048e0234239822b0c5e12dc069825c92b712ec4ad4aad892611d45568aff0446086c5868b3714962c4a586c21b0446124c4cb8b49168e2c325a4c475041a2c3658582851619265e4cb81970e3e194c64a4b47857e368a5a2c4fd048e338a5a1c3e9083e0e5c5a24aff96861c7c3298afe968711d42498aad0ab211dc2be85a5155e1b9432a8aff992a02cc4454aaf8ab2042c1f483eb083e11141cb83ab08860564095864f0c762abc2068b46955f10341db8b42955b15640858a99844207d4541c66d0ce619c436e86530e1e2bfa525c2bf0419290e25e8d86938321841108a489087042c2498475004a00344e08a4f138a08844218a790aba37540fa81590cda19bc36e862d07d2107c1cb84431536169451ac4bb09c1210e0858a4f044237d454182851562293c545824b0442210a4e0c10b092611d44e08b53146e08846fa8c23146a302c5a9888b050a09246174a358442042c012800d0aba07d433686730cde18a436e863f0c5a0fa420f8397188e258c62849c1877a2d2c126888a80df144c477400b9486002c6298aaf077a313a005c477092611d4012800f001a01bc5a78a35155a077c005839f8dca195433a8c9501661bda005c55902160094007800d07d20fac20f8445072e0eac6228c4d00aa023c005406f8ab2042c23b849308ea2d2452589c100de002c54c83eb088a0eac1cf8a9e9533077c37286dd0cea1c6437b85190afd01be085805515320e5c20f83e90dca195433a812b00de07d2005c1df0ab2042c1b586270016193438c86e515ff04ac2be83e902b22bfa70fc41f08852d2638a83bd16912c16372865502551c562ac810b03be093438a86f702b219b433886dd0e1e0fa42be8aff883e16942214a43960a290c1de8afe9c3b162c2fd4d998b463662709c10d04e6384c0fb4e1b9c2607d270cc70f1c2f09cc37983270afd3856252855b03ea09c4709c6930cd938460ea8d6a9c1b04347064e0f894e00dc0fb4e0d8aba0faa003c00704e5382e31185af06ba3826361872e9c0f09cc34d86689c0b1a4c3594e018c460d726fdc477090e163a6fcc109006a04ac66582708c6f18dc3674df3898a37aa3e6c15f0f9937360c780c29abf189c3264979930625bc1dc89789953057c3f44c99803a004405f4c3b802e02fa4d4c21303e9269e02982131951268e1a7834b02e216fc17b499787fe156464c49958a2632ca4b2c5ad0af9258e25d805509be01cc1ef838a83e319d40f8495b80aa256a4afc54709bd2576039870709bd256e1e1838a92b312ec26f403b80ba00ea4abc56319e9255625484171499083e4b2834f06a21b4410749298b7213aa341c0371251083e4b28955041d1406280868319bd25561a78351040e00341a78351187608224a8c63f0819083e6fd820f12aa126c24c895092ab265c253895c841f25946fd820e8db71b6c3754081821a189a01dc03b02da02024a5cc8b02c11bee37d86890e5524d620f816f088522de16788b6925f156c387857c9247112c1f847cf88022b122bac0370aea07d2206c05500e9083e107896e8477357c26e420f881a1f3c49a897f041e257c11d8d3b125d15d6337862d1b9908ee01b84bb0ab607941b280550442381c4d386290cd60ddc1c583fb07820e744d489a3089637ca107c97f129a156c1a6834f06a215d41108207041234ec107801708fe13f411d8922925b143c33547cf8f9e25a2494cd4703e91f3e1a6834f06a224b41034575806e077c25d836503ea1f3c339866f0d9a18b41bb8dcd09be15d4286866a881b0d341a78351081a25a4494892d80320a0c2408208925701540af807492530d3c1a88206881b25fc206896f13060ecc4ba8e05125213f44b34929876625d4107855d069e0d4410382091a76005c23f892d0db3112c1d5420f87660d9410781e50df21b4c6fc834f06a2081c1048d3b009a005c23f892912560ea41e08702841f37e41a78351096a12ec107805d125110360f28df9069a0d3c1a886d90442081c104895112aa258c4af804d002e11fc24084b506ca08ec4a584fd0766255c1d483c10e061b4c20686f88db31b6449acdf912e51b6636c895112be0ee44ac440d8aba) (q (ReplayFast.packedGroup 6 0x122271ec503075117ce0ea85f29c77185c04bc099012e073a71cc17119751c8e30b87931a6a1c8a71bc0630729383604c8e0c9c6b028c0e74e2f829238bc0114e33827604e406141a18342030a181c26b060538c631182df0371386616f8e2c9a8331842f84c2381b2030a3c9c505046906e61948125037115c600b80e51a9514ee0e88d408113010c044427d866e09f461145378b0a15c21b9c61302ae0dcc6cc836f19ca07a40f682ca86e714dc29d861306e6386467281e905951e463c987910921311626084ee8d3b1a746224e2f826605ca6f8c2e91be10d0e0ea832d0686382470f41b983a206e41ac4e2d824a0764196834303731af436086570cc206e2702ce05066135be13e8d6e9c570b1c1628153041506260c482369c5307240804e27839203fa244c4890a7d38960c1833704ea0c52711c505139906e60dc816081ab184406a4e21898213aa525c5391495387e30d85770b5d044608881408be718842bb8513065a17cc6a983589c3b060c3404e1b854217ea70cc1ed06e615bc24847678eca1d9c2484e13801a005c706c1a7018537fe1748d3e9beb00e40424df184f234fa5a9c1eb03d22d4a2d8c5910b61376619085c71bab15dc2f74d35813e08da2e4c5ef0b920662392c10b0e49344e69a8d129b8702cc19781251b85372e092819c9297252c2d74dc38a3206742e485f29b5309d464b4d9b82ae0b2a6c3c147084119de33b8d4a8d4b0d1c2ca86a506c5360e1f284208577050c15d4d1f8646347a6b5c3431aa6360a6afc4bb1ac11c1e02a870712b1356e2c982d90b61355606f8099013a297c03383d29917058c64585ae9a93055c1644d3d880a0df2696c03703e9143e25f850e8de31bc435d419f82f235ec6c1419d833a06cc0cf468784d61a1a694c6111c39345e14e8cba837306e40cc4a9b991e01a429e8a9a9a0b0c1c1584cff80ca0832671c41106f932a604c8ca8994714644824c8f80d2082a627c065194519de0708c4e89bf12f4100867709bd10b60e28c8f04c5019e033842d072d1bf62c981430df9332e64081ce996300346f846378c6e2c0a654c1a50175328e160820c9943144c44a4c9f8822353264ec00f1941326e44982df1105323e18480a31a9531461ac871f8e3e1af2627c09b04c531360e480fa8e0f1c1c0394c47835e0302622c5930b6130be02f8cee9847060c18a4c0b8a26211a5a9c0dd04c52d3e2df84f29697026c05f4b499abe04b25a3c1c501f521c6422851910e12d162ad810904e52d0e0848a3e966f15747094b31893232a2280c3690a01259624b896492bf12544af4997893a265a37dc5250df515d624c85748e830c943a04b0d83b634f23a2cd3b0e892c1e01981f4960712646874b01869a327a57fc2451bb12bf60eb8cfe94870ca469449bb805626ea2cec21b14850fbe2ce83ee95f710246e54af983aa356a399c3650e651bde0ef86f6957f00f46624ab981be32c2558c1c501fd2abe58a8ab308022c3a00ac013002a209a05ac369011e02d43134aad895216e44254aa98982130c30c42bb8b260aea551c09b012e31e254dc4c907292a666d18a8b844636a253cc20f0426249252fc0df039d293e0ec8160949714d42484a478aca163a522c0a508a60eaa520c09b047128fe2ad8270947b0c6c0d847258066323c0fa46e78dce1c9251cc4b1197d28b62588a2c925700a44954a2d807a03124f3c3ff0af9276601a83770d8e1a4c08482711b361fa24eacdc303e92746019812a939f12cc68b49cd813608da4e0c6410dad0f0e09f80c087170f0c1c544d789ae19aa100c4bd00a6086c10049bb893632724d7c36b07f61cca496c21f0de90e2e02b84bf071518d637486349087156c2bf46318c621b2a3d6c4a30fd11cfe208837a81ab0cfc2fd40d181a20354313471f8e5216c238ac12b0dcb34142bf46e39a2e03ea32ac55b02120ddc36386cf0d961a4c32a8e188dc30f8405781d30c3a0cb46a48d6a862f176c0c583168d47187c2e28d5485eb0bd465d469f80d234b2340c33919ed144666582728a1f015c10044d9898e292a1f6c23f13fd0e7e1398c6916890e76025837a86f308dc23f820a83e7142c1d5404b808a00fc0258049004a003c0068375095e0de4255800b073a0ffc0f98a37138a0ef451741f3801a003c012839d07fe2fbc1cf8ab107fe124c527822108ee13640f9866f0c5a11d41f6847112be2aa21f6c22109b207cc33686290ce618fc337862d0a1e2a6c1cb841f0dba042c1f6844507562a8c1d78aa88a1f258c55444d9821609041258a5f151608e417c83070a1e29e21cfc00d001e00941ce839f09b1143e2ae8e1b04e513661ff8bf0816b01b405a439f801a003c012839d07fe0ef45f3439d95c2272c23b847514760e741cf83bd15b90e7e5838abf15fa156411080d307560ea43368673088a0f0431486dd0c7e08ac57d8397083e2c041f680ef000a01ca1cec3b70a1d0af635282bc81a708846ff40ab89aa15e2005c47708ea0094007800d001602ac069839d148a28e45238559073e19b431486dd09b228fc1d78a4089b30eac1d4844507820f9c115841f072e28f21cfc2210de90e7623b849308ea0dac26c8b07157e15640ef8221073e2bec02a839d0c7219b403980b103e50e7625d86290cd608ac1ce83c107522bf21cfc2210ab20e5c20f86f50a1e) (ReplayFast.packedGroup 6 0x86458441378d3e09a429e84c8826304dc0988351158e073c0c08d508d1309940118ac700ba09a2306c1db06b5152e292854b0d120972294c46b069214a4306825c932f00cc0fa848d991a049a13fc48d091e09fc01140f79a5e03da02cc08300b2017c1eb46c3976e1b0c58d4063872e018c1ea471f8e3e0d72345c50707491a163088552825f0c7411386250a4a04bc12d81b503761a12097c68b19721aac35c83050366349a094c4a707fa042c6e74003825e000c0944929898a13ba45dc4c11251203e190880e91672154409831f10b1208e41188bb064e2362429c81110ba0c9c42948a5880227d2426c02f132d1e4e0d58e7085770b6415d46778bb635ba2c5c59f1be109f62ea827c87df168c6a4415189a2323a05ac15107dd009e01380b489130794703401598be184422f84631ae60054260858b0bf60ce422c848919ca1e4c0b4807d0cee185a3c9ce630c2d005662f879302d201f433b807b002a33dc22f8d7306be16343098ac11a6e1c5a33bce3b0ced1e4e62f845f1ae6364c3c98d931c8e38f430b4793807219da2c5c58b1cd91d165b2821116511c5e426871705ae0b7445244cb89962a6a38bc8b3059e234a361c21516b519de23180c28c2f2a7455083b9077a0ebc547458d8b1a185c1dc83bd14f5185e53f83bf1821163660e8c1707762a021b9c53d06e2334471e40d596de085459c401581aa317c2998adf1b22184c1b9858b00290dce1b980d5090716fc2ab408580220064042437398be18442fd817101aa14cc62f8adf06e500562c28587002a05c45b68cf105ed035662f817101a9062662d8b3518ba08fc53840d598be304c0c4853d01aa162c2c28483149503560c480d50c2217ec19c848981be11646aa8e4686e70cf4309871708be110a0c4cc5f02e2062462f858d0b0e110c6c885870b0a162c17b815706e62b7c72d442d807e338a0c4c42d0912311430885fb067a062462f8adf0f26147422c8ce51ce61b0c73a8c1f171608546998b66885b037430885fb18be185c33b816705d2073c3a2842c8cef317c30885fb0672037433b8d931a96317c02e8ac08cef184401c86770e8a0174174808499cb140c1d24aa195420ec41dd8c3695432a5c1d68aa099a3007c6724c138026006c0424bcf964a27d45e64b4d82c633ec1aa4adf80ba304a560ccd118252aee55d8b4d15812aee1fd8401157522065e78adf110139d65928be3042a2d8a731cc5f0c2e384e01c80851c26016a72dc2eb0c22184c5b682cb050a17ea70dc82907b620ba5b6cb6d05ed383e265820896172c2c72a484d90b221a4169884c9c13216443482df0fa1351e5018bb704362d6a681c4c1095a13ba62fce630205307e44483db1121306624d805519552db614582ca966b316c1208c5c9623277c5f647938c220a6470d41898c2214143c983391cb606224efca0d04422caa4d8c9b1048e09344ef4b0b9a063822578c85910820ca44094aef9a4e340c62f4aed843a084c5b74a17829205ca4face0f094e00dc6a349f195da2bc41fd8aee93d308744f749e3894a2fc24eecb0b13e227a44ee821913c527c64f8821f042227d24f8c9f1142d2c2e5858223042e08745884b0b96da2c2c10d8b3496db08841098b6c9827132c1054a3397e2100457149f1842a27c24edc02d1925275e4eb840107fa307a4ebcc1907fe304a4e9ca3313a6275c1fd89da946739d420083fd146539d651483ff14492d361fe8b4c9cc3084c7304e7396562c8c1d78b249ce30104721c40f1c8532d665a8a0b1ce2278265ace73196a2c22739c22104262d926d1cda315172a2c505821f13c12f3e44083ff08022f3a738c221042a27ba59ec5590afd2ade59e8ab707fe2d02737ca0d13c209044fc4e6d8b0e13c2735cb5b1406084c58d4e6993de27841088a029ccf037c0804e6597ca09045c44e63993e398c22c8cbd1adb35b472cce5d1cb1398e7148d750c2e297a5e0cbc317820eb45de4e57829a05ca694c86707b6217a521c6110bf634a42c2882693d70c7c72b46c390ce210428b86c28e2f0bdc1428d9a8d872164433885f10820f6c62f87170d86290c2318812936326cc12089b087db270c1f689ea9cc3014c655c02b195607d272fc0350802324a72dc28b0bf539462b78e508bf30aac2fc82b0971b2e3472d4b8b96522e2c1208bec9cbb0ebc1dc8bca970b2e0c1208b1e96432c841208b849cb32f4c1d68bde98ab39644108883064622e25c6cc55171a08f45954b819702091c5e34c578486315c5c64e5b97022f1c1208b1c9cb33964194831f10f9396640b831d1039395e0bb8e10918305e40bb88c084a3145c1284e3f9c62224264dcc9b0fbd355630b85350a7232dc6aa83d30186019c0088e3e8a6f184430985369cab18941ae4e5394de16b45394c5f8c4a152a56fcc5f15bd096611382589c1318942a44cf78c26161c2e0487f86520c7c43f41899152062467b4d5983b207543e44c1b876a306a02bc057040535066a08d589b2f38246cb4e51823a0fda727c13902e539362c982d318a1392e009801f0179392623084429c8f037c07f4e458c460d62241c36f0905390e089814089070dc424180df07a531463118c50995b00ac6564e4191a2240c16f87fc9c4312a471044c989920e42244c475091138fe0c68a5e8a7f188c3128902891311dc29f44838906)))) (q (q (ReplayFast.packedGroup 6 0x44401283f9079e16942c780fd0ae6182c30381bd036e18042348de70886162c45681f1119a0bbc66a831b0bde1cec330819b077a0eec4ce41f185a60d0a0b1c02507f2379c07e802507f20f3c2d281110b1e157c2b0848702c614c429b861882c7119c23489130a2626741dd83ad128632dc4d2411181fa0094233846908ee12bc2548c850222116c48a89130a2625c44ce8cb71261044601284a9190a03f42348111107620e42898984822300942548c8507f20f3c2d2816301fa11a40f8811111f611a44b883a30896114c1e4851311ed0f2601284af0a6e11ec1e485350292297a088c1f1004a12a464284af079e03f41fc846907a6245c40689710a6e260409283a308960f2429a842b01be04421e9c025095212bc2b98607037a06dc3008469092625c4225845308a20f4c70c812507aa10ac18d8327052e0c5445e43d38c0e06f40db860108d21fc4405832d0a260f4c2e44493804a15cc3058607037a06dc0df860108d2124c4058513135a136c3ea4493824a0f544a5831b059a3352215c02512920ef41dc89331b76251a1f3c18b0bb60c521e9c9ab07fa26721e7c0fd03e2116c01285730c0e06f40db860108d223e441584410b7a1fe42eb83d506360cb466a88cc879b0cb41ea41f187ce03f623381f101fa10d447f436f8952153a07ec0fd086e07c406f80250ae6182c23381b7037e18043fd87c30a72322c038886483e303f40e683f9004a0dbc54d845b086e10d422c858f092612c4254854f12e20fe40128de701c6037c1e5844b079226040f88902879314d44ce80bd12610dbe21a861301fa07241e7842f004a158c1e683f908b225c42c7416388fa123c2c740fd81fa0fe4012845b086e10d46f3836f07a623cc1e483d70856058c29bc91b077224721e4c3a306e20fe40128de70a620f2471085370b1e124c23e84b103e2112c49b8535029507c601285730c1606dc0df8601077226044c8899912a620bc3fe8905191e04944a58dc30dae0b840f84537879214c41b880250ae6182c0db81bf0c02123c2b18d99126e052c29a8981105e1ff4458812505b2252a29ac9ab133a0ff41dd89490082250a1eacd791a550f4e22c80fc871f0494630436f81fa116407e845b004a10d421b85730c0220c43ff89071b86224a0b1c4510c3103f61c783f9004a119c29b80fd07aa0f4c29a853106de10d42c2816311fd16162578a4d002612420b1c435086e009423388fd02c61fea07ec53707f200942338de701fa10941eb853111fa10dc21a87fb11fe058e29c816281fb00941fc85371bce15cc3058467036e06fc3008435086e23fc3fd80fd079214e44a58163024a23f4416854f08c61596254858e8a730b344c982df119e0a4466a416388ce23fc1fc80250ae6182c30381b7037e18044a585af024a1c9c416871108c6163c48084a9130217aa07ec467086e00943fd843511fe15cc30581b7037e18041eb8d990a6a14c445782d90b5e1cb432c8163196e258403580fc871f14e41c783d68a6f14dc30081bf036e119c303860b004a15942438573086e10d43fd88ff1326252c2d78121024a1c9c41687110b0a240465b8185147a17ba29bc0250ac6159423c83f90ae6182c30384670c020f5429888bb128223f421b84350a8e1fec47f89930b5e1c9c38885370bd624024c9c2cd05b2325c457498988f20dea4a0c47906f625024c0c3b90a8e26624b8c025095e23ce47989a5075a2672479c3af0772264a037c06f11e50d666b4835892c323f41f087c28baf11642eb494193420eb44cc45d788d223ea2e9c5d30bae124249fc049149924de30983c9085d24c61dd8942923f1094201844b0db2121c1f84025804a26141dc89708863011c06243e788ce11a447a4389808602ea012c73f004a0e2425583e7130a155c2a3846911ee10c46a646df803205021f3c4b307ce25841de893687cf11e41f3841106fa004401f804b123e250467a80d30cda18a46478425127d0f9e1de8984871300942558980804b00944b8410f8cea034a012c3bb19a2262423e847b08ee124c6718cdd07f633341f38025005a00d436f86d3191e0ee41d68949133e247449889a5071202746258023021e332a66ec47707720eb466e4ce38772250a668ccd11311103e2078d00947f042415c8a3e871311ac234804d00be0e244cf4ccd87f63332668ccd107f60ee41dd83ad19c5334624983bb07720eb46688ce3199b0ddc66683e699c711dc66ec943134a37b44d543e788ce11a42ac83e699a300dc4c084ad12c1332e65b83cb08a6073a647c46b08d237ba646c21f160d318616f894a98bf15741384c5d8dae18a433a87011376145c4ac4c5b8bd2127428d4c1f807a017404144d1869e166c30c41f3814e07ca034c06909a1307627484e70921305e009801f017d1346268839496df11fc23b84f096db12946e24b299996321a070c01701c2083464345678ad6159c30c430b86163612560c4c704192a866308304953b16fc6674a9b8ac2157c30c4a8183b6188c6cb835c94970cac1ad465d83b60c741ad459981ae33720ccc1990cba1aec1aa45978b32165c24843d985e613ca176c2ed1a6d01e60a285910c460d7435e86570dd21ca45278db107fe16ba03bc3a307b1000603c800100ed1d1625186f30ab61b92361c4ab1499132644182dd112506063618745043e) (ReplayFast.packedGroup 6 0x4c61b68130922b0db450b491386da290a488c36d1c5d243e1b68db2921b0db46da482786da35423d3c36d1aed1d0e1b687428ecf0db441345cb86da172a0a4c36d0291052e1b6814a80470db4011449186da12423a7c29d0ed5122e19e879c88fb123c23e848b090a1e2c3b3874983da07a417487e2848f1dac18d8265044e1e8c3a48337116a0ccc3b887a7048e1e923a6c241049a29423a4c76b0f460ce43d444898212156c24446a38e921d34270874e847f2d5c11f8a54848f075427082470d45242e0ec8b4c8a73187c29c44e1865a1382484c06b1531119e2b58466920329e44a648fb893632321e4c4171bcd053e0a783c891f300944bd472386da094c1328ac68dfb0d1c37e46a58a0a1c8a234c4690d49140630f8dd883c7078c28048f584423062479c49316122c6c10b89e091db399459248e183d6062246cc33b0f1d1e8658b8b550426020c4fc476b8f421daa46bc00b14e908f652b823d14911dd61f080b10a2e32ca398c7ab02ee1dd20d9c5c70c3e1cc40d98d56917b00944c547d783aa355a3d0c1e703d62e323c8c773015a1d6a3b5c48f08fa122c242879087db305c1f6475f8ebe01c43b5479984262812306cba505f62e221f6c1e703d60fb229cc3210c190dce23e848509dd09960f581e90f42098c13280c70a3a1f5c5a9848f03ce11f41b988d71c9622f422f81890f321dbc3ab879d015e074c1f08538917b004c23e8a4d0f422d4c132848f06e622f246bc47d0026118452688bd982e185a45ac18b116922a60f681eb067222a245dc2270a4a33cc2a445af8b26050c32b86a10e52058415d85af024236aa37bc4250d3d1b9e01a84a319b50c4618a83110a122732211c5b10dce108a2ecc69f099b133469b448d8dee00cc24645d586da17542ec8c1c916b07b40f585db063122be0ea81d30eb922b625183768e571afc1aa430b86160ab22bacb250aea2f32362c0ad044e295a249c49308f50fb64d883ec86e31b14322872a86db0db41b888ad17962f7c1dc8aa6915b0db44568bd3075a2f92456c36d06e239741d98bcc907700542a9453782f20ca429b41b383662a8241ccc77146920d65bf8b1b04822ee2416cb7f163608fc531482b864e2b2a411cbaf17660ecc5dc480d875a2eca405c213140120260568e10900f129c69648058b360b12401c2fb04e631a466f47fb83060c4225fc1df0062023c6ae41f783be128427d8dad03ed015e25f80568a9b183c2fd43df8c4203341ef852309b615323fcc2ef19a91fc61788cd487a314c41e843a388ea120427383a28fdf30cc6bf47e79a0a0ad2034c06918f11f561938d408f87159c1fb473f84ea0b2a266c4cd0b4637a2398c3210be11bc62848236888f1bc4223419f8166067a396c30b0c311b6e2b183f68d070cec66a400785f6001c1164421894e1a0a1cec39d06f90f1e2c8814507be148c06683c70db61082393c4370d3d1b5e0a68cfe8407156c101468b8636315c67446778e622cac1248a708cb321043dd80710fbd18762d18d9a8c17112c72844518a0e11441d5460188a21a2a005c00b077e2e8a025c20d0da2018463c400b80160ef46388aea80171044005801106f9002e4c4804b00d6377409083bd076e0efc054860b0c0e18041bd8de706fa002c601460b9312012c1db8601077a0dec2578c0707fe300a300cddd19ea109430085d717fe181e255873e8c0333d420f85d7092a2cbc5fe822118ba374a2f7c9510ce517ae314822a80970edc02545d788960fda025c37b1ae60df423b8a11001e012c36c8a1285db166c17640f783b60ca405680f68b930b446b2458b9b7606c22c2c48707ed1586240847909e1157e2b482828a7318744ca45378166384229ac5590216376a275c34702861992270c61f02f2384224fce0f0da21552119c233013f027c71a44938422084c501447b93d22d6a235c1d31a89119e22683f088a7275c4f8442b83b235c21eac10d18bd01e60ec807887630ec453d8a7f075a29f21d8c3d518220ec460743d58776306a1e9c49f0932128c62943cf88fe11dc27543cd8b360b1a1e4c27705850e8e4138550871f16e4690436f859e07f45ad4203897a0ae410c84e10e0231b43498203000a09c20f8c047198906fe0f1808d0c4d06f625289d5167906de08583ff01fb15641f5406982a203a4034402588d6009407e846711c504462628390804b03f42358469004a10d4470402588d603f422d882908ae116c22c8111086e0094235860b01fa379c1d1836f148e06dc4018809100e1fbc1a181f1059a325c3f341b7804a116422b8601037e06dc0de846b0c0e182c2b980fd08b6379c1d1836f0b1e0e3c46f83cd07aa0c6c33b8822871f242c488838f11b10e8e0128d1706c1044601284690c0206dc0de846b0c0e03f46f3883508860dbc2c781111b42235a1b7c47701fa25c4625836e8223243c4848573079a0cb44028441121a162c08882d311690dbe1b7893113390dbe1de83b91279058e6bd85ee822317bc6a98e4481fb0094209846901fa23ac21a80250826058c07e846711da11646f383e111de14c40884163804a104c21a843701fa00942b9860b036e06fc30087c10fee23c406f816305c221820b1cc8b00d60402088c36f0b1e14dc54d40fd822203f4233846908b223d2088c469022203f447d411181fa11a40b1845b1056)) (q (ReplayFast.packedGroup 6 0x13140334133826604ec391465d81ba073a320c2e91c9d17f619987f880cb019403081ce84e3113c36d401f880200cc25281f5025206f4336861b0dba108c00f4265880200cc45686cb0e1e1b1c34981090ab617f4132873904e118de1108420803f156400f461d95e6287c1118c2900aa17fc31c86410c7618a4384866f0e0623ec59d861d093225641ed8c2a8c3b206c61345ff80aa088c0af802900e90c3618681ce8bfb129c56245b7880210822cac7e307de0fd22c4c4a31a1d132e20086f319b222b2238c8ad0d9218b46738471192501a6265806902a10c26299834b197603741848b290aa10c266918cbb06c214cc1a5830901461cb411c8d0b0b6e2dba2c1c5391942224229cc517194513be30d8dd482c705dc2e3816286b3075418f835916f1124e20c8ddc83231a042c74107820e0644096448d80ba34c2245c48108f213ba23ec02b1ac111ee01589a687db156c15c8b4318fa2592180c4a30f9d0bd631b805684e700ac029821300e909b600e823884cb1294421424785ba22da114c039017e07fe00b808283df003461d41dd8b2a361a0d9c5890b06124207ac55b093a17a427e857f0e3219ec34980068177374c111883880ff057c29a401f82160ff41f4401b880a192a009c0f50eaa18743b581e7003e07a40f58013036601fc00d81dd06660cec3b4877301761e441778d6314a60844416401b8eaa006c0f381e903d6004c3d041dd8366187405881b3048e099411480f50bfa09b40f781dd03fd091e3aa826503da006c0f381e900262d6458c81fd1016197412341ff80fe06cc07a875504ca1dac0f3801f03d207ac00981ff017606a419b8ac30ed207f43a4824683ff29245298a3b04220a6c41641ef80fe06cc07a87550ed6079c00f81e903d6004c0f78337017629245298a7304220a7441641ef84ca07a43d587690e921e8c1b781fd0e9e2da20eec1090eaa09943b581e7003e07740f480130ab609cc34d81ef035e02ea0f7ca4914a607bc0ff866884db1dac3a58751116a0cdc351407f83661d5430e801b00260564038807f07d906ce07a861d0bfa1dac3ce878d0f2e0cdc199876f0f1e02bc27040f58eaa099430e85fd0ed6079c00f81e903d6004c17c80f5031e0d0405d86c5036601ac038876508fa0bbc0fe8493161106ce0f582650eaa187407a801f0026063c05d86c50ed617f417c8341003607a40d981fd13de01fc17782f516b60b5c3cd41b383d609943aa861d01ea007c009818f01761b143b585fd05f20d0400d81e703d211f43c5815905ce01fc73440f58eaa099430e801b03ce07a40f58013036603d4136822716aa2c5c4fc81fd042201fc5bf874905de1e92136c75f0edd03d63aa861d0366099406581db01ea02a407886470c921afc2ff8539091506ce13281e703d601ac03881b303fa084c688847c83671dac13281ed03ce07a40f58b5516b22c2423d82270e9e0a6c347847c81eb1dac2fe82f906a60d043aa826503da006c0f381e903d6004c07a8b5516b22c244f7822700fe056409c847d15860dbc136874f091a2da207ac75504ca006c0f381eb002607f407a8b1713c2089c03f815908f903d63aa826503fa18740ed85fd0ed60c6c0f6801b03d6004c10883550d8206cc03f89f91402089c18080f483671dac18d826503ce07ac0ac874908fa1ea41138b3503651a3e5b48ac304da123230ec61d0bfa1d8c3b5831b04ca079c00f81eb00261d5c113875b116a0cdc19987610ea602ec3ae85c5166a1f5a30ec7550036079c0f481eb00261a3a2fec5fd0eaa1dac132801b03ce07a40f5801311520cfc3b78773044e2d5458b81fd042618743b8465d8e9201fa2fec7550ed60c6c0f3801f03d2004c0c7833d115202ec45785fd02ee1cc43ad878d0f2219746b18a530c8e084439545fd8eaa099400d81e703d207ac00988a90bfa1d5c3ad82270d1f2d5458b8759042618763a4807f13f117f62ef876b067a22a42fe8649003e063c00980bb0eaa09940f381e9019602bc34740f584ca032c324834903da07a40fe821308fa1e2c07a861d004a36043ca468f949234e4529465d84ca032c00f818f002602ec3aa81e703d21e343c88d630e6e084c52945fd803e063c00980bb0eaa1dac18d826503ce07a436085fd0196122c6b180ad0eda294c3d5821106a9122e3b5831b09162bf41aa82cf08f917f636086b10ed60c6c13287570eba1d6c2fe8d4e8bff089c065868f0d82096c2ff865c8edb0994113876b06361a3c358825b0c0a353a245c76b09161e3a3afc8d90ed51d5600d80130eee1d5403f875f07d91d563bb82650ed607b40f381e903d605643a487790eaa1db419b81390ef6089c5668b1716aa2df408482b9132e2dfc252829d171d1d563a487790efe1e243bb87550ed609940f6801f03d207ac009818f015a02ec3be833305de1dec1138a5914a20ae452d477f8eee1d54132876b003e07ac00988a9067e1dec05d86c50ed91df60c785df0ed61df41a084e1116a1e023acc2650eaa07f43ac475f8ebe1dfa485c14312151d963b280710eed1e5e3c688b50f2d245e056856c814f029c28582368a47148c28b8aee89cb039c01144e39b1e03ea1f5c61f0a320cac6b541a182160faa04cc04101320682236c4c709dd0e8e272846d09c50db61b683a28ba70db42e9468986da1a222cbc36d0b2d) (q (ReplayFast.packedGroup 6 0x1f7232ec2b50ee60ac2320c1f307ce380a309cbc915ae10045de45cd965a100455a416782ce38222e2c02b135111f6110847c8b2f0ca448b407f87fe01fa291c3db0a45132e01a84ca820f00bc083455588021b9a29ac4010e890c26184896a8a5b05343204037806e369a1fbc44b081611dc1d5801d08f20fda294c1fb0ff1066616d8198897f0da425f44e787fe14d226fc3291011127e10d84de891b1dac4894483880e379216bcb5f04222c7a123c247114e0b5c46d40858e2e20d4042884083ff003c0ff44478c4e1b1c1bb43b1876229c46848a6a87630ec45e683b5877e2f921d8c3bd07762f4a1b7c36f17690e6e483880105be23521b7cbb907722eba08cc119039d0c26107821112990b4e409886b065a2162164c2d305910b860ea8e4d18a2164442742d390a60cb418f88568593205440788108297052c4de83b31385052e1df83b51455028e449888305a621e204cccef185e1cf202dc279100900563458841002a016c2ab8309014620b416484c70296395c1708099168d0b8636b82e08613155c02d82c9098e32040fd820f1aea0b820a5c5570296016c56086d1001a005c06d8d2301f6030c2e2884a85972c743cc8b5c8593155c02d82c91982040a164c05b1cce155c0a58b6f02061a3c6258e5903f1052e220801481af14cc70740a399823314626804702e5016e00a807d00f6016c06b814b091a2dbc5608d2301ba028c340414b80b61e742aa40d780b61e7469d801500fa01ec2a884e7091a2b0436b8d230cba134428480a280b7016c65d8cd70d16021400a81690e5a0b22042c87910ea0dbc441405b82e2005641d80150d16154c309852d0a5e14cc298805b020638a46258d13193e0b2444a82e70e7e0b2c441887d06422f0202dc5530a662b7c3098015069e021401c80f90e8e383402d4085982602146c985530a6214b407f890d007e0ea430b401582960054345888306c20c2419e84831b5e224c43c888910ea225443e85930c36035c0fe85c70a51052e6d280150d16220a00ac14b06a6005417b85570d160b3c5da8b6f1912116430383a5101a2eba00ac39b07621a2c167814b0b7e16d427484e712d6111c2e68c13002a165a1d8c78902971a2c167814b07620d4c17b8ca7093e155c223806b1086202a223c103198239aa1d8c14b0d160b3c1a9843b0fc10e6e653849e82971a2c1678353088e0c6c3b5839b05ee329c22d849f1c92120c347855716de0e941d880b7017233040d389790296073c07c8e6a8b8b11d423b80e119fe363411c439b8d160b3c230845b086a120c3ef81d90735120e7238ab90ef6399a223c68b088e0b3e16d82cf0fb5111e1a9844709060bdc5d64483888e120c5d6444788c2116c0d78e4701fe040c06c8d7307cb0e9c30b439b911a2254444888b111e187c1f285c50736111c1ae4843912a0cb440b483d98562a1c1df8c249073220c16d87de86af188c1ab483787720ef4542482d841e20b410b8211124120b610789270426253a412ccc71429202e441887912161f7a3e5c83f0f960b4441e47f9841e33f23f0c8950fbe220c40b8e2d111507de1b481f682cf059c3f682dd0ffd1f66435832b10b11f5e06b85288d47389c35147cf84ea37fa3d5c62313d51ea643987d910ba21b4437807985be01e23d2cb6b1666085460a47a38432087c58747a184222dea3cec53315bd1e6e0b881808f2f2c945b1821117691a2e3458556847f08fc58947959a662c223c8c3af153d1e2e24d802b0f151d3e10d874e8f1f11d4240858e8f170884383407f805201fa345c78b0d150b8632e8d1282cf0b8416d88d280b7016c0e781671be91e3665389cc8ef7017c6fa42358a1208d2352c24514b91a2e0818e27157e062433b8ca70d4a154a1b6c36d1b7215442e0852d03651a262578c6a849b24e44c1824d12990c361a78157061a325a2d1c68b170233a218ecb8517a509260ab85a30e7d061e3bd81728147028c11c8237030e14cc34442438486235419288b884870cac18e88c6847b35f411e824904862c5a33bc677163a29941268bc68f171a3c64485530a5a312c6b64789802a15523c0c4a113c5002e530800b17511dfe05182388efb03e43a4477b827624423bcc15f02511dce13a83408ecb03e401c890f016e1d9204bc09701851dc603282068edf10146ee45db8822119218cc49b132d04ce099867880c3018410642cb85920a14165427f829209fa05dc5ad01750a0614083190bb60fc23b6c04316951da66ca8cf48b4316842cf84908ecb05240e747638a0e18623b0c47714811d7e4e6875d88ee32fa3adc1c9026605ca3acc1cd02011b96372812c8c3b18746064757815a20820b2c165039d080e2d6849704051d5663f86168c3b187461647518eaa1d44410475586560ca44194753834e073a384c70906560ca441b470991ba0cbc4124399884a0e622e5c82f065223422cbc5970b95043e24d8959021e1c223a8c32f11a91d3e02984bd12b91d2e64e874982d2073a39cc89d0fc20b7c4514737812e02fa398cb2514d609245e1472d8c26154a395cb2117b11c0e2528b068df313dc37c42ed9a6e0bb426184f08d8b173c0c646bf888213ca2eac34d0baa1862351c0ff1562047c4864023830e008a34dc53118891a3e2ab8c6f1bbe040a340c34f029a073a12cc52504b10c5e18b8e508cd3) (ReplayFast.packedGroup 6 0xdec1be8475022106ee57483b315cd00c6018802b1369066e39e8da281db06ec076819a889305e422444e18f5e15d226dc55b02121b92229c73d02050f9603d873d02010f661a5834f0e3908b627e822c86e70ae470a427f80f61cf213dc017001e020e39e807b010509de0088019010508ce52489b5044229ba07dcc4d01f60374119422f845e1f7a128c0db09c507f63018e1e834b234441788fd09c224120c3c18717c506461d78b22830f2c9450488f517ad02e62148768816f15a42ee861880f702dc21e807b1ae625e203dc0b700f610f408180b906fa25e205bc07b027207f403d8187016e02e40c8876b0eca24520c8c18700f606943be807b030e07f40c880b7017200541b9891483fb064400a83d8830f06440c3843d1b7a0ec20c3c015032213cc1b985bf030d064603d819103fa03e43b2876b034a1d220fec191076210f46b9419180f604e40fe807b027214b417982ef020602e413b876b087a35340548159002a04046318d75121a1dc40c8827b05420a2c65a88410622219c42c884904a2215213dc18f1102047441683110eaa090e231824284ef01ec0d78102847b18442fd41fd9a8604020c8c861113e0e4c45581fd16c9052e0a5884283030d3c1a5871682372ed45f1821916c503fe47f84db11f9025e409883109b620ba03dc44100f501f6229888704221e2203dc52302d205c403e801509e632ec03d874701fe025c48680dd176e09dc05140ff83d2060203dc4370a4605b40b4817100fa01ec04b80f901fe206c1d840ff887a037443880df01b2073465d80ff0322238408d419184660d0411e411b921a037406c81c5087a09fc13d86a30562046c3ac819081ff11641f240978a4605c465d816900fa03fc04b834f10e50e4e1c988608303079c0c0877690e71c5c4b54871949a06243acc4771a69148e081852302021d6471482f310e1148e291810302021d6471488719a86010404b4523820605ac3ac85230086025a291c5231aea318c3ac801509e605bc4388cb5108121c633c87708a47217c177852290bf005427945238eb2040406f8d7518c600541748771196a2164578881310be148c433418781f6036c06c8c4d030d21be5828c9090bb0f4c42e8c41093a30fa42ec495092e310a3eccad5175e1f645cf48578086030a13bc277099d214e2d1874717a229bc1df8bec899f0b0c16384cf1a25213e1088b72905b1d1c4164631894618c2422c4b31b81148e0ea8522906f2f4c5f88ba909962b8a1ddc83707751a963528a9687770eec544408d9736023454b4843944e288c1db89b88aeb2f8c2ba8bd68f5f2f8c592821f17691e0e0ed8d2501e1001631f800500e9046e1fa811a8b8b12942e240f5848a03d22d7c61f1495098628282608a43004c00a87ae891f004c00a878284ff123c13f428185b216ba0ccc1d50331043e110810e8237046c140451f8a3e1484335481588122052130c2611a69167e240859f1c5518363068bc290330fe440c483b87fa2f3241cc5930286322a416cbd115c22fbc1808ba6872723bc26d88f0826f05c439e40e5826e039407483928d8b10045e642638e46098a1c6c0550976107c1c641a383461b1240cc2b3062e220240ac42507e920465928be304422822407c72318f120364688905065a20ba272c0e309c9068e0d181ce9017159c67c46df8fee218403887c08d8b003436f455f968228a41098b768a5327b45a8821b16290c5e18b8de0826308140a6813102e5141e2838c4a861f082429485d103f6083c10482070ee214a400b80190d8909b6284830f04da157a042c0850882016a3fcc0b11081021604285568ee71dcc1c747d986022eea246c48d0aa5021604284ad00b61fe465d87d88ff3163466080848b43168469b408580b6021409c880a810b02141d847d985da1c5a042c05b1a86321c5b789cd00b632ec6a18c870e5a34dc042405b8ff2016c1b6c015002632ec1b681668ea31f6442046e78ea21b9a02dc80d09d232ec00a80130aa61d9c02d87e4901b1fe44068cbb08860fbc38e47f98b1a0054060845b19121fe22cbc0cb0b2d2036230880b802a03041d848098ece154a402c01500260db23abc7570f7d177618785dc8fcb1f941b7463794122c945f186371799200605083aa8ff3163465e8822822300341cb406380c604423f0c83910811f7e60588448fbb116c65e45dd8a1217722c0c1ab018106ce0f585810365039e1eb80e71a611f6e5928a09043a2ed23d8caa9092102c605980b10f611f2e00a80c08097131c025479d8666099c6eb45b39c561b42276c4a909d9160628285090b65045608a82828af71f9c520446f8b0211bc2bd479994322bb459c406580ca34c2189c0dd1a6908be28b887080470c4c18a822f00450eee1dd8c268f2b234c26d88d08a9f153c6428e3c8f132aec55b47098e122264442832d10311cf63c4873d193e25e23c4ce130e791dee3ca8b668ee717dc5544763834a073a08cc0351a19045608a81188eab2b5c5de8bc909962e8230ac6150b811d1e420889309b622423a2c6d9090e175a281c3ab0a061d8a39fc44b07e51cf621683b085ab0b5405346e79086220a347cd890ea90f9e1f381f288a338f422886188aab1a3c5e88bef15c215545d342cf859e1f2a347c2190d172d645af8ac30aaa2da216acd8918fd0b3e167887705aa))))) (q (q (q (ReplayFast.packedGroup 6 0x12f415e40fd8dba156c0f2836b01fa371c22281f3151e13ec62d866b0a8a147c25e8468836f0a845f8881b05422f541dc8be682970a641508bc91036052c14c80a90775052e14c814b1512010c1bf8299029626344c7800b0ab602ac07a80290212309c2888365080206dc616849f0e66132c1808e5f0c361b1c0ae815b0d2617c45a241b78532052c6608a888297206c05581b70802052a0dbc00b015603d414c814b117a024624e855b0052094c2c48e5f0bca178436380910d91052e14c8bbc81eb0eb414c80f5026e206c50d82a101560a1c1df83b3136e28740218d1b031e0cc207ac3ad103602ac005813705320a8414f814b01ea28a41dc8a2e81eb206c24e85e9036e100429a80f5005e063c4d980430766346c4fe41b78bd2156c08489fb0f6203d417d878913a60e7c39a8a23089626e40c7825482970eb440d81370542052c51481b7077e27120dbc3ad050e030c3b68177002a38742c1414b875a206c005813701560a64150829f0ab612742f481b70e3215fc1fc840113a625bc35a814b0382030c65f876d04fa11dc18980b8836f0eb440d800b026e02ac34986dd168a0be406181b7137221341a38a24836f0efc1d989bd03e61ad422281b7137d0eb640d800b026e02ac14c82a1146e287c51383d313fe0eb4379864d0d261b745a282f90186052c0f986b5088a06dc51843d3854204dc51b80ab1036289c200800b0ab60a6450f82fb0a1a2d144e186990d26010c32987190de60c940c7832f0f12346c51543ad831e065c0bb89c2868f1ad40a54305806a100412941c182ee27ec3d887890e8a288a0bbc0431b3900be017819709b5030e3b08cbe80170a1c0618cc10015030e14381770186206c5fd40c3850e0a845d581770532206c5f985e917f20ebc5fb88d707ce02740218cbf172211dc1228cb70186117444a417781560a1c1508bab026e162436386dd08020f4c14c8177021604640e0818f0d66301407e844504aa0eb46004255808632f404e8e67017907065d58559080200d412985e9174105de1438177080630241dc8c0282ef0a1c1508bab015610040bb83b9174905de2ab8c0518b223ba068c4030e7e007448f409189960c040e88693168a05dc5a1855b02120794200803506ca034418284fd0cd6024427584b70df9024602780910c4d03462c98347028604240f2803506ca1ab435886ab0d421ca40e086ff13b2356c06884b70a8613e412a852a8be305dc2f886630faa1cec0df804f03811cd67028b448e5f1a4c5a244d78802135a359cbf5032e29da33dc10b10dd18c62ad8d148b0b065c53544eb89d61cbc6ad4511893a128c613445598622e4c3b28a8c830b2a440cb8c2482ff05fc22a8585030914360cb802f0212156c17d85110259142e07a8789186d135e25181090ab6385a198ca211436132c50742538c6222b20ddc19712d902ae055829f15c502ae0dd83bf0155078e2a08b4e81570a7c0558a3a8377206c14f8ad88157273c660850b00860a8414f8ae50f8617a4129849d050e1cd40dd81e50ab602ac04d876d197e030c00a8477031e290417c8e1d0662211c3cf889b0d66143426b40ab8ab617a424e867b15ea2b3c63982fb000e078c38587190156316a33dc3b315b5001e33d86930ab6001a285c50b0eba37b23a2c0431a35142e143829907ce1d142858ddd05420a7c57287c30fbe220407a47df9bba2b3c1dc8ad08e8b0a7c1438ad28a170a1c14c83e707f21f0c150829f15ca1d1456943e78a160f9c52047c385320a7c56b4253853e0a641298ad6893f15fc683873284a70a8414f8ae5049e1f0c51d875f0086330465f8ae108ea094c09b89ca84a7094c04d8945093a145c24f8ac304be313c3a980c28f870a6414f8ad7048a2b323d8ca1b048a27ea07fc0ff10c91d1607a8acc881700fc02e43f787ee102c526800f00221d123d1c73508220e741bd83f715551cd639a8bdd0766327c5e847919b2208ba002c0330e06373c00286728e2b04242ad87148f1304242ad8802817302e43a947358e6a0ef43c847358e6a2a922d4c5a91a2502061b5808080ef038c03b476b86ea35b2031c4c500c509b6308826c80471dac011477d87c20f74472469d9c4a22e211bc09f046d0aee34e82ba88a701ec2294779909e2cfa3bbc2b10fce378202ec05d01051d0602a8dfd1ba51cd61db8c4880c3072416380608e2736a434f82c48103079404046e58dca02122f6c475041506ae0d580410186030400e807b082a05022cec21b18ea16722e3ce210952158c3b345a981ba0f922a4cc3d18860ffc57b43458f461e92192c4a30afd00963a080250a2a188429283250b8e0d142d488ba868b171c31083450e261cd42a485ad0bd91da613c859e87770eec41e47658bd217d23acc55913cd1c7e31182dd0e3d066e0cd84c711e51626200858888db12b42364755843a1de22bec04512a9108e2ac810b0ca21c3c59e812b0afa186c0af84228e9713cc425808483eb1294015821d03e90f1e51a89590456374c1e3840c8e93017401c80828e8f005432c46e5957e155a35ac44b03e51a8e2568a9c814b02943a5467f807232a46764575895216e420985750ac917d657f82fb0cfe1ad419845dd8a0600743e145758bea2a6c3d840f183b603c22b4c6850bf514b600a884b010e0212291c16d0e79138e255884a8223) (ReplayFast.packedGroup 6 0x261c145896900661bd4337862d09ba19b4636810912f212bc0e6834b070236ec2de89250dc624e402982010f0e216c3db81bf19a502064a680f5128a00cc4bc820f010225fc25e80cf12fa378c4b4855b193e260c12681f707ee25d2067c20f129a02044bf821501ea251401986f50ce6194c33686dd12f215641ff81bd034232542ef8445031e176a040c94d01ea25142528033017225ac10784d301fa268c38189250cda19c463686dd0e1e02044b48de312fa156408583ff037a1d641f48dcf0c36108c15d80568103253407a894501fa1c0c338870f0ce6194c33686dd0d2631b410780b912d6268c492805309a6129401989190212156c5a1811912fa0ffc0de80810342371c64a87591b9e186c0bd842303a213ac067850e8233083c05c896b13462494029894d01ea251407e87030cda25e425584a500660d341a8840518ce293449c824d001a12fc6e4897512e6380c1b381bf12cd03f64bc8ddf120103d66388978817302e44bf80f512f2206c05c897f01fa261c4bc82cd0d2225142d2820f129a0c2425287030cda19c4349870f0eb225f46f18a3f12d103f605c897f0b72060207ac0f5059a25e40e58ddf02e60f6207ac69112f102e61668979041e072c1a681c70696134c10c80f512d202e407e829112da162c164858707b20e040b940fd89a603d44b480b9128a378c4be8979130e125c2d687590e4219d447d881b129902e6166834f069606ac1498297049a02e207ac97901ea107410782b90432134c166834f130e18542d6885081eb083c15c826b059a25e44a280f501fa261c1f683f91bba0ac207ac945041e086416680f481fb0e044bc40f583960d3c49281730f99030e40b81bb128902e630a80a2815710041f64095898e16ca046c1e90ece14cc2cf80d6805f10944ab400b8b5a088c51a400982be1eb2003c81b0012001c5e94009836e052c05580f50052002c20084a30ca9001e00481e3036e052c005802f048a13f400381c0805f02ac00580f5036e12740a585e90012156c014881b005e100419285350e2a1c640ac8693168a0c8c2df874709e500be017800919820a6414386a30c2e1a3c320402f92de02ac005814b036e17a424e82990542023452e884d076e00bc5cb8b9507f2112c04a8465047a15342ee409585320a7c0bf81b0811b3304004c00b036e156c0a580ab01ea00a40468095093a17a407e8119060a002405c84db031e05dc5c140098bd212742ad824505f613f45a280070d2a1c2c38c867d0a3615e411684d50012122205cc0b901fa02ac0db800b0ab6052c04a85e9060a2e0a05cc0ab036e0ffc1fc80fd01ea002c2ad814b012a17a408c830512de023414c828702ee1db40618cbf002a060c70e827d062211d411780dd04361d4c05c8c4f16e1046608c814b036e02542f4800b0ab60c14055411997a203f64e7808c812b0234021837f011a010c0db800b01560a8442e809501fa022c08c8b450d32194c6e686f28233002c0db855b029602ac1828327099503f60db80ab0802052c07a8029001604240f280ef01fa014c08c869316862d1415b82fb025a0be4061412d973a30cc5ab41198d8e162207ec36502120794313862f0c9a1c6434b84d681df0d9402a8446812b0a8442e808d001606dc2ad81e501560a7c61f8119168a1a6434b80ef0a92025407e809d01a21b6461884f709760d9c23940fd815603d4014800b0212079461b83690c66014c02a8b750dee30c204ac29f054215240db80ab07f2002c08c8b450d321b5407a80090116215c0d38095186212ec115848909ee0e846f68c36812b0a6414380d1084a30dc2338095062a03f2077c0ab036e002c0468119168a1a4c150885d029603bc07a41198296002c17c82fb01fb030c5cd40ef8086156c01481090c9a1c64096857f031e0cbc0bb8b9b1a36142a046c00b036e156c0a580ab01ea00a408481e50542206c42e80fd030a065c08c8c3f011a14340968b9b0c9a18a40778c3106ce015425d822b169219ac1e083a118fe30da077c0ab0296065c07a802900160424096864f0c7606dc31882b7186630e45ba80ef00a6086c039408d81fa02ac00580f5029606dc40d82a110ba046414f8549011a30c40688616811b21740c281190a9202341ff8c3f133a266c0cb8029021207941b380550e8218cc315862f0d321b4c3288b43168a08ac0938c3903ba051c17e83c502ba18d2046c08d011e1ad461b4119830a065c0848401023106162ad802902122a5c200811906ee0c140ca86c70bce198c39740fd829606dc2f482a11036217400580ab01fa06140cb824f005e17d41db8535117e2e6435a8c34830b17a42ad8305152903f60a581b70bd20a8440d885d0016156c07a80ab053203f412a830514ba1a9417d84fd000e1cd43858c5b0a8e061212ac5e9005204240cb824f109a00bc2fa853507f22e5c12a83b7172909562ad81e50896034422a8255083e1cfc1f8801d090e0eaa12ac4bb06ce1d046e9808b0da61be41d540d1884a034207ec14b036e17a400580ab01fa065c127873505f233ac129c81b0c2d07063858c5a81fb052c0db82a11036217400580ab01ea0b3407e840114cd03f62f4855b005204240f284db0e2a15fc24f815b0e321c6c49e893b0d261c345a18b4505fe0c8c07e8a930d6a2a3c1b484fb18b619ac2a2851f0972)) (q (ReplayFast.packedGroup 6 0x264080411183220444208839d17d104462128405022106460c8841106f60df423a800d072e10941ce8be0832310446a6837b06fa0e7423a800d072e10941de8a6c82a71d6c1344149887e10e467a413f8e9a08fa09ac40b0111038634380e681af206c3a540b79a861a44042408d97e216b45f6404b859a0db402582cd1976059a025c73d059a181c04284c7002a004c2da804b09d20b3439e8607010a0054009808d0d0a1342046c76704f20232025c20901ae012c07080fd0baa361204fc73d059a181c04280b7109612b45b784c7049a367c09f8135027a1d0c64d84430352055c186809e816f1cf41668607010a131c05b820901ae012c070819103e203f40d0830a816f04f439e82cd0c0e0214263813509d2005400984630b3607c42dc81530a66203c0a485d3016e06b41564153859a1cf43038085027a131c09a8743027e082c0a981a2849b0b34341871c848b05146c142419cce386a06ac0d5184108f610c8b14800b125c110800484772f8c1118a08834f2ed45048add179a1d545f04155872a38dc0aa81a6830b05242e98184846f2fc41208b8e845f005423180c0845b005411441b185362f0a0c6c413155a04dc1c080150b7212a4291838f0ac214b40ff827700ce14bc261809b05da06c45808283055601bc01e818d02e5086e5f08add1ace20ec5e74215802a004c3b3409191f20242107c8f909e9083647c8666840323e433241f791f21bfa0d4c18903522e320f5cbb515ba01945048bd71ba22704495409f813e08e20f1c0071649037e06f83e483c314cc2cf8e0f010906062038956812b06041a0406180c231e404a41a7834e32c2017c407005d073e0ac873c836712a42dc8cce82d305a42784177882a05dc0d9840f084e11340a440a5807a0172050c0a1014902fe291874a80df116c220843d08c601bc1e48dfb1ada32dc1d8406f886e10f403783f307e2004400e848706fa0eac6b6406f839e04e421e846300f601bc2c18ae317d20ffc05f406f97d62fc41ce888100dd073e2ab8da108b604e421b8441087a118c03d84d30c0e019c2b083f11102218447887c111d6232c2c881db0e3d07362d6823b1259014e08180530201072e44b8e4d1109071e40b81d503a61ee20e0c0d3005617ba08ac7a5068a1de2019c0330229029601980a4813f00cc04f41bf806615d20ddc0330cfd03ee01980fa816f00cc05b41b780661cda0d9c0331015068e01981a2836300cc3b941a780661d4a0d0c03304d9064601981b2830b00cc281418180661d8a0bfc03308a10596019816482f700cc3b841778066159a0b9c03319d905a60198aa8829700cc6644149806618620a3c033039d02fe03787c111de0f845f2409b8066173c55440678ac21592022c441013601146fd8238808b01ec04d80bf007201140f781eb0182209c72b878f028e1db4106808513ba08bc0b9833700ce33543a8861c828f16e42b2848704fa2902056c891015a20ba096c1d90b91047e506815f15c504663ca885881fb00cc64140f980661e9a044c0f90e7a1e6c07e80f90e7a35fc01e807b002607fc13b808302921c8c131808918fe094a07ec0f9108a03e439e8441006603f408f811901f21cf401e80c508ee05a406c855700f61cdc4294119854a0a3408c411f945a03e208cc0f90e7a05642aa87d881131d7c0448d8d0ae103f609b80f9996a03f407c8223042e2d9207eccb513de282c10c80f9800e351a07ac4030bad039e1598007055d03762988d8901cd036e057881281b300cc11b40638a62018c1e840cf897a167204cc2990132079c021890d038a0724146811f0ede014c03d80cf19760b3c1b740cf851a03740e484ce8133079c021890d026a308a032cbe309762f5a029c05300ca037402180db0bda0312032c053000e079c021890d029e0194259807b19761f92032ccbf00a7037406c801500ca098418986f100a600cc067405380ca03740538e7300e6037407c8065014e014c5068a09075e281a039c4a109362fb2029c065062611fc04c80f500e6014c2d48b6680e701cc04c40f581d603f407a8e6116c503f601580eb0a8e1d3c06e80a701ea0ebc5b040f5862611fc2d4409981b2037407c80db00ca03d4189847f0132014c2d48b6481eb0de465a409981d632aa039c0eb044232aa032c0f901be037407588ed1cde01945c580990b52054423f872b00aa03d401582210f1601cc2a386390c52256c6258bde81eb02642d4847f11da037c06c8b2b075e0ea4591409981f239bc476806517162e3400a80eb196a1dec0f084bd01322cac58b83b90a8e12544af84fd063a1e14247874f0e020114335890d00522ad4147811316321574593409981d6126c7304065806603e473788ed01be037406c81c5002a03ac032877b00a6026439580f501fa00ac10980730c7218a41c58b8704822f7a07ec191165503d60198507075238f4067cc83079d030e49f847915f502e62158a4e810312940024033817225ac003820f129a00cc10a80fd12fd00ce040898712f20e044a68033018625fc24d85a5017225ac107834f0696249417b815908f5030e05c896b0102261c4bc857d053a093449c8081130e03d44bc81c70b16030a019c0f5017225ac040898712f20d340e3834b006616ec14e896d0b161fca019c20f12fe12f44a6849b01ea251405c896b0102) (q (ReplayFast.packedGroup 6 0x245f38417003e12c40778be30b721d2c003801f806a2824013800917ce106c56e8029082e0fe400f8be31022022a00fc02700122f9c20d8417003e2b72004c027006a282401e8057164a07d45da800908322b74381881103f216fc271400980ae15cc01383f9006a105456e80090c6d015e2b9802707f200d440d80ef00ba2f8a01ec6730d9a15cc013803d00ae0176004841515b9015e2088026807b009c1fc803514122f8c39984111799009e5f080351412009c5f38559007a2c9401584a500ae2b7408583ff1506015c56e803d164a009c5f38035141207d43818bb5102207e42df84e30011015e01a8a09007a2c9402b8be301a6015c5f1802717ce2f8401a8a090ce61b3463889af1799015e01a8a09007a2c94015802717ce2f843488bcd07f6015c5d2810d00ba2d8c0fc85c51c2a19b415c86dd176a371c2df893480bb00d45f0802717ce00f4348807502de017464085bf098e2d3c42f84430e5a32240aa842e80eb2f341fd805180a22c9202ec6910761015e5f0802717ce1a445e683fb007a1a445e68b25006a0a24028c7db084100f60138be717c200d401e8add00a22f341fd80ef03e22f8a028c03d09262b7201ec027007a3774004403d804e2f9c5f083ff006a2f8c6ee80ee804f2f8401e8027055201fc56e4027804e2ed45f08035164a1f6c0288add00ae1a445e68297174a201c336869307aa0ae45568b6280af017c20e8bcc80a300d45048b250056009c3ed8bb50242057c0d3864b17c623ec339863f081a04445eb4027807a2f8401a8a0905462b7401483fd02162f34257864b053a0e0c1458be314d6001c03a8731174a2c9440889bb03ca0c6424d866d0ce62cdc32182f90c1a009c5ed8c7f1c0604446c4403d806a00f4028800703f22ab44084051807a2f8401a8a09176a1f6c11d82a90b72192c56e8bcd02be0a541548add176a2e942ae8df9054e0adc66a8246807b00f456e841d179a10841548b24807f2f3401a8be301de017a01ecbe1021600d45048029007a2ed40af812b0c9e194431d8671007e2f8c59880d3179a3774592403f806a06cc0288a08807b2f8401e8bcd007e192c5f1403f807a2f346ee8b2509361c946dd8074807b10840f14035826e00d46ef803507022f9c01e8b25094a148c56e8bb5007e2f8c47d85ad0ce21c3c3ac8d3d17c100f64228035976a148c56e8bcd00ae017c5f1803d01b62e9401a8be7015601745b140358a462b7402b8bcd00be00f439e807b006a0fe41fe8be104ee09c40b94035979a2f8c01a808b183e046a06dc52315ba015c5e6805f01b60a545f340db979a148c56e805717c6017c01e80350802022c02e811a80bf0dd402f83b0816302c406d8cac80bf0dd40d587af00be2b72068c0d10ed503be5e68a0909a600b40038bb50476022a04ec42502260fcc2278815174a2f9c5da820316c60e64272816508b60502045cbcd01162b7424c8421164a001c5da809d17ce0a545d281090fd22cc40ac873d141102762d6847081172f3424c837708421b2c592870f05260aa45d28be70ab6001c4b28bb481070a145d2407f87fa37745e6407594d6065c14e8bc2803f015c00485b909522f3403f8be080132f345f083fd0216015c50484d3006a04845f384a30ab200240038b2503be01d423b8be5003e2f5c5e7842113b6086c0778e65042609945e1808b04720c1c5d2401f97ce001c59282cd0ab22f341fe80571412134c1c2801f042607e466189db04ca2e9200fcbe7164a15645e683fd006a007c0de851916d901d65f38be100ae28245e684a300ea0024003807f964a0ff4210884b03f100265e68be107fa042c5048009176901d62d285bf00fe2ed202bcbcd006a015c5f0807517ce128c04185a5039e139a041c05717c201d45f38bcd07fa09fc01a8b6f0e7a07fc0ac867b088a0eac114861680af015c03ac5b9031a13ca02bcabf026e015c3cb87490761015e5928bcd026e2ed46f98bd70242201c03a866d098e31b45b181a900ae2e9415b8de1056a0cdc0d04075964a2f3440386730ca60e3c5f3840100ea2f8439e815913a204140848ba50ade03d43b54075839e04a202fcb25179a201c339808300be01d2041cbe3176a18fc59281211412069c0af85ff04e62f5c37b8b6280eb2c945e688070ce21c3c03a8be70cda18a404183f907fa2f846f5856317ae01946b683b11246112c04e841f074e0f041c3408388422f3203acbe3176a2f3459284a70b5a1d6420084e117c237ac31b405f97c62ed45928bcd100e19c438784a7006a12d402f8be70b5a0734200846f0a262f9202fcb25179a01d402f873d010605640088129005e2f8203acbe3164a2f3440386730d9a048427085a516060fe41fe878f17c217e43058d6c80a310345eb400197c628240af8ba5059a04240908bcd16620c041fe83f917ce2f842b18001056e01440f5841f12461daa028c399084a37dc4918c7a80032e940848bcd1662057c1808be707fa2f841538bc3005225dc02781270c9a193c349863b04de24ac000860d17ae03ac068876d0c2d013e0af8029021206540c98197009e18e431e86930d4e09bc17287ab05c5013e03a8001009e014410641a985722f34403866d18da1a4c02b83d517ae37cc5f041a3948a051a0d0c3b11a3a35b20c2c5b5030906461de87a2820323241ee87be8133) (ReplayFast.packedGroup 6 0x206c00a85811472010407380070c2214cc71187cb1b16010c0db81ef039232fc23c85ed006602140a6873c80830054623403f895a001c06b403d846e2cb201bc4ad103d00d613a8712805b074c076402b83d204c2013c27f0375008613a82c28037006c01084010229006e06a801b043e08f2010cad50042087c10c8ab280432af41088ac8803f394c531401d9bd21a7c042401b8f422d4200cc0c114e1004619e87f080171414284814a80130b0412f8146800b001c178827f10be001465a82e71b3e099c1288206800b21041b080050f3a01ec39e80050cee0ccc07d400584fe005417884f3000a00243bd87911cde03ac59580731cc1002600a84f3171639bc07580090a2e2cac03488f50e55002600a8866800b005417884f3171609fc73789df0442145c58b8267171a160c4508335044e230a001c52501963194322825a80030024000801b179a000c00483f9000200140088be708022b740058041076a29aa005c003179a00241fc8001000a00445f3840115ba002c00c85bf087205dc5da8e430f26027c0d686831a061cc43f0401980062f3400483f9000200142b085d70ed500462dc838f00ea019a002c009001610a400183f900020014008810500420064089811d016a2b7400f8b6f0d862f342008be70b8e06fa005c00900060fe400083f500160044082801d0032045c089801f09e62dbc221806f002a192c05e86d90c2d007e01a8a0915ba00a45d280010b7216fc1e68be7003e2ed45608b250fb60dcc5b1400b80060fe400483f5000200d467a856b0ac2122c07e85bf00360782002c4c5084a37241c8801919ea11e42b585610d3603f2000c003000a2b74000800b17ce10040888bcc8017002401780110d1203445e64001800a2f8c00180351412002c00f82a10002088c5da401f95ba000c5f380270d8900060018005001600d45048be317ae2b7401483f9001225dc15084b1176a07ac0af85ff083e18f40c083f50ca204145d28127054e2f0c0cb8a6b009e0e0c15c800116c5002e56e8be3164a126c0ef8035102228245eb805506ce00a400483e312ee034c0c381c10cda19cc33781d70246056c314863f0c5a189c1e380c90126023c106400597c6000c1fc8009006a28240028b25102200ac0058bb500be2f3402480c317ae00fc2d68d5e80172f8c0028b25093600d44088a0902de002c0208a6b02061f443da806d027a02c2005c2a317ce05bc5f18005164a126c01a88110012044c00183f9141225dc14d828902822f0c5d2846301a6156c338870f0016109400f85790bd2179c2f180d30cde18b423e83a3096e12e4107401f87f216942bb83610f51002e01a8a0917c62c94069866f0c5a19cc31f866d0c52126c01581df102200241f1897717ae01940c38367146a08ac4ac866b078e169c2d5852709f613fc1074005800e2f8c1548be7092e000c1fc8009006a28245da800b17ae001405d805d1749002e02381e717c60fe404e8008800b0aa45f3855b17c616b401a849714122f5c00587050e1e15e4152802d1785000e004801f000a1dbc0018add003e00140248be3006a2c944088037176a00f401fc68917cd00f624d8009006a28240fa85ad0ce219bc387862d1b7e002c5d2881517ad00de0018add003e001402480090812044c151816f05362f9c0a08bc308c621b4016c5e917c900165f180350009007e0018add006a28243488bcd005a007c01e85a50b722f9c2518037007e0a4c365892f174900f600f800315ba1a4401b84ad017d00de5e6803500a1007e0018add0d222f34151829f17ce2c9401b86cf0cea00d45048bcd005a2f9465281b0800700d4504800302be2ed400380351412000c0af8bb5003e16fc0048b25007a2f3421081f900ae2f9c01a8b2513ea28245f28d67178602440414057898e07a42b184ed0952202201ec159080a319c08186de803f00d4504800302be2ed40ae815b00120f8c4bb8be3000e2c9402b801f0ca22f5c03280d3030e11f433686291ba608ac6d880cd0dd61bb43238201020e03ca00fc01f174a00242128be3006a2824001815f176a0564592805709361c3c31b8405088616942de8dbf17cd007e004842517c600d41fa8405000b03bc31b4003806a282401e8b2500062f9c00f800517c5007e0458009006a2824014801f0ca200f40958109174a041403f83f5013610dc3e9409b8ade07b40fc87db098e0afc142849105061b441188316811700d45048029003e194401e8003025604245d28be7164a00d4504800517c612ac5f28bcd114a108412587db050a2f0a001c03d164a007c3288035141200a4095800302122e9414587db08420a445e68bc31b76161201ec01f0ca200d45048029007a0a540958109174900f60048035004e03bc5f184ad007a00d4504802917ce009c01f86c70c5203bc5f184ad179a00245eb8301174a01fc1fa87f7083e10e4657884b16c501fe201800880bb107c1fa401f803e015e3658671001200d45048b2500ae2f9c203856300ba12bc0698be30b7225542c78011071e01d604d86da80bb00dc5e64057964a1b2c3388035141200a4381881103f21f6c2df84e3007d007e3658035141200a4004801f17ce1dbc01fc8ad179900f637b86a3010a24a2013c76f0011007e25882a1006a007c01f85b90e95007e00484071bb9002601a802707f2)))) (q (q (ReplayFast.packedGroup 6 0x219a012cd890e4e35fa011c53f06a6008c074802502ea362434087ee804b01ec3e284df1121008e48188d109e614fc0128023087a23ba012c8a111a2075416e8e010d7232e403d87c5019602240fd825d0a3a16644728151031e0094057807b01121f1445080cb11a206943c18a63061e01ac2c08e56804b1f140c78077015e1e0c53183891211008e03d87c51142032c27981d312060b3417788d11c0214fc04486bd0d821ae40fd87290d6e32e421b825d11ee182430285b108920d0c07f8459120900662ef835311220cbc00c87c500f600143fe843b0b060744010819e8033063c2ef80eb015a160c00c40218042186c65d88d2804332ec46a401f80de188c1a988130042183c2e180230b9e174443288551166007c35c86a9060637fa011c81306a621ac1698af91aa613ba010c5a506a6000c037881303b601ec70086c1086e19844318a810ae615dc43585fb067221043fc8d1f10a9007e0ea831f06b5000e031816700f6007400d8003031e007c469889d11a21efc31085250196019c3ba401f8006063c0b3807b003a006c016853f008e0b74011400380061c5c0b3814d003e01ec01b8035003a006c166803d004a00b429f806f105e1ecc40e827500420aac0fd83390df6145441940258d3a2082001c71702ce053400f801d003600ec01e800311a62344410802508c62352001c01d02ce006c03d8717029a007c01d803d044e00b433c806f00d620bc3d981db000500f644e88a305ba212201dc07b00361c5c166803b113a1ef4016853f00ea03da01dc07b003600ec46887c5005a14fc2cb403b80f600ec3df83e108d500ee016846b00d100d600e8717059a183c2e18611007a1ce464d803b1b5209d42e88035058e0b141cd81c903f6019428a805d11a61ffc01681d90656017a032c01b1c81017630d851500ba00b4195854b036a017a02ec8cd0b221f5c1eb88c880771ce41a48c9b0b86006c38b82cd0076017403e806505be149431088b9044e00941cd85cf119e05f435786ab0d1a07dc12c859103f60fbc466403d8c1e007400d8717059a01ec0a68d37003e07ec01e887511221eec4418525005a01d41b8403d803a183c38b87cf046a053403d8037059a34fc01e8291171900f600d801d0b86183c38b87cf00fa01ec0a68037046a00f42d684f3171501f64698903114604bc462403b8fda1ff409787ea806f059c00f8717059a018c01d803700ba1f3c13a80210c1e02940e1831480770b3438b801f051a0b0c0528e56806f0b3438b801b002600dc00e801f178a00ec0528e4f140a088c011403b856e0b343f18b5d052a2f2401d84970b5a033c502403796de00dc25685a080770adc55f80a5099a00ea02ec24318a900ee044842d178a2efc5ae8bbd15ae184c17a401f859a1c5c00d803b05260aa4161846d00ba16040b3813900c60b3403e88d30eae007a03ec02d0001011e3e388a30b2e20c201dc167003a006c03d8139059a13cc0118da300760222011c8690f6a21643fc8af11092188c0168b0c803b006c38b82cd02ce13cc0ac807b029a007472781330cf210dc0b28063035603940118047151621a43da88590ff2204c31180f714de29a40e08a48804704ec14982a5086237fc3f184770b46183c10280230efd011e0b3807b003600b43df83e111a100760b3806b008e01bc0b3807b0036007446988590f7e2344464806707bd00760b3807b003600b4034853f003a03dc031404782ce1c5c16680e90a7a10dc2ec83d6803b204c16e88308037155c16685410a42011c2568475095612a4000802d10b2059c00a8717087a10dc465801d020214c41eb80dd038a038c05b814f01f2006a031c4c9108100b60b3806f00f6018c38b82cd00d201f416e886b10260b4c57c86c10cc21924057802d033a03c4090807480fb241c03788310dc20f744818c8911cd018e38b846302ce01ec0a6843708b201a403e83e107ba240c4738c8500c62dbc40081a280fb188c16e881310ca14dc42040698f6a0b743e3406783a6076c410405b85a20d8a013c1430a75006e00d82110b9a0b5a00dc01b00fa0fe4557805b010a00540438595056a020c3bb80a3004e04fa02dc05b08720fd4345401b8036026c04f8067013a01a410889f308022722034c06913c9027604f809d0abd027e10e8217155d0276034821113ed026e00d807d013e122c56a809d0136021c13b8148813f13cc00d409d95aa09fc04dc82508021e62049c0071771024644488290372237a047c1fd09dd022e4ac87070e020f742f54083856a0ac41998de080c31cb4030407f871e130424285b916de12040df407580d6395a036c84b0da21da410a84d080c7018c642406784fe1afc043400b800e002c0338001026e01d400a8659141a03041de89b480cf019c036856880cf001c00580751b4200540e3881702d6329c2df8b6f01b205bc09b8007059a134c17486d100ce10cc37382cb10d20b2c170883e80cf134c033860710321c240e5887a80eb16fc5b7845b0c0e32241d28d6c80172e3433b878d171a002c5b7406d80da123425485bb0bee05a2036c5bb0ac216ec209856480d3271c20089ec80cb240c16f88d080bf1494577405d80f6059a02bc2d9107101460528088809f11fc36b40498892180c122404796de212c38b85a102cd010664f8084806700cc66085508067) (ReplayFast.packedGroup 6 0x165e983b10ed6010c68d846100de1fda001c0030c0e155a001c0050006185a002cc89000a000400983dd1111001600a8005001e005c0628cc508ea09ec003881b00160212002c015000a001c00c881b000638f41d4847f0dca00342d180070049003623f8477018a003440d80070dca002e685820a800b0054003800b0a62005440d80850aae001400f4019994e029a00ac5570006062463f82d519d607cc1e5818b0cd2051a002c4c7198a12b40078004801704dc0164003845a00ec001800b0aad000e2a98003002a13a4308853300da31bc0424015900a000e011803d0036280c6d0822f0a8200cc00184331636350c0e180190a662a8c64380e5002a2ec4006810f176e01fc560802b0cb9006e00d803c802b00e400a403d8096327c0428557098e008c1fc8baf10962dbc69084ad163627d441a80030af5008e64f80090046012c64487dd1045008e01181ab0386006600c8c9f010a00f42ab4019803205ec02040238a662a8c6d0822f02a61d6c6708045007e00cc15a87e70046013c11c403f8a662a8c719401f803e00fa023c221038100e609c8038807b363c698403b835e0022002c005030900e600289148007000c1e14037800607ba01ac0031931005600180bc8027000c3dd400980060302002c0130007000c00a80050011009e2a38190800b009c00a80350b06001201ac027000209fc7338034800b00dc002800104fe0f6c01c843b08b6399c00182cd000201ec00a87f511be38b470d403984fe040c01b8457006e116c0548005000209fc03d80151ab200e403d87f700060b3403d87c90be61ffa01cc039065a090201cc003059a39543608661002a355c3028b0b012e372c1c940378002009c06f8035000a000c166807b07b61fd447181d907d6222201ac3db11d100160018005000209fc1ed8e671191009e13f8e6700020f6c22f846300060014166807b0fea23243128090800709fc0818003004e00540088001176e151c5dc40279982009a001c027006a335413f807b000600dc02982ce806f009c2cd80371982170201bc27f052a38a41e64027804e09fc03d85a9033600da013c027006f09fc73380151a520002013c27f11e5008e1178094804309fc114401f84fe021c0b8802d1c72008421e844104fe008c434886110b21ed400f871680471104010886902da05c421e8ddd086e09fc55f8ad5176e2ebc08c83930f6a218c2008a8080432afc0284019829a00b472740118042009c3fe80111b4a008a008c039120a009c3fe8021001200644778011105e04940e8803711a2335419988c31056197c32b803a806f00e44828027006e1ff2008c8910072241401387fd0042369446881d908b6004201dc43502c2051447b4039912200e423185cb004e1ff44178021003223bc0598dcb0cbe196c37486ef086a23dc22c804911f9009e22080208047234416d88668043008c481802111a2188c013882f0012006447787fd00ca049403c80b911ee050c4588da906b2230a011c027105e008401188d08043009c417803b0ffa01ec3e280ad03a6002466a831b06a6240c00c88ef1a3217f44828021118615dc0b1403b80123354013803d067a241201cc00906bd009e0378009004e1a0c03240279206006447780090ffa118c4828577088600e466a88d103b2382c0138593064222c46d488c280730024231890512060c6c0138cbb11a1009e00c88ef0aee1ff41ab81d91c161aec301871109dd00461f588fc8013002400882f111a2009c03787fd03b2224423189050b5e1af435086e90cae0b3400c88ef000e0a7409b82eb10ce22c40a180390b7e10d409688f700b607740fd821307fe14a201cc06f149e1ff2013c00900220bc4468831b059a0064477882f03aa0d5435e865705e60bac3fe8027116100464818009003223bc00888d10a7e00e419f833908b220bc46088911c62137c3fe807b0f8900e60048903003223bc48282cd0636004446883570d761c4435e8729011d0046004801911de0bbc19e833b0ffa00ec482400980120d844684009803200e43fe8011120600244828463105e38fc477401180122414231882f08b223f40bc801911de00e43fe81250022161c2fd88d110ce174443f81988013002402388d08013006447780390ffa001c16681d90c3e0d7435e86b90d7632e4388803700ae240c03c82810a0223dc45888c304ea055c0c182490ff636340fd82250012031c12b88a080af00e43fe82cd03b2187c1ae86bd0d42195c01c87fd05d622c40a182cd0b7a10d452788f702420382023c0390ffa006447787f1000a0b9c48187c510ce22c430d857703ae01c402b403985de0bcc468806f008d006602c801911a200e400c88d100de1ff40ec845711fa118c482843b00ca0fac448401988c2115c47e882f0032016622f8904808f008c417403d905e240c01d88ef0032115c47e403b905e224430d85771b8500de0ec861f0bbe0d4c406835b0d82198441780371b9623bc01cc03706a6177c22b81a4806f02a441780af08a61f1201ac27f0132114a00dcda1003500b60168ddf0aad00b665d8015005a14c439e8059088200e400d858c805b005411480150c2e02841d4817f0c02153c23b85b502d1009614680608047008c19488908047008c29f807b0f8a02bc586856d1142033401288e4804701ec3e2877d0046)) (q (ReplayFast.packedGroup 3 0x5400b8bed11f6011c3388bd90d4e054461982b705ca0b8c2d283530039005e0078a0d043a2b8c0af807f17e236dc04083ff009a01545f48dc917b100565958a0d16ce11ec039807f0f01003e39e800f00420ec2007cddf001e05c45dc8381011a1104434400f9bbe04d2006c6730d9a2b8c5e98035001a2fb403f858917e1003633986cd0cda18a4571873314660ff45f4802f03020e345ec400b95c600145958bd3076200dc004818f01a62fb403f8bf1106e16dc0fa8213177213645b34005800a0fe45e983b10ed606ac0218ae31466346c1fe84b108c62fa42b18483086a248a002c06b000a0ec40d5811f0125) (q (ReplayFast.packedGroup 2 0x2924119800114d226d401880270115002e1de8000800f181c0c88000800b001463883b103560016002800f141a002c00683b0800b0014003800f1656181c588807317da2b8c50680290dea19b4339866f000218a431f862d12c604445ec4005802a003c506881b00090056571800f141a2ee40af8b2b043a) (ReplayFast.packedGroup 1 0x4002800307c2004a002c0050016118c00480070761000e00180108017000c29c4007800a002c3038c9f000e125440d8111085a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19683 : (runProg 6 (evenMask 217) (s19683,get4 s19683 0) p19683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h84 h86 h88 h90 h100 h102 h108 h110 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u104 := (R u112 (R u110 (R u108 Z2491 108) 110) 112)
  have u128 := (R u112 (R u110 (R u108 Z2492 108) 110) 112)
  have u80 := (R u112 (R u110 (R u108 Z2493 108) 110) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s19683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5020 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z940,(R (R Z6793 u24 24) u88 88),Z940,Z940⟩,⟨Z2156,(R Z7610 u118 118),Z2156,Z2156⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z189 u100 100),(R Z5361 u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1280,(R Z6980 u118 118),Z1280,Z1280⟩,(R u113 Z2531 113),Z3524⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5782 u36 36) u100 100),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1464,(R (R Z7156 u104 104) u118 118),Z1464,Z1464⟩,(R u49 Z2719 49),Z3793⟩,⟨⟨(R u79 Z646 79),(R (R Z6391 u24 24) u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1762 u100 100),(R (R Z7400 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2991 u26 26),(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5138 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z6838,Z986,Z986⟩,⟨(R Z2212 u44 44),Z7686,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z233 65),(R (R Z5470 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1329 90),(R Z7014 u118 118),(R u90 Z1329 90),(R u90 Z1329 90)⟩,(R u49 Z2548 49),Z3575⟩,⟨⟨Z459,Z5962,Z459,Z459⟩,⟨Z1504,(R (R Z7206 u24 24) u88 88),Z1504,Z1504⟩,(R u63 Z2811 63),Z3849⟩,⟨⟨Z702,Z6619,Z702,Z702⟩,⟨Z1887,(R (R Z7490 u24 24) u88 88),Z1887,Z1887⟩,(R u127 Z3062 127),(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1083,(R Z6894 u104 104),Z1083,Z1083⟩,⟨(R u112 (R u108 Z2287 108) 112),Z7767,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,Z3359⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5667 u36 36) u100 100),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1375,Z7052,Z1375,Z1375⟩,(R u113 Z2621 113),Z3618⟩,⟨⟨Z507,Z6079,Z507,Z507⟩,⟨(R Z1550 u86 86),Z7256,(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2859,Z3881⟩,⟨⟨(R u15 Z741 15),Z6728,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1977,(R (R Z7514 u24 24) u88 88),Z1977,Z1977⟩,(R Z3119 u128 128),(R (R Z4861 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5270 u36 36) u84 84) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1171,(R (R Z6946 u24 24) u88 88),Z1171,Z1171⟩,(R u112 (R u110 Z2387 110) 112),Z3456⟩,⟨⟨(R u79 Z340 79),(R (R Z5762 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1414,(R (R Z7092 u24 24) u88 88),Z1414,Z1414⟩,(R Z2671 u36 36),Z3703⟩,⟨⟨(R Z588 u44 44),(R Z6227 u118 118),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z7312 u24 24) u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u113 Z2943 113),Z4030⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6750 u24 24) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2046 38),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3182,(R (R Z4956 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5035,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z965 u84 84),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 Z2166 108),(R Z7621 u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R (R Z5374 u36 36) u86 86) u100 100),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u90 Z1317 90),(R Z6990 u118 118),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u113 Z2535 113),Z3536⟩,⟨⟨(R u1 Z414 1),Z5817,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1481,(R (R Z7174 u24 24) u88 88),Z1481,Z1481⟩,(R u113 Z2744 113),Z3800⟩,⟨⟨(R u79 Z658 79),(R (R Z6399 u24 24) u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u90 Z3006 90),(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5149 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,Z6847,Z1027,Z1027⟩,⟨(R u108 Z2219 108),(R Z7703 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3318⟩,⟨⟨Z247,Z5606,Z247,Z247⟩,⟨(R u90 Z1334 90),(R Z7021 u104 104),(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u113 Z2569 113),Z3589⟩,⟨⟨(R Z482 u26 26),Z5994,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1514,(R (R Z7212 u24 24) u88 88),Z1514,Z1514⟩,(R u63 Z2826 63),Z3860⟩,⟨⟨Z714,(R Z6666 u118 118),Z714,Z714⟩,⟨(R Z1920 u102 102),(R (R (R Z7499 u24 24) u88 88) u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3080,Z4466⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,(R (R Z6903 u24 24) u88 88),Z1093,Z1093⟩,⟨(R Z2318 u46 46),(R Z7800 u104 104),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3397⟩,⟨⟨(R u15 Z302 15),(R (R Z5709 u36 36) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1392,Z7065,Z1392,Z1392⟩,(R u113 Z2632 113),Z3633⟩,⟨⟨(R u79 Z539 79),(R Z6163 u118 118),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7275 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2881 u24 24),Z3903⟩,⟨⟨(R u79 Z751 79),Z6732,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2015,(R (R Z7521 u24 24) u88 88),Z2015,Z2015⟩,(R u63 Z3140 63),(R (R Z4911 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1180 u88 88),(R (R Z6950 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u63 (R u15 Z2420 15) 63),Z3465⟩,⟨⟨(R u79 Z346 79),(R (R Z5767 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1423 90),Z7099,(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2684,Z3719⟩,⟨⟨(R u108 Z600 108),(R (R Z6350 u24 24) u88 88),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7319 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2953 113),Z4074⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6761,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2107,(R (R (R Z7555 u24 24) u88 88) u118 118),Z2107,Z2107⟩,Z3195,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5062 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,Z6810,Z972,Z972⟩,⟨(R u110 (R u108 Z2173 108) 110),(R Z7645 u104 104),(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1321 90),(R Z6994 u104 104),(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u113 Z2540 113),Z3543⟩,⟨⟨(R u65 Z437 65),Z5837,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,Z7185,Z1494,Z1494⟩,Z2762,Z3823⟩,⟨⟨Z676,Z6535,Z676,Z676⟩,⟨(R Z1812 u100 100),Z7413,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u63 Z3024 63),(R (R (R Z4274 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5155 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,(R Z6872 u118 118),Z1064,Z1064⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z7739 u118 118),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3324⟩,⟨⟨(R u38 Z263 38),(R (R Z5614 u36 36) u100 100),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u90 Z1338 90),(R Z7036 u118 118),(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u113 Z2576 113),Z3595⟩,⟨⟨Z486,(R Z6023 u118 118),Z486,Z486⟩,⟨(R Z1525 u26 26),(R Z7220 u104 104),(R Z1525 u26 26),(R Z1525 u26 26)⟩,(R u127 Z2840 127),Z3866⟩,⟨⟨(R Z718 u80 80),Z6714,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u38 Z1928 38),(R (R Z7503 u24 24) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R Z3096 u44 44),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5245 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1100 u24 24),Z6917,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u110 Z2329 110),(R (R Z7832 u104 104) u118 118),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3417⟩,⟨⟨(R u15 Z315 15),(R (R Z5714 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1400,(R Z7075 u104 104),Z1400,Z1400⟩,(R u113 Z2636 113),Z3642⟩,⟨⟨(R u79 Z551 79),Z6194,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7291,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R (R Z2907 u88 88) u118 118) u128 128),Z3971⟩,⟨⟨(R u15 Z759 15),Z6737,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7528 u24 24) u88 88),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u127 Z3154 127),(R (R (R Z4927 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨Z158,(R Z5311 u84 84),Z158,Z158⟩,⟨(R Z1259 u26 26),(R (R (R Z6957 u24 24) u88 88) u118 118),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2515 49),Z3493⟩,⟨⟨(R Z374 u24 24),(R (R Z5772 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1433 90),Z7117,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R (R Z2697 u84 84) u100 100),Z3735⟩,⟨⟨(R u108 Z611 108),(R (R Z6363 u24 24) u88 88),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7356,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2961,Z4138⟩,⟨⟨(R Z886 u26 26),Z6767,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2130,(R (R (R Z7566 u24 24) u88 88) u118 118),Z2130,Z2130⟩,(R Z3201 u46 46),Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5081 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z6828,Z979,Z979⟩,⟨(R u108 Z2177 108),Z7651,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩,⟨⟨(R u65 Z225 65),(R Z5402 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1325 90),Z7006,(R u90 Z1325 90),(R u90 Z1325 90)⟩,(R u49 Z2544 49),Z3560⟩,⟨⟨(R u65 Z449 65),(R (R Z5899 u24 24) u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,(R (R Z7202 u24 24) u88 88),Z1499,Z1499⟩,(R u38 Z2773 38),Z3842⟩,⟨⟨(R Z694 u46 46),Z6559,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1817,Z7450,Z1817,Z1817⟩,(R u127 Z3049 127),(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5180,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u86 86),Z6884,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2278 108),(R (R Z7752 u104 104) u118 118),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3351⟩,⟨⟨Z284,(R (R Z5653 u36 36) u100 100),Z284,Z284⟩,⟨Z1343,(R Z7046 u104 104),Z1343,Z1343⟩,(R u49 Z2596 49),Z3614⟩,⟨⟨(R u90 Z497 90),(R (R Z6046 u24 24) u88 88),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1533 90),Z7237,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u127 Z2849 127),Z3875⟩,⟨⟨(R u15 Z731 15),Z6721,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1936 38),(R (R (R Z7510 u24 24) u88 88) u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u108 Z3111 108),(R Z4788 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1151 u24 24),Z6933,(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u112 (R u110 Z2377 110) 112),Z3437⟩,⟨⟨(R u79 Z328 79),Z5731,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1404,(R (R Z7085 u24 24) u88 88),Z1404,Z1404⟩,Z2656,Z3680⟩,⟨⟨Z565,(R Z6206 u104 104),Z565,Z565⟩,⟨Z1629,(R (R Z7307 u24 24) u88 88),Z1629,Z1629⟩,(R u49 Z2920 49),Z3998⟩,⟨⟨(R u15 Z764 15),(R Z6746 u118 118),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2029 u111 111),(R (R (R Z7537 u24 24) u88 88) u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u127 Z3165 127),(R Z4936 u84 84)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z5342 u36 36) u86 86) u100 100),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u90 Z1265 90),Z6970,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2527 113),Z3506⟩,⟨⟨Z380,(R (R Z5777 u36 36) u100 100),Z380,Z380⟩,⟨Z1447,(R Z7138 u104 104),Z1447,Z1447⟩,(R u49 Z2701 49),Z3765⟩,⟨⟨(R u15 Z622 15),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1758,Z7387,Z1758,Z1758⟩,(R Z2987 u26 26),(R Z4202 u84 84)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z6779 u24 24) u88 88),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2136,(R Z7590 u104 104),Z2136,Z2136⟩,(R u110 Z3222 110),(R (R Z5015 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5029,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R (R Z6794 u24 24) u88 88),Z941,Z941⟩,⟨(R u110 (R u108 Z2163 108) 110),(R Z7612 u104 104),(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5363 u36 36) u86 86) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1287,Z6981,Z1287,Z1287⟩,(R u113 Z2532 113),Z3525⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5786 u36 36) u100 100),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1470,(R Z7157 u104 104),Z1470,Z1470⟩,(R u113 Z2738 113),Z3794⟩,⟨⟨(R u79 Z647 79),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1763 u102 102),(R (R Z7401 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u90 Z2995 90),(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5140,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,Z6840,Z990,Z990⟩,⟨(R Z2214 u44 44),(R Z7687 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z5471 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1330 90),Z7015,(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u49 Z2549 49),Z3577⟩,⟨⟨Z463,Z5970,Z463,Z463⟩,⟨Z1508,(R (R Z7207 u24 24) u88 88),Z1508,Z1508⟩,(R u63 Z2814 63),Z3854⟩,⟨⟨(R u110 Z704 110),(R Z6622 u118 118),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1912,(R (R Z7491 u24 24) u88 88),Z1912,Z1912⟩,(R u127 Z3063 127),Z4422⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5201 u84 84) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1084,Z6898,Z1084,Z1084⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z7768 u118 118),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3378⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5669 u36 36) u100 100),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1388,(R (R Z7054 u24 24) u88 88),Z1388,Z1388⟩,(R u113 Z2622 113),Z3619⟩,⟨⟨(R u15 Z518 15),(R Z6095 u118 118),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7257,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2860,Z3882⟩,⟨⟨(R u79 Z747 79),(R Z6729 u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1978,(R (R (R Z7515 u24 24) u88 88) u104 104),Z1978,Z1978⟩,Z3124,(R (R Z4863 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1176 u88 88),(R (R Z6947 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u112 (R u110 Z2390 110) 112),Z3458⟩,⟨⟨(R u79 Z341 79),(R (R Z5763 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1415 u26 26),(R (R (R Z7093 u24 24) u88 88) u118 118),(R Z1415 u26 26),(R Z1415 u26 26)⟩,(R Z2672 u36 36),Z3704⟩,⟨⟨(R Z590 u44 44),Z6230,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z7313 u24 24) u88 88) u104 104),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R u113 Z2946 113),Z4046⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6752,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,(R (R (R Z7549 u24 24) u88 88) u104 104),Z2083,Z2083⟩,Z3184,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5044,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R Z6803 u24 24) u88 88),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u110 Z2167 110),(R Z7632 u118 118),(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R u63 Z3242 63)⟩,⟨⟨Z194,(R (R (R Z5375 u36 36) u86 86) u100 100),Z194,Z194⟩,⟨(R u90 Z1318 90),Z6991,(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u113 Z2536 113),Z3538⟩,⟨⟨(R u1 Z415 1),Z5822,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1482,Z7176,Z1482,Z1482⟩,(R u113 Z2745 113),Z3810⟩,⟨⟨(R u79 Z660 79),(R Z6507 u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),(R (R Z7408 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u90 Z3009 90),(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5151 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R Z6861 u118 118),Z1046,Z1046⟩,⟨(R u108 Z2223 108),(R (R Z7716 u104 104) u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3319⟩,⟨⟨(R u38 Z256 38),(R (R Z5610 u36 36) u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u90 Z1335 90),Z7024,(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u113 Z2570 113),Z3591⟩,⟨⟨(R Z483 u26 26),Z5998,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1515,(R (R (R Z7213 u24 24) u88 88) u118 118),Z1515,Z1515⟩,Z2829,Z3861⟩,⟨⟨(R u110 Z715 110),(R Z6667 u118 118),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1922 u102 102),(R (R Z7500 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3082,Z4470⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5236 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1094,Z6907,Z1094,Z1094⟩,⟨(R u110 Z2326 110),(R (R Z7801 u104 104) u118 118),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3399⟩,⟨⟨(R u15 Z308 15),(R (R Z5710 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,Z7067,Z1393,Z1393⟩,(R u113 Z2633 113),Z3637⟩,⟨⟨(R u79 Z543 79),Z6174,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7277 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2883 u24 24),Z3927⟩,⟨⟨(R u79 Z752 79),(R (R Z6734 u24 24) u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2016,(R (R Z7523 u24 24) u88 88),Z2016,Z2016⟩,(R u127 Z3151 127),(R (R Z4921 u84 84) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5276 u36 36) u84 84) u100 100),Z141,Z141⟩,⟨Z1235,(R (R (R Z6952 u24 24) u88 88) u104 104),Z1235,Z1235⟩,(R u63 (R u15 Z2421 15) 63),Z3467⟩,⟨⟨Z353,(R (R Z5768 u36 36) u100 100),Z353,Z353⟩,⟨(R u90 Z1424 90),(R Z7100 u104 104),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R Z2694 u100 100),Z3721⟩,⟨⟨(R u108 Z601 108),(R (R Z6354 u24 24) u88 88),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7333,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2955 113),(R (R Z4082 u36 36) u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6762 u118 118),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2108,(R (R Z7556 u24 24) u88 88),Z2108,Z2108⟩,(R Z3198 u46 46),(R (R Z4992 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z6812,Z973,Z973⟩,⟨(R u110 (R u108 Z2174 108) 110),Z7646,(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z212 1),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u90 Z1322 90),Z6995,(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2541,Z3553⟩,⟨⟨(R u65 Z441 65),Z5854,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1495,(R Z7186 u118 118),Z1495,Z1495⟩,(R u38 Z2767 38),Z3826⟩,⟨⟨Z677,Z6539,Z677,Z677⟩,⟨(R Z1813 u100 100),Z7444,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u63 Z3025 63),(R (R (R Z4276 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5156 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1070 u86 86),Z6873,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2272 108),(R Z7741 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3325⟩,⟨⟨(R u38 Z267 38),(R (R Z5615 u36 36) u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u90 Z1339 90),Z7037,(R u90 Z1339 90),(R u90 Z1339 90)⟩,(R u113 Z2577 113),Z3598⟩,⟨⟨(R u90 Z488 90),Z6031,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1527 90),Z7228,(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u127 Z2841 127),Z3868⟩,⟨⟨(R u15 Z726 15),Z6716,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1930 38),(R (R Z7504 u24 24) u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3099,(R (R Z4758 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5247 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,(R (R Z6918 u24 24) u88 88),Z1129,Z1129⟩,⟨(R u110 Z2330 110),(R Z7852 u118 118),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3418⟩,⟨⟨(R u15 Z317 15),(R (R Z5715 u36 36) u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1401,(R (R Z7082 u24 24) u88 88),Z1401,Z1401⟩,Z2647,Z3644⟩,⟨⟨(R u79 Z555 79),Z6195,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,(R Z7292 u118 118),Z1606,Z1606⟩,(R (R (R (R Z2909 u88 88) u104 104) u118 118) u128 128),Z3978⟩,⟨⟨(R u15 Z760 15),Z6738,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R (R Z7529 u24 24) u88 88) u118 118),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u127 Z3162 127),(R Z4930 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5312 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1260 u26 26),(R (R Z6958 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2524 49),Z3495⟩,⟨⟨(R Z377 u24 24),(R (R Z5773 u36 36) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1436 90),(R Z7126 u118 118),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R (R Z2698 u84 84) u100 100),Z3739⟩,⟨⟨(R Z612 u80 80),(R (R Z6366 u24 24) u88 88),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7359,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2965,Z4142⟩,⟨⟨Z887,Z6769,Z887,Z887⟩,⟨Z2131,Z7578,Z2131,Z2131⟩,(R Z3203 u46 46),Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5086 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z6829,Z980,Z980⟩,⟨(R u108 Z2178 108),(R Z7660 u104 104),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z226 65),(R Z5416 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1326 90),Z7008,(R u90 Z1326 90),(R u90 Z1326 90)⟩,(R u49 Z2545 49),Z3561⟩,⟨⟨(R u65 Z450 65),Z5915,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,(R (R Z7203 u24 24) u88 88),Z1500,Z1500⟩,Z2775,Z3845⟩,⟨⟨(R Z695 u46 46),(R Z6561 u118 118),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u38 Z1873 38),(R Z7451 u118 118),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z3051 127),(R Z4306 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5182,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R (R Z6887 u24 24) u88 88),Z1075,Z1075⟩,⟨(R u112 (R u108 Z2280 108) 112),Z7756,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,Z3352⟩,⟨⟨(R Z294 u86 86),Z5655,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1364,Z7047,Z1364,Z1364⟩,(R u49 Z2597 49),Z3615⟩,⟨⟨(R u90 Z499 90),Z6061,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1538 90),(R Z7246 u118 118),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u127 Z2850 127),Z3878⟩,⟨⟨(R u15 Z732 15),Z6722,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1937 38),(R (R Z7511 u24 24) u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3112,(R (R (R Z4789 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5266 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),Z6934,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u112 (R u110 Z2378 110) 112),Z3451⟩,⟨⟨(R u79 Z331 79),Z5736,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1411,(R (R Z7087 u24 24) u88 88),Z1411,Z1411⟩,Z2665,Z3684⟩,⟨⟨Z567,Z6210,Z567,Z567⟩,⟨(R Z1630 u24 24),(R (R Z7308 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2921 49),Z4002⟩,⟨⟨(R u15 Z766 15),Z6747,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z2033 38),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u127 Z3166 127),(R Z4939 u86 86)⟩⟩,⟨⟨⟨Z172,(R Z5345 u86 86),Z172,Z172⟩,⟨(R u90 Z1267 90),Z6972,(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2528 113),Z3517⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5778 u36 36) u100 100),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1452,(R Z7143 u118 118),Z1452,Z1452⟩,(R u49 Z2706 49),Z3767⟩,⟨⟨(R u15 Z633 15),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z7396,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R Z2988 u26 26),(R Z4206 u84 84)⟩,⟨⟨Z917,Z6783,Z917,Z917⟩,⟨Z2144,(R Z7595 u118 118),Z2144,Z2144⟩,(R (R Z3225 u118 118) u128 128),(R (R Z5016 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5030,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,(R (R Z6795 u24 24) u88 88),Z960,Z960⟩,⟨(R u108 Z2164 108),(R (R Z7616 u104 104) u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z5366 u86 86),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u90 Z1315 90),Z6982,(R u90 Z1315 90),(R u90 Z1315 90)⟩,(R u113 Z2533 113),Z3527⟩,⟨⟨Z406,(R (R Z5787 u36 36) u100 100),Z406,Z406⟩,⟨Z1471,(R Z7170 u118 118),Z1471,Z1471⟩,(R u113 Z2739 113),Z3797⟩,⟨⟨(R u79 Z648 79),(R (R (R Z6395 u24 24) u88 88) u118 118),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,(R (R Z7402 u24 24) u88 88),Z1765,Z1765⟩,(R u90 Z2998 90),(R Z4243 u84 84)⟩⟩,⟨⟨⟨Z35,Z5141,Z35,Z35⟩,⟨Z1023,Z6842,Z1023,Z1023⟩,⟨(R u108 Z2217 108),(R Z7690 u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z238 65),(R (R Z5598 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1331 90),(R Z7019 u104 104),(R u90 Z1331 90),(R u90 Z1331 90)⟩,(R u49 Z2550 49),Z3579⟩,⟨⟨Z472,(R (R Z5974 u24 24) u88 88),Z472,Z472⟩,⟨Z1509,(R (R (R Z7208 u24 24) u88 88) u104 104),Z1509,Z1509⟩,(R u63 Z2815 63),Z3858⟩,⟨⟨Z705,(R Z6623 u118 118),Z705,Z705⟩,⟨(R Z1918 u102 102),(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3071,Z4426⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5205 u84 84) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1085,(R Z6899 u118 118),Z1085,Z1085⟩,⟨Z2295,(R Z7794 u118 118),Z2295,Z2295⟩,Z3392⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5670 u36 36) u100 100),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1389,Z7058,Z1389,Z1389⟩,(R u113 Z2623 113),Z3620⟩,⟨⟨(R u15 Z519 15),(R (R Z6114 u24 24) u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7258 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2870,Z3885⟩,⟨⟨(R u79 Z748 79),Z6730,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1984,(R (R Z7519 u24 24) u88 88),Z1984,Z1984⟩,(R u63 Z3127 63),(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1177 u88 88),(R (R Z6948 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u110 (R Z2399 u102 102) 110),Z3463⟩,⟨⟨(R u79 Z343 79),(R (R Z5765 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1418 u26 26),(R (R Z7094 u24 24) u88 88),(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R Z2673 u36 36),Z3706⟩,⟨⟨(R u108 Z595 108),(R (R Z6238 u24 24) u88 88),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7317 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2947 113),(R Z4058 u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6754,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,(R (R (R (R Z7550 u24 24) u88 88) u104 104) u118 118),Z2084,Z2084⟩,Z3188,(R (R Z4981 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5046,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R (R Z6804 u24 24) u88 88) u118 118),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u110 Z2168 110),(R Z7641 u118 118),(R u110 Z2168 110),(R u110 Z2168 110)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1319 90),Z6992,(R u90 Z1319 90),(R u90 Z1319 90)⟩,(R u113 Z2537 113),Z3540⟩,⟨⟨(R u1 Z426 1),Z5826,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,Z7177,Z1490,Z1490⟩,(R u38 Z2756 38),Z3813⟩,⟨⟨Z669,(R Z6525 u118 118),Z669,Z669⟩,⟨(R Z1789 u36 36),(R (R (R Z7409 u24 24) u88 88) u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u90 Z3010 90),(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5152 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1048,(R (R Z6867 u104 104) u118 118),Z1048,Z1048⟩,⟨(R u108 Z2224 108),(R Z7730 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3320⟩,⟨⟨Z261,(R (R Z5611 u36 36) u100 100),Z261,Z261⟩,⟨(R u90 Z1336 90),(R Z7034 u118 118),(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u113 Z2571 113),Z3593⟩,⟨⟨(R Z484 u26 26),Z6006,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1516,(R (R Z7214 u24 24) u88 88),Z1516,Z1516⟩,(R u127 Z2834 127),Z3863⟩,⟨⟨(R u110 Z716 110),(R Z6703 u118 118),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u38 Z1925 38),(R (R Z7501 u24 24) u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3086,(R (R Z4561 u36 36) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5237 u36 36) u84 84) u100 100),Z88,Z88⟩,⟨Z1095,Z6914,Z1095,Z1095⟩,⟨(R u110 Z2327 110),(R Z7815 u118 118),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3412⟩,⟨⟨(R u15 Z309 15),(R (R Z5711 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,(R (R Z7068 u24 24) u88 88),Z1394,Z1394⟩,(R u113 Z2634 113),Z3639⟩,⟨⟨(R u79 Z544 79),(R (R Z6178 u24 24) u88 88),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7282,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2884 u24 24),Z3931⟩,⟨⟨(R u79 Z754 79),Z6735,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2019,(R (R (R Z7524 u24 24) u88 88) u104 104),Z2019,Z2019⟩,(R u127 Z3152 127),(R Z4924 u84 84)⟩⟩,⟨⟨⟨Z146,(R Z5297 u84 84),Z146,Z146⟩,⟨Z1247,(R (R Z6953 u24 24) u88 88),Z1247,Z1247⟩,(R u49 Z2509 49),Z3488⟩,⟨⟨Z357,(R (R Z5769 u36 36) u100 100),Z357,Z357⟩,⟨Z1430,Z7108,Z1430,Z1430⟩,(R Z2695 u84 84),Z3724⟩,⟨⟨(R u108 Z606 108),(R (R Z6358 u24 24) u88 88),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7340,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2956 113),(R Z4122 u84 84)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6763,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2109,(R (R (R Z7564 u24 24) u88 88) u118 118),Z2109,Z2109⟩,Z3199,(R (R Z5002 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5072 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,Z6819,Z974,Z974⟩,⟨(R u110 (R u108 Z2175 108) 110),Z7649,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1323 90),Z6998,(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u49 Z2542 49),Z3557⟩,⟨⟨(R u65 Z446 65),Z5856,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,Z7187,Z1496,Z1496⟩,Z2768,Z3830⟩,⟨⟨Z683,(R Z6542 u104 104),Z683,Z683⟩,⟨(R Z1814 u100 100),Z7445,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 Z3037 63),(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5166,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1071 u86 86),(R Z6881 u118 118),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z7745,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3327⟩,⟨⟨Z268,Z5626,Z268,Z268⟩,⟨(R u90 Z1340 90),(R (R Z7039 u24 24) u88 88),(R u90 Z1340 90),(R u90 Z1340 90)⟩,Z2594,Z3602⟩,⟨⟨(R u90 Z491 90),Z6034,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1530,Z7235,Z1530,Z1530⟩,(R u127 Z2846 127),Z3873⟩,⟨⟨(R u15 Z728 15),(R (R Z6717 u24 24) u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1931 38),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u108 Z3105 108),(R (R (R Z4774 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R Z6930 u118 118),Z1148,Z1148⟩,Z2339,Z3420⟩,⟨⟨(R u15 Z318 15),(R (R Z5716 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1402,(R (R Z7083 u24 24) u88 88),Z1402,Z1402⟩,Z2652,Z3649⟩,⟨⟨(R u79 Z556 79),Z6198,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1627 u24 24),(R (R Z7293 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R (R (R Z2910 u88 88) u104 104) u128 128),(R Z3982 u84 84)⟩,⟨⟨(R u15 Z761 15),Z6740,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7530 u24 24) u88 88),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u127 Z3163 127),(R Z4931 u84 84)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5317 u36 36) u86 86) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u90 Z1262 90),Z6961,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2525 113),Z3496⟩,⟨⟨(R Z378 u24 24),(R (R Z5774 u36 36) u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1439,Z7129,Z1439,Z1439⟩,(R (R Z2699 u84 84) u100 100),Z3756⟩,⟨⟨Z618,(R (R Z6370 u24 24) u88 88),Z618,Z618⟩,⟨Z1712,(R Z7360 u118 118),Z1712,Z1712⟩,Z2968,Z4146⟩,⟨⟨(R Z888 u26 26),Z6776,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2133,(R Z7586 u118 118),Z2133,Z2133⟩,(R u110 Z3209 110),(R (R Z5013 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5128 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z984,Z6831,Z984,Z984⟩,⟨Z2182,(R (R Z7671 u104 104) u118 118),Z2182,Z2182⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z227 65),(R (R Z5454 u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1327 90),(R Z7009 u104 104),(R u90 Z1327 90),(R u90 Z1327 90)⟩,(R u49 Z2546 49),Z3572⟩,⟨⟨(R u65 Z452 65),(R Z5947 u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1502,(R (R Z7204 u24 24) u88 88),Z1502,Z1502⟩,Z2806,Z3847⟩,⟨⟨(R Z696 u46 46),(R Z6563 u118 118),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u38 Z1874 38),(R Z7459 u118 118),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u127 Z3056 127),(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5195 u84 84) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1081,Z6892,Z1081,Z1081⟩,⟨(R u112 (R u108 Z2281 108) 112),(R Z7757 u118 118),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,Z3355⟩,⟨⟨(R Z295 u102 102),Z5657,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1366,Z7050,Z1366,Z1366⟩,(R u49 Z2598 49),Z3616⟩,⟨⟨(R u90 Z502 90),Z6063,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1539 90),Z7251,(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u127 Z2852 127),Z3879⟩,⟨⟨(R u15 Z734 15),Z6723,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1940 38),(R (R Z7512 u24 24) u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u108 Z3113 108),(R (R Z4803 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5267 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),Z6936,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u110 Z2384 110),Z3452⟩,⟨⟨(R u79 Z334 79),Z5737,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1412,(R (R (R Z7088 u24 24) u88 88) u104 104),Z1412,Z1412⟩,Z2669,Z3697⟩,⟨⟨Z576,Z6222,Z576,Z576⟩,⟨(R Z1631 u24 24),(R (R Z7309 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u49 Z2932 49),Z4006⟩,⟨⟨Z811,Z6748,Z811,Z811⟩,⟨(R u38 Z2034 38),(R (R Z7543 u24 24) u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z3175,(R Z4941 u86 86)⟩⟩,⟨⟨⟨Z178,(R (R (R Z5353 u36 36) u86 86) u100 100),Z178,Z178⟩,⟨(R u90 Z1268 90),Z6974,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2529 113),Z3521⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5780 u36 36) u100 100),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1453,(R Z7150 u118 118),Z1453,Z1453⟩,(R u49 Z2707 49),Z3771⟩,⟨⟨(R u15 Z634 15),(R (R Z6378 u24 24) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z7398 u24 24) u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R Z2989 u26 26),(R Z4210 u84 84)⟩,⟨⟨Z922,Z6785,Z922,Z922⟩,⟨Z2145,Z7597,Z2145,Z2145⟩,(R u63 Z3232 63),(R (R Z5018 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5034,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R (R Z6798 u24 24) u88 88),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z2165 108),(R Z7617 u104 104),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u63 Z3239 63)⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z5371 u86 86),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u90 Z1316 90),(R Z6985 u104 104),(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u113 Z2534 113),Z3531⟩,⟨⟨(R u1 Z411 1),(R (R Z5788 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1478,(R Z7172 u118 118),Z1478,Z1478⟩,(R u113 Z2743 113),Z3799⟩,⟨⟨(R u79 Z656 79),(R (R Z6398 u24 24) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1786 u36 36),(R (R Z7403 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u90 Z3004 90),(R Z4247 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5146,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z6846 u118 118),Z1025,Z1025⟩,⟨(R u108 Z2218 108),(R Z7695 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3317⟩,⟨⟨(R u65 Z239 65),Z5601,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1332 90),(R (R Z7020 u104 104) u118 118),(R u90 Z1332 90),(R u90 Z1332 90)⟩,(R u49 Z2551 49),Z3585⟩,⟨⟨(R Z480 u26 26),Z5982,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1510,(R (R Z7209 u24 24) u88 88),Z1510,Z1510⟩,(R u63 Z2820 63),Z3859⟩,⟨⟨(R u110 Z706 110),(R (R Z6646 u104 104) u118 118),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1919 u102 102),(R (R Z7498 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3073,Z4450⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5207 u84 84) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1086,Z6900,Z1086,Z1086⟩,⟨(R Z2316 u46 46),(R Z7796 u118 118),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3395⟩,⟨⟨Z300,(R (R Z5671 u36 36) u100 100),Z300,Z300⟩,⟨Z1390,Z7062,Z1390,Z1390⟩,(R u113 Z2624 113),Z3632⟩,⟨⟨(R u15 Z531 15),Z6131,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7263 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2871,Z3886⟩,⟨⟨(R u79 Z749 79),Z6731,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2001,(R (R (R Z7520 u24 24) u88 88) u118 118),Z2001,Z2001⟩,(R u63 Z3128 63),(R (R Z4866 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1179 u88 88),(R (R Z6949 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u63 (R u15 Z2417 15) 63),Z3464⟩,⟨⟨(R u79 Z344 79),(R (R Z5766 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1421 90),Z7097,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2678,Z3716⟩,⟨⟨Z599,(R (R Z6294 u24 24) u88 88),Z599,Z599⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7318 u24 24) u88 88) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2952 113),(R Z4060 u86 86)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6757 u104 104),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2104,(R (R (R Z7551 u24 24) u88 88) u104 104),Z2104,Z2104⟩,Z3190,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5061 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z6807,Z969,Z969⟩,⟨(R u110 Z2169 110),Z7644,(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z201 1),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1320 90),Z6993,(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u113 Z2538 113),Z3542⟩,⟨⟨(R u65 Z434 65),Z5827,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,Z7178,Z1491,Z1491⟩,(R u38 Z2761 38),Z3820⟩,⟨⟨Z671,(R Z6527 u118 118),Z671,Z671⟩,⟨Z1808,(R (R Z7410 u24 24) u88 88),Z1808,Z1808⟩,Z3012,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5154 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,(R Z6868 u104 104),Z1063,Z1063⟩,⟨(R Z2241 u111 111),(R Z7732 u118 118),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3323⟩,⟨⟨(R u38 Z262 38),(R (R Z5612 u36 36) u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1337 90),Z7035,(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u113 Z2575 113),Z3594⟩,⟨⟨(R Z485 u26 26),(R Z6022 u118 118),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1520,Z7219,Z1520,Z1520⟩,(R u127 Z2837 127),Z3864⟩,⟨⟨(R u110 Z717 110),Z6713,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u38 Z1927 38),(R (R Z7502 u24 24) u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R Z3094 u44 44),(R (R Z4578 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5241 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z6916,Z1096,Z1096⟩,⟨(R u110 Z2328 110),(R Z7831 u104 104),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3413⟩,⟨⟨(R u15 Z314 15),(R (R Z5712 u36 36) u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1399,Z7072,Z1399,Z1399⟩,(R u113 Z2635 113),Z3641⟩,⟨⟨(R u79 Z550 79),Z6186,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7290 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R (R Z2906 u104 104) u118 118) u128 128),Z3955⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z6736,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z2022,(R (R Z7525 u24 24) u88 88),Z2022,Z2022⟩,(R u127 Z3153 127),(R Z4926 u84 84)⟩⟩,⟨⟨⟨Z149,(R Z5302 u84 84),Z149,Z149⟩,⟨(R Z1256 u26 26),(R (R Z6956 u24 24) u88 88),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u49 Z2511 49),Z3489⟩,⟨⟨Z366,(R (R Z5771 u36 36) u100 100),Z366,Z366⟩,⟨(R u90 Z1432 90),Z7112,(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R (R Z2696 u84 84) u100 100),Z3733⟩,⟨⟨(R u108 Z607 108),(R (R Z6362 u24 24) u88 88),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7342,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2958 113),(R Z4126 u86 86)⟩,⟨⟨Z877,(R (R Z6765 u24 24) u88 88),Z877,Z877⟩,⟨Z2125,(R (R Z7565 u24 24) u88 88),Z2125,Z2125⟩,(R Z3200 u46 46),Z5004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z978,Z6826,Z978,Z978⟩,⟨(R u108 Z2176 108),(R Z7650 u118 118),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z221 65),(R Z5401 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1324 90),(R Z6999 u118 118),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 Z2543 49),Z3559⟩,⟨⟨(R u65 Z447 65),Z5861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1497,(R (R Z7188 u24 24) u88 88),Z1497,Z1497⟩,(R u38 Z2769 38),Z3832⟩,⟨⟨Z688,Z6558,Z688,Z688⟩,⟨(R Z1815 u100 100),Z7447,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z3045 127),(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5177,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u86 86),(R Z6883 u118 118),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u112 (R u108 Z2275 108) 112),(R Z7746 u118 118),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,Z3328⟩,⟨⟨Z275,Z5636,Z275,Z275⟩,⟨Z1341,Z7043,Z1341,Z1341⟩,(R u49 Z2595 49),Z3613⟩,⟨⟨Z496,Z6035,Z496,Z496⟩,⟨(R u90 Z1532 90),(R Z7236 u118 118),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u127 Z2847 127),Z3874⟩,⟨⟨(R u15 Z730 15),Z6720,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1934 38),(R (R Z7509 u24 24) u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3106,(R Z4782 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5257 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1150 u24 24),(R (R Z6932 u24 24) u88 88),(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R u112 (R u110 Z2375 110) 112),Z3434⟩,⟨⟨(R u15 Z320 15),Z5726,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1403,(R (R Z7084 u24 24) u88 88),Z1403,Z1403⟩,Z2654,Z3651⟩,⟨⟨(R u79 Z557 79),Z6202,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1628 u24 24),(R Z7305 u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R (R (R (R Z2911 u88 88) u104 104) u118 118) u128 128),(R Z3986 u86 86)⟩,⟨⟨(R u15 Z763 15),Z6742,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R (R Z7532 u24 24) u88 88) u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u127 Z3164 127),(R Z4935 u84 84)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5341 u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u90 Z1264 90),(R Z6969 u118 118),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2526 113),Z3498⟩,⟨⟨(R Z379 u24 24),(R (R Z5776 u36 36) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1445 u84 84),(R Z7135 u118 118),(R Z1445 u84 84),(R Z1445 u84 84)⟩,Z2700,Z3763⟩,⟨⟨(R u15 Z621 15),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1736 u36 36),Z7361,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2977,(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R Z889 u26 26),Z6778,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2134,Z7589,Z2134,Z2134⟩,Z3210,(R (R Z5014 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5136,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,(R Z6837 u118 118),Z985,Z985⟩,⟨Z2189,Z7677,Z2189,Z2189⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z232 65),(R (R Z5466 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1328 90),Z7013,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u49 Z2547 49),Z3574⟩,⟨⟨Z455,Z5955,Z455,Z455⟩,⟨Z1503,(R (R Z7205 u24 24) u88 88),Z1503,Z1503⟩,(R u63 Z2808 63),Z3848⟩,⟨⟨(R Z697 u46 46),(R Z6595 u118 118),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u38 Z1880 38),(R (R Z7489 u24 24) u88 88),(R u38 Z1880 38),(R u38 Z1880 38)⟩,(R u127 Z3057 127),(R Z4311 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5197 u84 84) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,Z6893,Z1082,Z1082⟩,⟨(R u108 Z2284 108),(R Z7766 u118 118),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3357⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5661,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1369,(R Z7051 u118 118),Z1369,Z1369⟩,(R u49 Z2610 49),Z3617⟩,⟨⟨(R u90 Z504 90),Z6067,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1545 90),Z7254,(R u90 Z1545 90),(R u90 Z1545 90)⟩,Z2855,Z3880⟩,⟨⟨(R u15 Z737 15),Z6725,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1943 38),(R (R Z7513 u24 24) u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u108 Z3117 108),(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z6945,Z1167,Z1167⟩,(R u112 (R u110 Z2386 110) 112),Z3454⟩,⟨⟨(R u79 Z335 79),(R (R Z5761 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1413,(R (R Z7089 u24 24) u88 88),Z1413,Z1413⟩,(R Z2670 u36 36),Z3699⟩,⟨⟨Z579,(R Z6226 u118 118),Z579,Z579⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z7310 u24 24) u88 88),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u113 Z2940 113),(R (R Z4010 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6749,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2040,(R (R (R Z7544 u24 24) u88 88) u118 118),Z2040,Z2040⟩,Z3177,(R (R (R Z4942 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5360 u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u90 Z1271 90),(R Z6975 u104 104),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u113 Z2530 113),Z3522⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5781 u36 36) u100 100),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1454,(R Z7155 u104 104),Z1454,Z1454⟩,(R u49 Z2717 49),Z3774⟩,⟨⟨(R u79 Z645 79),(R (R Z6390 u24 24) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7399 u24 24) u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R Z2990 u26 26),(R (R (R Z4214 u36 36) u84 84) u100 100)⟩,⟨⟨Z924,(R Z6791 u118 118),Z924,Z924⟩,⟨Z2146,Z7609,Z2146,Z2146⟩,(R u63 Z3234 63),(R (R Z5019 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19683 ok19683)
