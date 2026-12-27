import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s17710 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 981884780365135896) (lf 90119) (lf 90119)) (node (lf 101717107957911) (lf 122610311200776) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929278100447367282850) (lf 134148204068876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260743)) (node (node (lf 12013707411) (lf 85767544733724) (lf 12013707411) (lf 12013707411)) (node (lf 125907571875973) (lf 122607895019576) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 945853783786012708) (lf 1957999) (lf 1957999)) (lf 3441021)) (node (node (lf 10537353364) (lf 119852807913516) (lf 10537353364) (lf 10537353364)) (node (lf 1071978770998051014) (lf 91262015537160) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872528070710259417144) (lf 1098969576328986662) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 100066497314862)) (node (node (lf 24741897609229) (lf 1135007169977909302) (lf 24741897609229) (lf 24741897609229)) (node (lf 138003407855771) (lf 120953259130888) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105593) (lf 8117513256112264724548) (lf 2105593) (lf 2105593)) (lf 138551552344140))) (node (node (node (lf 7158066364012550996100) (lf 117653516156952) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 66524279119897) (lf 1004393986301149204) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892455) (lf 7748380189865518874644) (lf 1892455) (lf 1892455)) (lf 3293523)) (node (node (lf 810733704834072708) (lf 9298275991627431346204) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 118210990497927) (lf 1004413780731969604) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852679251) (lf 134148203708452) (lf 7852679251) (lf 7852679251)) (lf 107214597963800)) (node (node (lf 1826967) (lf 100063074762798) (lf 1826967) (lf 1826967)) (node (lf 1089990970752647314) (lf 118758396182536) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599003) (lf 1062947375842558002) (lf 16980599003) (lf 16980599003)) (lf 837768497676632116)) (node (node (lf 11142328850567594852366) (lf 1117002666804641864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725718605853) (lf 101158828146700) (lf 68725718605853) (lf 68725718605853)) (node (lf 3424537) (lf 8117513259410799607882) (lf 3424537) (lf 3424537)) (lf 1135024766928781398))) (node (node (node (lf 4764803079) (lf 138546787287064) (lf 4764803079) (lf 4764803079)) (node (lf 137451504287914) (lf 14965768228) (lf 137451504287914) (lf 137451504287914)) (node (lf 7584161865) (lf 8707773011286746021908) (lf 7584161865) (lf 7584161865)) (lf 3473761)) (node (node (lf 13745439023113) (lf 98961684070444) (lf 13745439023113) (lf 13745439023113)) (node (lf 14564270277) (lf 1062972121162809418) (lf 14564270277) (lf 14564270277)) (node (lf 68727597867061) (lf 1062960569982205988) (lf 68727597867061) (lf 68727597867061)) (lf 107212853379100)) (node (node (lf 1368103) (lf 98963563315252) (lf 1368103) (lf 1368103)) (node (lf 12618104422856248573974) (lf 891813885987192840) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224653533) (lf 882806689014251576) (lf 141304224653533) (lf 141304224653533)) (lf 107214598307894)) (node (node (lf 31339638579237) (lf 138546787385420) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826911) (lf 118758664650764) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 129756868477032) (lf 3375405) (lf 3375405)) (lf 85767544340504))) (node (node (node (lf 11476885643) (lf 85767007600668) (lf 11476885643) (lf 11476885643)) (node (lf 516143) (lf 1004418176765280294) (lf 516143) (lf 516143)) (node (lf 1941613) (lf 909818389160312868) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 12550627467) (lf 109957605818412) (lf 12550627467) (lf 12550627467)) (node (lf 51132458688581) (lf 2416017416) (lf 51132458688581) (lf 51132458688581)) (node (lf 8121147507) (lf 828753597881057318) (lf 8121147507) (lf 8121147507)) (lf 10939367468)) (node (node (lf 7046733833) (lf 900819986133090358) (lf 7046733833) (lf 7046733833)) (node (lf 14564376776) (lf 1062957271447273480) (lf 14564376776) (lf 14564376776)) (node (lf 2105567) (lf 1062960569982206012) (lf 2105567) (lf 2105567)) (lf 1116994973108994106)) (node (node (lf 93089501971846011145191444) (lf 138546787516512) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 106994141370981130044981282) (lf 990899676335603724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473719) (lf 100059182383128)))) (node (node (node (node (lf 1138821) (lf 102260219002904) (lf 1138821) (lf 1138821)) (node (lf 100617327796375) (lf 134148203995144) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258181) (lf 81367887282196) (lf 7047258181) (lf 7047258181)) (lf 3260747)) (node (node (lf 12013756563) (lf 1116978477548535836) (lf 12013756563) (lf 12013756563)) (node (lf 1026930679425286276) (lf 1004418177973239864) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943823) (lf 1062947375842476068) (lf 16040943823) (lf 16040943823)) (lf 3383707)) (node (node (lf 14765236372) (lf 117654187327532) (lf 14765236372) (lf 14765236372)) (node (lf 50033618231379) (lf 4026826760) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303956283577) (lf 1062942977796046890) (lf 141303956283577) (lf 141303956283577)) (lf 13086851118)) (node (node (lf 59926403964941) (lf 1116994970223116346) (lf 59926403964941) (lf 59926403964941)) (node (lf 9224371956933029675162) (lf 134148204068872) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 1062968272469459012) (lf 3285391) (lf 3285391)) (lf 113262784675918))) (node (node (node (lf 2483101701) (lf 136347495530520) (lf 2483101701) (lf 2483101701)) (node (lf 16711622837) (lf 1004410478975811604) (lf 16711622837) (lf 16711622837)) (node (lf 16040911047) (lf 801722104512135188) (lf 16040911047) (lf 16040911047)) (lf 3408215)) (node (node (lf 810733704834072708) (lf 5100650540) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7896134315035445444742) (lf 122608700686404) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255332435) (lf 118760409694244) (lf 8255332435) (lf 8255332435)) (lf 13086851096)) (node (node (lf 6509830169) (lf 6443073582) (lf 6509830169) (lf 6509830169)) (node (lf 51132995624981) (lf 93462515236872) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072701) (lf 972888582132416562) (lf 2072701) (lf 2072701)) (lf 107214464221236)) (node (node (lf 32439150206995) (lf 113256140750924) (lf 32439150206995) (lf 32439150206995)) (node (lf 68725987057741) (lf 14495809548) (lf 68725987057741) (lf 68725987057741)) (node (lf 3440927) (lf 8707854105766852788298) (lf 3440927) (lf 3440927)) (lf 1135026965952036954))) (node (node (node (lf 4765048839) (lf 119854284357656) (lf 4765048839) (lf 4765048839)) (node (lf 33539064504365) (lf 122609640030244) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315742763) (lf 990910675210174484) (lf 7315742763) (lf 7315742763)) (lf 3162467)) (node (node (lf 10330428900450345598984) (lf 98963563118636) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 58829174317131) (lf 122609640210514) (lf 58829174317131) (lf 58829174317131)) (node (lf 112434676557187077582389300) (lf 14496366628) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 89620667564060)) (node (node (lf 126456052375714) (lf 981883680853753908) (lf 126456052375714) (lf 126456052375714)) (node (lf 135804250415303) (lf 1062950674377408520) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606975708) (lf 990893080071340088) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 1135014320695902262)) (node (node (lf 64325524299827) (lf 113257214640206) (lf 64325524299827) (lf 64325524299827)) (node (lf 778319) (lf 882806686598234124) (lf 778319) (lf 778319)) (lf 3408175) (lf 1134992876326060056))) (node (node (node (lf 42334217805837) (lf 85768349777948) (lf 42334217805837) (lf 42334217805837)) (node (lf 565315) (lf 1099000915765919782) (lf 565315) (lf 565315)) (node (lf 68727060930637) (lf 1062940778772611108) (lf 68727060930637) (lf 68727060930637)) (lf 3277173)) (node (node (lf 1286173) (lf 113254932774956) (lf 1286173) (lf 1286173)) (node (lf 51132458688525) (lf 108856348868616) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986667575) (lf 7453367402570055188518) (lf 7986667575) (lf 7986667575)) (lf 13086916652)) (node (node (lf 1333122668064718856) (lf 100062001201206) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 16644776136) (lf 1098987168514752520) (lf 16644776136) (lf 16644776136)) (node (lf 2023663) (lf 134154915053628) (lf 2023663) (lf 2023663)) (lf 109956800512035)) (node (node (lf 134702322573461) (lf 14966128703) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876163) (lf 108858631045132) (lf 1876163) (lf 1876163)) (lf 3391803) (lf 7516569624)))) (node (node (node (node (lf 1138823) (lf 1135009369000722456) (lf 1138823) (lf 1138823)) (node (lf 1107986125593821334) (lf 122606955347980) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7315693605) (lf 118757188206612) (lf 7315693605) (lf 7315693605)) (lf 3408207)) (node (node (lf 29139004497941) (lf 85768350105628) (lf 29139004497941) (lf 29139004497941)) (node (lf 56630687899719) (lf 122609103093820) (lf 56630687899719) (lf 56630687899719)) (node (lf 70926084186217) (lf 990893079265738788) (lf 70926084186217) (lf 70926084186217)) (lf 3539327)) (node (node (lf 221207) (lf 138546787385388) (lf 221207) (lf 221207)) (node (lf 102158438020456222141603906) (lf 120952453365768) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153058410315284664) (lf 8707746001783609655338) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 13087014958)) (node (node (lf 59927477723149) (lf 109956800544840) (lf 59927477723149) (lf 59927477723149)) (node (lf 53332555817045) (lf 882786895388639244) (lf 53332555817045) (lf 53332555817045)) (node (lf 3244301) (lf 9003002007648207601732) (lf 3244301) (lf 3244301)) (lf 119859854393428))) (node (node (node (lf 4630618117) (lf 113256140750872) (lf 4630618117) (lf 4630618117)) (node (lf 67624059232299) (lf 122610043224084) (lf 67624059232299) (lf 67624059232299)) (node (lf 15503777959) (lf 81370840268820) (lf 15503777959) (lf 15503777959)) (lf 3391835)) (node (node (lf 5838675991) (lf 7516569644) (lf 5838675991) (lf 5838675991)) (node (lf 1646665) (lf 1004418178912763974) (lf 1646665) (lf 1646665)) (node (lf 16443662515) (lf 1098986069003108388) (lf 16443662515) (lf 16443662515)) (lf 136352529055768)) (node (node (lf 417827) (lf 136347495694382) (lf 417827) (lf 417827)) (node (lf 64327672045637) (lf 1062942977795899400) (lf 64327672045637) (lf 64327672045637)) (node (lf 68726792364093) (lf 990910677223440434) (lf 68726792364093) (lf 68726792364093)) (lf 878304194132918326)) (node (node (lf 102816619602099) (lf 6443139148) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995575837) (lf 765703198936973324) (lf 51132995575837) (lf 51132995575837)) (node (lf 3227941) (lf 9003074068540780544074) (lf 3227941) (lf 3227941)) (lf 136352529055856))) (node (node (node (lf 108862792450183) (lf 138546787385368) (lf 108862792450183) (lf 108862792450183)) (node (lf 68723570860077) (lf 129749620351012) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846266603) (lf 9003001981259928535060) (lf 16846266603) (lf 16846266603)) (lf 3244397)) (node (node (lf 6107127827) (lf 100061195714604) (lf 6107127827) (lf 6107127827)) (node (lf 50033081278475) (lf 14967046248) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104933028069) (lf 1062970465587003428) (lf 139104933028069) (lf 139104933028069)) (lf 1135014318951071772)) (node (node (lf 3825524773) (lf 9150566944242804670516) (lf 3825524773) (lf 3825524773)) (node (lf 118211661586583) (lf 6979813384) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056891) (lf 909834881834975292) (lf 1056891) (lf 1056891)) (lf 927848738104918074)) (node (node (lf 33538930286629) (lf 1135026961187029076) (lf 33538930286629) (lf 33538930286629)) (node (lf 1585337444088922204) (lf 107756703416332) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3522863) (lf 109955994976280))) (node (node (node (lf 81000834017453136196747268) (lf 85768349794332) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1614019) (lf 1004423674591936554) (lf 1614019) (lf 1614019)) (node (lf 110016824881924623630630956) (lf 118758664650788) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3424633)) (node (node (lf 51129237020685) (lf 6443073580) (lf 51129237020685) (lf 51129237020685)) (node (lf 59928551661581) (lf 6979420168) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577650871) (lf 9002893904764476096550) (lf 16577650871) (lf 16577650871)) (lf 10939531308)) (node (node (lf 58827831894059) (lf 927841586313281590) (lf 58827831894059) (lf 58827831894059)) (node (lf 67626072694859) (lf 1098989367538040840) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067577) (lf 972886384317087812) (lf 8658067577) (lf 8658067577)) (lf 109964249923656)) (node (node (lf 1499191) (lf 122606686879752) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 1098989367538040844) (lf 1892547) (lf 1892547)) (lf 3547567) (lf 98961147199512)))) (node (node (node (node (lf 1335435) (lf 109958679560216) (lf 1335435) (lf 1335435)) (node (lf 8120639543) (lf 122609640030220) (lf 8120639543) (lf 8120639543)) (node (lf 16443613413) (lf 1098959680723779604) (lf 16443613413) (lf 16443613413)) (lf 3162451)) (node (node (lf 83418980840614172431630340) (lf 85769423945756) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 98531217821732469624815622) (lf 14966128700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1657395039200723052) (lf 107756703416356) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 10939105304)) (node (node (lf 516111) (lf 98961684070446) (lf 516111) (lf 516111)) (node (lf 102158438020456222074355730) (lf 765703198936973320) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615675) (lf 828760191998033970) (lf 8389615675) (lf 8389615675)) (lf 136352529055790)) (node (node (lf 61026049810471) (lf 1135017065582264392) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133398294605) (lf 1062930883167813644) (lf 51133398294605) (lf 51133398294605)) (node (lf 3277077) (lf 909835983359918150) (lf 3277077) (lf 3277077)) (lf 138551552344148))) (node (node (node (lf 13221666949) (lf 119852807913496) (lf 13221666949) (lf 13221666949)) (node (lf 138001260109995) (lf 122606686879780) (lf 138001260109995) (lf 138001260109995)) (node (lf 8121032807) (lf 8117450179329202356244) (lf 8121032807) (lf 8121032807)) (lf 3318163)) (node (node (lf 12282159239) (lf 837768490630152236) (lf 12282159239) (lf 12282159239)) (node (lf 57729259970569) (lf 1004418179181199434) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846315699) (lf 1098987168514752548) (lf 16846315699) (lf 16846315699)) (lf 810737553593761820)) (node (node (lf 3557138469) (lf 927840484519936052) (lf 3557138469) (lf 3557138469)) (node (lf 12544308438262509879316) (lf 118759201587208) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139105067245805) (lf 1098976173398753330) (lf 139105067245805) (lf 139105067245805)) (lf 107214598209590)) (node (node (lf 8929061900174174208146) (lf 119853210615884) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16913244378) (lf 91266444738572) (lf 16913244378) (lf 16913244378)) (node (lf 3375401) (lf 9003002015344788996178) (lf 3375401) (lf 3375401)) (lf 85764859985944))) (node (node (node (lf 1138699) (lf 85764994334748) (lf 1138699) (lf 1138699)) (node (lf 68723570810909) (lf 1004403883113906214) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943787) (lf 801731996492808228) (lf 16040943787) (lf 16040943787)) (lf 3375473)) (node (node (lf 12550643867) (lf 1135007169977434156) (lf 12550643867) (lf 12550643867)) (node (lf 981897982089117834) (lf 1099000919389798492) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9298276040563618513076) (lf 1099008059235991588) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 102265520603180)) (node (node (lf 7046897703) (lf 1116991671688364084) (lf 7046897703) (lf 7046897703)) (node (lf 9076798002144061472918) (lf 945863679390810120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138689183988937637950) (lf 1062957271447273532) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 102265520914490)) (node (node (lf 33538661720085) (lf 119854284406874) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585337444088922144) (lf 129749620326412) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3375413) (lf 6442811416))) (node (node (node (lf 5570207763) (lf 837755299040804892) (lf 5570207763) (lf 5570207763)) (node (lf 46734412161093) (lf 1004410480989077554) (lf 46734412161093) (lf 46734412161093)) (node (lf 138554371817700) (lf 97860561813540) (lf 138554371817700) (lf 138554371817700)) (lf 3187075)) (node (node (lf 85837127663781805736280076) (lf 113256140750892) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12322920488879339913230) (lf 747678904554258440) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528306077753) (lf 118758396723238) (lf 66528306077753) (lf 66528306077753)) (lf 136350381572140)) (node (node (lf 128654337392778) (lf 100063075106870) (lf 128654337392778) (lf 128654337392778)) (node (lf 121510733439179) (lf 120960775323656) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034785) (lf 909834883848290372) (lf 8658034785) (lf 8658034785)) (lf 119859854393420)) (node (node (lf 93696104730989123407855654) (lf 122608834625544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925283) (lf 129756868476940) (lf 1925283) (lf 1925283)) (lf 3293509) (lf 1116991671687872536))))) (node (node (node (node (node (lf 155659) (lf 100062001020952) (lf 155659) (lf 155659)) (node (lf 135802102669491) (lf 14966128648) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876069) (lf 1099008059235991564) (lf 1876069) (lf 1876069)) (lf 3424585)) (node (node (lf 14161191059) (lf 981870486714155036) (lf 14161191059) (lf 14161191059)) (node (lf 125357748953282) (lf 1004410481391730744) (lf 125357748953282) (lf 125357748953282)) (node (lf 7584211023) (lf 118759201587236) (lf 7584211023) (lf 7584211023)) (lf 3473789)) (node (node (lf 120956816408724) (lf 6443139116) (lf 120956816408724) (lf 120956816408724)) (node (lf 1695945) (lf 93461307228168) (lf 1695945) (lf 1695945)) (node (lf 13872528070710125199416) (lf 8707691958588081111082) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 107214597963822)) (node (node (lf 59926403964965) (lf 900822185156345914) (lf 59926403964965) (lf 59926403964965)) (node (lf 138003407790235) (lf 1062970465587003400) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162371) (lf 945863680867319876) (lf 3162371) (lf 3162371)) (lf 113262784577614))) (node (node (node (lf 1089541) (lf 119852807847960) (lf 1089541) (lf 1089541)) (node (lf 8120639513) (lf 1004396185324437524) (lf 8120639513) (lf 8120639513)) (node (lf 7047274567) (lf 9002758786880050085908) (lf 7047274567) (lf 7047274567)) (lf 3342675)) (node (node (lf 85771907383428) (lf 98959536537644) (lf 85771907383428) (lf 85771907383428)) (node (lf 127008023109831) (lf 1004418178778546244) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852679219) (lf 891820483057057828) (lf 7852679219) (lf 7852679219)) (lf 102265520603160)) (node (node (lf 14899429526) (lf 102261024309294) (lf 14899429526) (lf 14899429526)) (node (lf 8929206034056095482002) (lf 990883183660941320) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 1098976173398392882) (lf 16980598971) (lf 16980598971)) (lf 900827139937992756)) (node (node (lf 11142328850567594819598) (lf 1135017065582559304) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332555767885) (lf 4026826764) (lf 53332555767885) (lf 53332555767885)) (node (lf 3490073) (lf 945866979402203210) (lf 3490073) (lf 3490073)) (lf 119859854442586))) (node (node (node (lf 2617368583) (lf 981902372551442456) (lf 2617368583) (lf 2617368583)) (node (lf 137451504287898) (lf 122608700391460) (lf 137451504287898) (lf 137451504287898)) (node (lf 8121032777) (lf 972892978165727252) (lf 8121032777) (lf 8121032777)) (lf 3490145)) (node (node (lf 10330320810210796666888) (lf 963869282075574316) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 118760746303684) (lf 1099000918181838922) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528305913909) (lf 1098989367538040868) (lf 66528305913909) (lf 66528305913909)) (lf 963877533110681628)) (node (node (lf 3691372583) (lf 1116991671688069172) (lf 3691372583) (lf 3691372583)) (node (lf 119311441748167) (lf 118759604289544) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664527069) (lf 8707746009480191049784) (lf 139104664527069) (lf 139104664527069)) (lf 100066497790006)) (node (node (lf 64325255864371) (lf 136347495825484) (lf 64325255864371) (lf 64325255864371)) (node (lf 794719) (lf 1062942977795899404) (lf 794719) (lf 794719)) (node (lf 3391789) (lf 1098999263142936668) (lf 3391789) (lf 3391789)) (lf 981870486713761816))) (node (node (node (lf 13624369291) (lf 927827290380140572) (lf 13624369291) (lf 13624369291)) (node (lf 2105529) (lf 122610043371558) (lf 2105529) (lf 2105529)) (node (lf 68726792478797) (lf 118758396182564) (lf 68726792478797) (lf 68726792478797)) (lf 3506545)) (node (node (lf 14698111115) (lf 109958679560236) (lf 14698111115) (lf 14698111115)) (node (lf 59928551710789) (lf 91262015340552) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147495) (lf 882796790993616934) (lf 8121147495) (lf 8121147495)) (lf 113260637044780)) (node (node (lf 7046897673) (lf 900819987475267638) (lf 7046897673) (lf 7046897673)) (node (lf 16644776150) (lf 1098986069003108360) (lf 16644776150) (lf 16644776150)) (node (lf 2056439) (lf 120960775323708) (lf 2056439) (lf 2056439)) (lf 1116999922454822970)) (node (node (lf 93091568025198314593337380) (lf 1135043453861691488) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1892581) (lf 107759119400972) (lf 1892581) (lf 1892581)) (lf 3506487) (lf 113254932529176)))) (node (node (node (node (lf 1204357) (lf 102261024309272) (lf 1204357) (lf 1204357)) (node (lf 1107986675685277862) (lf 134155384815624) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7047258149) (lf 882786895388770324) (lf 7047258149) (lf 7047258149)) (lf 3293515)) (node (node (lf 14161240211) (lf 7896134290838605381660) (lf 14161240211) (lf 14161240211)) (node (lf 125357547602052) (lf 122607895380024) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911055) (lf 1098976173398310948) (lf 16040911055) (lf 16040911055)) (lf 3408255)) (node (node (lf 270363) (lf 119853210615852) (lf 270363) (lf 270363)) (node (lf 63227757764691) (lf 107756703219720) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905641107641) (lf 7305793452179133595690) (lf 136905641107641) (lf 136905641107641)) (lf 113262784528430)) (node (node (lf 33538124849165) (lf 1135009369001033786) (lf 33538124849165) (lf 33538124849165)) (node (lf 9224371956933029609626) (lf 1099008059235991560) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 1098997069488488516) (lf 3293443) (lf 3293443)) (lf 113262784806990))) (node (node (node (lf 4630585349) (lf 138546787221528) (lf 4630585349) (lf 4630585349)) (node (lf 136351858475188) (lf 1004411578487455764) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040911015) (lf 9002812830075578630164) (lf 16040911015) (lf 16040911015)) (lf 3424599)) (node (node (lf 98966516703364) (lf 113254932529196) (lf 98966516703364) (lf 98966516703364)) (node (lf 8486430125394151096454) (lf 1062972120760156228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255332403) (lf 990899676335603748) (lf 8255332403) (lf 8255332403)) (lf 10939432984)) (node (node (lf 303139) (lf 136347495530542) (lf 303139) (lf 303139)) (node (lf 64327135158341) (lf 882798990016725000) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329366109) (lf 909824988243640370) (lf 68727329366109) (lf 68727329366109)) (lf 1135006073083625524)) (node (node (lf 63225878454323) (lf 1117005965339246668) (lf 63225878454323) (lf 63225878454323)) (node (lf 53332555702301) (lf 6979616780) (lf 53332555702301) (lf 53332555702301)) (node (lf 3490079) (lf 9003002010946742485066) (lf 3490079) (lf 3490079)) (lf 13087146080))) (node (node (node (lf 11208417415) (lf 1135026961187029016) (lf 11208417415) (lf 11208417415)) (node (lf 33539064504349) (lf 14967046180) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449960523) (lf 118757188763668) (lf 7449960523) (lf 7449960523)) (lf 3195235)) (node (node (lf 10330428900450345582600) (lf 1116991671687872556) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 58829979623499) (lf 1062972121699680338) (lf 58829979623499) (lf 58829979623499)) (node (lf 112434528969722038816768052) (lf 129756868476964) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 107212853608476)) (node (node (lf 126455045701766) (lf 98962489638964) (lf 126455045701766) (lf 126455045701766)) (node (lf 119311441649815) (lf 107756703416328) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606910172) (lf 8707854095871248138296) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 900827140340645946)) (node (node (lf 29140480991253) (lf 1117005965339394126) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827035) (lf 909828284765110284) (lf 1827035) (lf 1827035)) (lf 3440943) (lf 3087368216))) (node (node (node (lf 9887652997285959254020) (lf 85769423519772) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 581699) (lf 1004400584847409194) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 1098969576328445988) (lf 68727060930605) (lf 68727060930605)) (lf 3309941)) (node (node (lf 15944730714125) (lf 5637767212) (lf 15944730714125) (lf 15944730714125)) (node (lf 59928551710733) (lf 111055640559624) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712130775) (lf 7748515307749944885286) (lf 16712130775) (lf 16712130775)) (lf 117658683621420)) (node (node (lf 1400875) (lf 100063074943030) (lf 1400875) (lf 1400875)) (node (lf 1794139) (lf 118760812396552) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 1062970465587003452) (lf 2023647) (lf 2023647)) (lf 109964249694280)) (node (node (lf 134702591025301) (lf 14965374984) (lf 134702591025301) (lf 134702591025301)) (node (lf 1876131) (lf 990902974870536204) (lf 1876131) (lf 1876131)) (lf 3440955) (lf 136347495284760)))) (node (node (node (node (lf 1204359) (lf 109956263641112) (lf 1204359) (lf 1204359)) (node (lf 1515577) (lf 122607894986764) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 990873288056274964) (lf 7852564549) (lf 7852564549)) (lf 3440975)) (node (node (lf 46731190542357) (lf 1116978477548601372) (lf 46731190542357) (lf 46731190542357)) (node (lf 47833655336967) (lf 122609640030268) (lf 47833655336967) (lf 47833655336967)) (node (lf 13577380161132323242088) (lf 101162049536036) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 10939293740)) (node (node (lf 221199) (lf 136347495825452) (lf 221199) (lf 221199)) (node (lf 102157552558725185994768402) (lf 6979616776) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153058410315055288) (lf 891806191687614506) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 10939662382)) (node (node (lf 11068532865973856059428) (lf 981894675969966152) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 53332555817037) (lf 909808493555515404) (lf 53332555817037) (lf 53332555817037)) (node (lf 3293453) (lf 1062957271447568452) (lf 3293453) (lf 3293453)) (lf 13087014996))) (node (node (node (lf 2483200005) (lf 113257214492696) (lf 2483200005) (lf 2483200005)) (node (lf 67623924949035) (lf 1004423673115541524) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108016365720617126) (lf 1098959680723976212) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440987)) (node (node (lf 5838659603) (lf 136347495284780) (lf 5838659603) (lf 5838659603)) (node (lf 57729259987013) (lf 122610043633734) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577880275) (lf 118760543928356) (lf 16577880275) (lf 16577880275)) (lf 89620667007004)) (node (node (lf 1368227) (lf 136347495825454) (lf 1368227) (lf 1368227)) (node (lf 64327672045589) (lf 882803388063301640) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658419804) (lf 118759202029618) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 900827140072210486)) (node (node (lf 133603213631667) (lf 136347495596108) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718556701) (lf 91263491948556) (lf 68725718556701) (lf 68725718556701)) (node (lf 3260709) (lf 1098997070428012626) (lf 3260709) (lf 3260709)) (lf 138549404860528))) (node (node (node (lf 1677795335) (lf 136347495825432) (lf 1677795335) (lf 1677795335)) (node (lf 68723570860061) (lf 129749620613156) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726091) (lf 1062930883168501780) (lf 15906726091) (lf 15906726091)) (lf 3309933)) (node (node (lf 6107389979) (lf 100062001020972) (lf 6107389979) (lf 6107389979)) (node (lf 99740291179273090748661770) (lf 134155385634932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104933028021) (lf 1098999263142838308) (lf 139104933028021) (lf 139104933028021)) (lf 10939121708)) (node (node (lf 2617548809) (lf 98963563479092) (lf 2617548809) (lf 2617548809)) (node (lf 135804116066455) (lf 129749620326408) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056887) (lf 118760409694268) (lf 1056887) (lf 1056887)) (lf 107214866645050)) (node (node (lf 33538930286613) (lf 136347495694420) (lf 33538930286613) (lf 33538930286613)) (node (lf 1585320401457348640) (lf 111055640952844) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3162419) (lf 5100634136))) (node (node (node (lf 5301985295) (lf 1134992876326207516) (lf 5301985295) (lf 5301985295)) (node (lf 1630403) (lf 1062972119015325738) (lf 1630403) (lf 1630403)) (node (lf 110016382146554406048989228) (lf 93465468026916) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3449251)) (node (node (lf 51131384569877) (lf 7516815404) (lf 51131384569877) (lf 51131384569877)) (node (lf 59929625468941) (lf 129749619933192) (lf 59929625468941) (lf 59929625468941)) (node (lf 2039929) (lf 972888581327110182) (lf 2039929) (lf 2039929)) (lf 13087014956)) (node (node (lf 90068884532266470469812234) (lf 963870383332311094) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033349713947) (lf 118761349333000) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658067569) (lf 8707755023276515573828) (lf 8658067569) (lf 8658067569)) (lf 5637767203)) (node (node (lf 30239992635415) (lf 122607894986760) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892515) (lf 115455700910092) (lf 1892515) (lf 1892515)) (lf 3178821) (lf 98961684070424)))) (node (node (node (node (lf 1597579) (lf 1117002666804314136) (lf 1597579) (lf 1597579)) (node (lf 66524279136281) (lf 14966128652) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906676933) (lf 6567788569145960087572) (lf 15906676933) (lf 15906676933)) (lf 3195219)) (node (node (lf 83418980840616371454885892) (lf 1116978477548699676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 98531217821735768159698950) (lf 129757338239036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657395039200723048) (lf 14496006180) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 13086588952)) (node (node (lf 86441664369572614215221262) (lf 98962489376814) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1089990970954113218) (lf 828753594659684360) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255135803) (lf 9002839868166017318962) (lf 8255135803) (lf 8255135803)) (lf 138549404860462)) (node (node (lf 61026049810447) (lf 981894675970031688) (lf 61026049810447) (lf 61026049810447)) (node (lf 68725718605909) (lf 1098959680723648524) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293461) (lf 118760544206918) (lf 3293461) (lf 3293461)) (lf 117660831187030))) (node (node (node (lf 13154549893) (lf 6443139096) (lf 13154549893) (lf 13154549893)) (node (lf 138001260109979) (lf 122606955348004) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274569) (lf 882786897804951572) (lf 7047274569) (lf 7047274569)) (lf 3375457)) (node (node (lf 14429642887) (lf 900818886352863276) (lf 14429642887) (lf 14429642887)) (node (lf 1477237857281687560) (lf 122610043666506) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16309182643) (lf 118760812396580) (lf 16309182643) (lf 16309182643)) (lf 819744752848519196)) (node (node (lf 3557072901) (lf 98961684267060) (lf 3557072901) (lf 3557072901)) (node (lf 1761367) (lf 990889780730806280) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 1062950674377441336) (lf 139105067245789) (lf 139105067245789)) (lf 963877534855512118)) (node (node (lf 8929061901273685835922) (lf 1135026961187029068) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832844956) (lf 828755793682972684) (lf 14832844956) (lf 14832844956)) (node (lf 3424553) (lf 1098993765584797778) (lf 3424553) (lf 3424553)) (lf 819740897712504856))) (node (node (node (lf 2885787659) (lf 810733698323677212) (lf 2885787659) (lf 2885787659)) (node (lf 68723570745373) (lf 122606687060006) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846250187) (lf 828753594659684388) (lf 16846250187) (lf 16846250187)) (lf 3408241)) (node (node (lf 14698127515) (lf 102261024309292) (lf 14698127515) (lf 14698127515)) (node (lf 1053955576127045770) (lf 129757338239080) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1117027414004498612) (lf 765703200144965670) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 107214866432044)) (node (node (lf 7046750217) (lf 1135006070466281524) (lf 7046750217) (lf 7046750217)) (node (lf 9076798001593970114710) (lf 118760409694216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 108858631045180) (lf 2105595) (lf 2105595)) (lf 107214866743354)) (node (node (lf 64325524299813) (lf 1117012562409160794) (lf 64325524299813) (lf 64325524299813)) (node (lf 843877) (lf 891820483057057804) (lf 843877) (lf 843877)) (lf 3506485) (lf 7516553240))) (node (node (node (lf 5570453523) (lf 900805692481929244) (lf 5570453523) (lf 5570453523)) (node (lf 97926681079912863791333380) (lf 1004413779524010034) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906717924) (lf 882803388063301668) (lf 15906717924) (lf 15906717924)) (lf 3375485)) (node (node (lf 85837127663780156267462668) (lf 113257214492716) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13893198023) (lf 81367887151112) (lf 13893198023) (lf 13893198023)) (node (lf 113643749955258445950943288) (lf 1062968270456193062) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 136352529055788)) (node (node (lf 1053944578863022218) (lf 1116992771199860790) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510733439131) (lf 14496366600) (lf 121510733439131) (lf 121510733439131)) (node (lf 8657969249) (lf 8707773037675025088580) (lf 8657969249) (lf 8657969249)) (lf 13087014988)) (node (node (lf 93696104730989123407855638) (lf 122609103093768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990851) (lf 120953259130892) (lf 1990851) (lf 1990851)) (lf 3342661) (lf 100060658843672))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 100063074762776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101717107859607) (lf 129757338238984) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315726437) (lf 747678904554389524) (lf 7315726437) (lf 7315726437)) (lf 3162443)) (node (node (lf 12013723795) (lf 85768350040092) (lf 12013723795) (lf 12013723795)) (node (lf 109964384813188) (lf 1004411580903374904) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584210991) (lf 990889780730806308) (lf 7584210991) (lf 7584210991)) (lf 3506557)) (node (node (lf 120956816408724) (lf 136347495596076) (lf 120956816408724) (lf 120956816408724)) (node (lf 1687752) (lf 97859890610184) (lf 1687752) (lf 1687752)) (node (lf 136905775554745) (lf 118758664798250) (lf 136905775554745) (lf 136905775554745)) (lf 102265520603182)) (node (node (lf 33538124898317) (lf 102261024456762) (lf 33538124898317) (lf 33538124898317)) (node (lf 9224371956933029675210) (lf 1098999263142838280) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 990910678431400004) (lf 3187075) (lf 3187075)) (lf 963883583041880142))) (node (node (node (lf 872488965) (lf 6443073560) (lf 872488965) (lf 872488965)) (node (lf 12416639157) (lf 1004400583371014164) (lf 12416639157) (lf 12416639157)) (node (lf 7047274535) (lf 801722101559345172) (lf 7047274535) (lf 7047274535)) (lf 3424597)) (node (node (lf 98966516703378) (lf 100059182383148) (lf 98966516703378) (lf 98966516703378)) (node (lf 118211393151111) (lf 122610043617348) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986896979) (lf 909834881834975268) (lf 7986896979) (lf 7986896979)) (lf 107214866432024)) (node (node (lf 2214830105) (lf 109956263641134) (lf 2214830105) (lf 2214830105)) (node (lf 51132995625029) (lf 91266444738568) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846119099) (lf 882803390479368242) (lf 16846119099) (lf 16846119099)) (lf 107214463991860)) (node (node (lf 1466419) (lf 113255335444556) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 107756703219724) (lf 68725987057749) (lf 68725987057749)) (node (lf 3391773) (lf 118760812642378) (lf 3391773) (lf 3391773)) (lf 119859854573658))) (node (node (node (lf 4764852231) (lf 117654187327512) (lf 4764852231) (lf 4764852231)) (node (lf 137451504222362) (lf 122608834625572) (lf 137451504222362) (lf 137451504222362)) (node (lf 1925227) (lf 8117513229723985657876) (lf 1925227) (lf 1925227)) (lf 3514795)) (node (node (lf 10330428900450345598996) (lf 981883680853491756) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1663051) (lf 122610043732050) (lf 1663051) (lf 1663051)) (node (lf 68727329169461) (lf 990907372917112868) (lf 68727329169461) (lf 68727329169461)) (lf 981891931620196380)) (node (node (lf 6912598055) (lf 8043708256622689763380) (lf 6912598055) (lf 6912598055)) (node (lf 135804250415315) (lf 990893079265738760) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445872513900345131228) (lf 8707773031077955321912) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 107214598438966)) (node (node (lf 33538661834789) (lf 1135043453861691468) (lf 33538661834789) (lf 33538661834789)) (node (lf 778331) (lf 882803388063301644) (lf 778331) (lf 778331)) (node (lf 3522861) (lf 9003074078436385194076) (lf 3522861) (lf 3522861)) (lf 85768349646872))) (node (node (node (lf 13624500363) (lf 85767544471580) (lf 13624500363) (lf 13624500363)) (node (lf 2097336) (lf 1004423674323501094) (lf 2097336) (lf 2097336)) (node (lf 68726792478765) (lf 990883183660941348) (lf 68726792478765) (lf 68726792478765)) (lf 3539313)) (node (node (lf 14698373275) (lf 1117002666804314156) (lf 14698373275) (lf 14698373275)) (node (lf 42336231399437) (lf 93461307031560) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 91266444918822) (lf 8121147479) (lf 8121147479)) (lf 113262784528428)) (node (node (lf 1333096278577676296) (lf 900819988549009462) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 136354006221000) (lf 118760543928328) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056431) (lf 14496366652) (lf 2056431) (lf 2056431)) (lf 1135009371618508858)) (node (node (lf 101716973740181) (lf 1135043453861691504) (lf 101716973740181) (lf 101716973740181)) (node (lf 1925349) (lf 1062957271447273484) (lf 1925349) (lf 1925349)) (lf 3522871) (lf 5637521432)))) (node (node (node (node (lf 1335429) (lf 102262098051096) (lf 1335429) (lf 1335429)) (node (lf 1107986675685277846) (lf 122605478772748) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 7852630117) (lf 891794094777729044) (lf 7852630117) (lf 7852630117)) (lf 3342667)) (node (node (lf 14161436819) (lf 927827291588378652) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 122608700391484) (lf 1630279) (lf 1630279)) (node (lf 131407344877774) (lf 101159096746020) (lf 131407344877774) (lf 131407344877774)) (lf 3441023)) (node (node (lf 270359) (lf 7516979244) (lf 270359) (lf 270359)) (node (lf 63228026216531) (lf 108856349065224) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303956054201) (lf 7453367404769078444074) (lf 141303956054201) (lf 141303956054201)) (lf 10939433006)) (node (node (lf 59927477723173) (lf 1116994970223247418) (lf 59927477723173) (lf 59927477723173)) (node (lf 9224371956382669815962) (lf 81366276538380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 990899677141106756) (lf 3318163) (lf 3318163)) (lf 1117005970372755534))) (node (node (node (lf 1409392645) (lf 113255335444504) (lf 1409392645) (lf 1409392645)) (node (lf 1531963) (lf 1004413777510744084) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 118757188403220) (lf 16577781959) (lf 16577781959)) (lf 3490135)) (node (node (lf 1237015) (lf 5637521452) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 1099000917779185732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7718199347) (lf 107759119400996) (lf 7718199347) (lf 7718199347)) (lf 13086916632)) (node (node (lf 319523) (lf 1117005965339246638) (lf 319523) (lf 319523)) (node (lf 46734814781461) (lf 891806189405683720) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329366077) (lf 972892980178993202) (lf 68727329366077) (lf 68727329366077)) (lf 1135014320561684532)) (node (node (lf 92487031301390908245950482) (lf 117653516222540) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057693) (lf 129749620129804) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522847) (lf 1062960569982451786) (lf 3522847) (lf 3522847)) (lf 136352529055840))) (node (node (node (lf 13355901063) (lf 7516979224) (lf 13355901063) (lf 13355901063)) (node (lf 68723570860085) (lf 122610311200804) (lf 68723570860085) (lf 68723570860085)) (node (lf 7181262891) (lf 1098997066267262996) (lf 7181262891) (lf 7181262891)) (lf 3260771)) (node (node (lf 3959660571) (lf 900819985864507436) (lf 3959660571) (lf 3959660571)) (node (lf 50032947060747) (lf 1099000918718709842) (lf 50032947060747) (lf 50032947060747)) (node (lf 112434676543674628493180980) (lf 134154915053604) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1116982328255512604)) (node (node (lf 1035927981061849222) (lf 98963563380788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804250415255) (lf 108856349261832) (lf 135804250415255) (lf 135804250415255)) (node (lf 1139548161054703836) (lf 1062950674377801784) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 102265520750650)) (node (node (lf 64324987412517) (lf 1117005965339525198) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827031) (lf 101162049536012) (lf 1827031) (lf 1827031)) (lf 3457327) (lf 98959536521240))) (node (node (node (lf 9887797112474035109892) (lf 1116978477548273692) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 614467) (lf 122606955495466) (lf 614467) (lf 614467)) (node (lf 62129722466349) (lf 828755793682972708) (lf 62129722466349) (lf 62129722466349)) (lf 3252619)) (node (node (lf 18143888187405) (lf 117653516156972) (lf 18143888187405) (lf 18143888187405)) (node (lf 59929625468997) (lf 14495612936) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712130743) (lf 882796793409601574) (lf 16712130743) (lf 16712130743)) (lf 119857706909740)) (node (node (lf 32438747504683) (lf 1116992771199696950) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133398278219) (lf 111057654333448) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 129749620686908) (lf 1958111) (lf 1958111)) (lf 963880284506996808)) (node (node (lf 134152768102578) (lf 122605478772744) (lf 134152768102578) (lf 134152768102578)) (node (lf 1925351) (lf 111057654333452) (lf 1925351) (lf 1925351)) (lf 3522875) (lf 138546786975768)))) (node (node (node (node (lf 1597575) (lf 109956800512024) (lf 1597575) (lf 1597575)) (node (lf 3825655861) (lf 122608700391436) (lf 3825655861) (lf 3825655861)) (node (lf 7852564517) (lf 81370840072212) (lf 7852564517) (lf 7852564517)) (lf 3457359)) (node (node (lf 46730922074117) (lf 981870487116922908) (lf 46730922074117) (lf 46730922074117)) (node (lf 47834057990151) (lf 14967046204) (lf 47834057990151) (lf 47834057990151)) (node (lf 13577380161132323242088) (lf 1062950674377408548) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 109964249595939)) (node (node (lf 188431) (lf 1135043453861691436) (lf 188431) (lf 188431)) (node (lf 102158438002440724053245970) (lf 129749620129800) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2056315) (lf 1062968270724628522) (lf 2056315) (lf 2056315)) (lf 13087146030)) (node (node (lf 11068532865973856010252) (lf 109958679593032) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 68725987057755) (lf 118757188075532) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326221) (lf 1098986069003403332) (lf 3326221) (lf 3326221)) (lf 13087146068))) (node (node (node (lf 4630683653) (lf 1117005965339246616) (lf 4630683653) (lf 4630683653)) (node (lf 94905178124558541550600218) (lf 122605479460884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7584161895) (lf 7453367392674450538516) (lf 7584161895) (lf 7584161895)) (lf 3473755)) (node (node (lf 5838921751) (lf 138546786975788) (lf 5838921751) (lf 5838921751)) (node (lf 40136939708425) (lf 1004423676470984774) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880243) (lf 990900775847247908) (lf 16577880243) (lf 16577880243)) (lf 89620667023388)) (node (node (lf 1400995) (lf 837768493180338228) (lf 1400995) (lf 1400995)) (node (lf 64327135043605) (lf 909824986230177800) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658288700) (lf 1098997068280528946) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 107214598144054)) (node (node (lf 6863008549520194945170) (lf 138546787287116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725718491165) (lf 882796790993436684) (lf 68725718491165) (lf 68725718491165)) (node (lf 3309861) (lf 990907373722501202) (lf 3309861) (lf 3309861)) (lf 138551552344176))) (node (node (node (lf 40133852209159) (lf 138546787516440) (lf 40133852209159) (lf 40133852209159)) (node (lf 33538661785629) (lf 129757338239012) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906726059) (lf 1098959680724336660) (lf 15906726059) (lf 15906726059)) (lf 3342701)) (node (node (lf 10537361555) (lf 100063074762796) (lf 10537361555) (lf 10537361555)) (node (lf 99740291233316286277107722) (lf 122610311299164) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104664461493) (lf 129749620686884) (lf 139104664461493) (lf 139104664461493)) (lf 98966985670700)) (node (node (lf 7046750245) (lf 1116991671688233012) (lf 7046750245) (lf 7046750245)) (node (lf 9076798002144061571270) (lf 134148203708424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056879) (lf 990899676335603772) (lf 1056879) (lf 1056879)) (lf 963877535123947578)) (node (node (lf 64325524332597) (lf 138546787516500) (lf 64325524332597) (lf 64325524332597)) (node (lf 12987084341976450695200) (lf 14496006156) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3277107) (lf 113254932512792))) (node (node (node (lf 1204243) (lf 7379508363183486566428) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 1099000916034355242) (lf 1663171) (lf 1663171)) (node (lf 110016824868412175078228012) (lf 1062942977795899428) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3506553)) (node (node (lf 51131384569869) (lf 136347495530540) (lf 51131384569869) (lf 51131384569869)) (node (lf 1695823) (lf 134148203315208) (lf 1695823) (lf 1695823)) (node (lf 66528440393833) (lf 909818391173873702) (lf 66528440393833) (lf 66528440393833)) (lf 10939662380)) (node (node (lf 102266058326154) (lf 981884780768084022) (lf 102266058326154) (lf 102266058326154)) (node (lf 104576584825608357357961242) (lf 990907372917112840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067553) (lf 9002902928456405270596) (lf 8658067553) (lf 8658067553)) (lf 13086916684)) (node (node (lf 65424633258023) (lf 14965768200) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 120960775323660) (lf 1990891) (lf 1990891)) (lf 3227973) (lf 98962489376792)))) (node (node (node (node (lf 1335443) (lf 113254932774936) (lf 1335443) (lf 1335443)) (node (lf 3825639449) (lf 129757338238988) (lf 3825639449) (lf 3825639449)) (node (lf 16443547845) (lf 747678906030800916) (lf 16443547845) (lf 16443547845)) (lf 3227987)) (node (node (lf 99516339626131) (lf 1134992876326617116) (lf 99516339626131) (lf 99516339626131)) (node (lf 127007486189767) (lf 134155384815676) (lf 127007486189767) (lf 127007486189767)) (node (lf 1657395039200706664) (lf 6979813412) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 10939121688)) (node (node (lf 1269911) (lf 1116991671687872558) (lf 1269911) (lf 1269911)) (node (lf 981902380672499858) (lf 91263491948552) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599027) (lf 118759201669170) (lf 16980599027) (lf 16980599027)) (lf 138551552344110)) (node (node (lf 11142112669538808283150) (lf 109958679756872) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133398294557) (lf 91262015537164) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326229) (lf 1062958370959196230) (lf 3326229) (lf 3326229)) (lf 117660831318102))) (node (node (node (lf 1105927) (lf 7516880920) (lf 1105927) (lf 1105927)) (node (lf 138001260044443) (lf 122607492284452) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642313) (lf 8707745989688981749780) (lf 66528037642313) (lf 66528037642313)) (lf 3408225)) (node (node (lf 14429905047) (lf 98961147199532) (lf 14429905047) (lf 14429905047)) (node (lf 13490512069) (lf 1004423676739420234) (lf 13490512069) (lf 13490512069)) (node (lf 2007157) (lf 990902974870536228) (lf 2007157) (lf 2007157)) (lf 878301993364799516)) (node (node (lf 6778429477) (lf 981883680853688372) (lf 6778429477) (lf 6778429477)) (node (lf 12618104422856248672326) (lf 1098976173398310920) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139105067180253) (lf 1098979471933276216) (lf 139105067180253) (lf 139105067180253)) (lf 981884785264377910)) (node (node (lf 1482805) (lf 7516979276) (lf 1482805) (lf 1482805)) (node (lf 138553297944732) (lf 93462515236876) (lf 138553297944732) (lf 138553297944732)) (node (lf 3522857) (lf 120960775422044) (lf 3522857) (lf 3522857)) (lf 85767007469592))) (node (node (node (lf 5033271307) (lf 819740897712635932) (lf 5033271307) (lf 5033271307)) (node (lf 516155) (lf 1004410480183771174) (lf 516155) (lf 516155)) (node (lf 16846250155) (lf 91263491948580) (lf 16846250155) (lf 16846250155)) (lf 3441009)) (node (node (lf 12550627475) (lf 102262098051116) (lf 12550627475) (lf 12550627475)) (node (lf 1053962173196812426) (lf 134155384815720) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135041812513980596) (lf 765703203097755686) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 109962102112300)) (node (node (lf 3825508361) (lf 837769592691966006) (lf 3825508361) (lf 3825508361)) (node (lf 136903762043081) (lf 990899676335603720) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105591) (lf 990902974870536252) (lf 2105591) (lf 2105591)) (lf 102265521045562)) (node (node (lf 64325524299797) (lf 1135026961187078234) (lf 64325524299797) (lf 64325524299797)) (node (lf 942183) (lf 909834881834975244) (lf 942183) (lf 942183)) (lf 3359031) (lf 136347495268376))) (node (node (node (lf 10134659219) (lf 900805694897848348) (lf 10134659219) (lf 10134659219)) (node (lf 97926681115941660810297348) (lf 122607492726834) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16913375466) (lf 891810587452260388) (lf 16913375466) (lf 16913375466)) (lf 3391869)) (node (node (lf 85837127663781805736230924) (lf 1117005965339246636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16040714443) (lf 1062930883167813640) (lf 16040714443) (lf 16040714443)) (node (lf 13872528070710259515448) (lf 990883184466690086) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 138549404860460)) (node (node (lf 1053944578863022218) (lf 1135007169977778230) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 138003542139083) (lf 129756868476936) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050873) (lf 9002920942854914785348) (lf 17249050873) (lf 17249050873)) (lf 13087146060)) (node (node (lf 93696104730989123407757334) (lf 122609640030216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990819) (lf 1062970465587003404) (lf 1990819) (lf 1990819)) (lf 3162439) (lf 927841584031383576))))) (node (node (node (node (node (lf 1106053) (lf 1116992771199516696) (lf 1106053) (lf 1106053)) (node (lf 135802102669479) (lf 134148203733000) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852597349) (lf 801722100888141844) (lf 7852597349) (lf 7852597349)) (lf 3244363)) (node (node (lf 14161207443) (lf 85769423781916) (lf 14161207443) (lf 14161207443)) (node (lf 1026930679425286276) (lf 1004413779926663224) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449731119) (lf 97863514603556) (lf 7449731119) (lf 7449731119)) (lf 3359103)) (node (node (lf 14765236378) (lf 138546787287084) (lf 14765236378) (lf 14765236378)) (node (lf 1728595) (lf 101158828146696) (lf 1728595) (lf 1728595)) (node (lf 136905775325369) (lf 93465468174378) (lf 136905775325369) (lf 136905775325369)) (lf 107214866432046)) (node (node (lf 59927477723179) (lf 102262098362426) (lf 59927477723179) (lf 59927477723179)) (node (lf 8191345281055680184474) (lf 129749620686856) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3219847) (lf 118760409989188) (lf 3219847) (lf 3219847)) (lf 981897981551394894))) (node (node (node (lf 1409359877) (lf 7516815384) (lf 1409359877) (lf 1409359877)) (node (lf 16711622839) (lf 122605479100436) (lf 16711622839) (lf 16711622839)) (node (lf 6912794663) (lf 972875385979420692) (lf 6912794663) (lf 6912794663)) (lf 3359063)) (node (node (lf 98966046916740) (lf 109955994992684) (lf 98966046916740) (lf 98966046916740)) (node (lf 8486466157489772093634) (lf 1004423676336767044) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986896947) (lf 945863679390810148) (lf 7986896947) (lf 7986896947)) (lf 10939367448)) (node (node (lf 6509830173) (lf 109957605818414) (lf 6509830173) (lf 6509830173)) (node (lf 64327672045651) (lf 1062940778772611080) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298289549712696230074) (lf 8707746006181656166450) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 107214464090164)) (node (node (lf 32439284441139) (lf 981897974504865868) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555767837) (lf 111055640756236) (lf 53332555767837) (lf 53332555767837)) (node (lf 3490077) (lf 990902975675990090) (lf 3490077) (lf 3490077)) (lf 1117012567442522202))) (node (node (node (lf 4764917767) (lf 119853210615832) (lf 4764917767) (lf 4764917767)) (node (lf 1126002723126591642) (lf 122609103093796) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315742795) (lf 945837292588253204) (lf 7315742795) (lf 7315742795)) (lf 3539297)) (node (node (lf 10330428896601853558792) (lf 98962489376812) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 50033081294923) (lf 1004423677276291154) (lf 50033081294923) (lf 50033081294923)) (node (lf 112434676557187077582389332) (lf 1098993765584617508) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107212853477404)) (node (node (lf 100066766635142) (lf 927840485727911988) (lf 100066766635142) (lf 100066766635142)) (node (lf 119311441748119) (lf 101162049536008) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975724) (lf 118759604682808) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 1135007172595253302)) (node (node (lf 33538661834773) (lf 963883576398102606) (lf 33538661834773) (lf 33538661834773)) (node (lf 778327) (lf 101159096745996) (lf 778327) (lf 778327)) (node (lf 3359023) (lf 1099008059235991656) (lf 3359023) (lf 3359023)) (lf 85769423388696))) (node (node (node (lf 42333143932939) (lf 963856087935975452) (lf 42333143932939) (lf 42333143932939)) (node (lf 1597507) (lf 91266445205542) (lf 1597507) (lf 1597507)) (node (lf 62129722662989) (lf 91266444738596) (lf 62129722662989) (lf 62129722662989)) (lf 3178869)) (node (node (lf 8043618171440365453450) (lf 1135017065582231596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 59929625469003) (lf 107756703023112) (lf 59929625469003) (lf 59929625469003)) (node (lf 8121147447) (lf 1062940778772791334) (lf 8121147447) (lf 8121147447)) (lf 10939433004)) (node (node (lf 1333122668064718884) (lf 927841584031563830) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 136354006221000) (lf 1062958370958917640) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056415) (lf 129756868476988) (lf 2056415) (lf 2056415)) (lf 1135014320964337722)) (node (node (lf 134702591025331) (lf 122605479125012) (lf 134702591025331) (lf 134702591025331)) (node (lf 1990885) (lf 1098986069003108364) (lf 1990885) (lf 1990885)) (lf 3359035) (lf 6442827800)))) (node (node (node (node (lf 1597573) (lf 1116994970222805016) (lf 1597573) (lf 1597573)) (node (lf 1107986675685179542) (lf 14965571596) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7315693637) (lf 909808493555646484) (lf 7315693637) (lf 7315693637)) (lf 3359055)) (node (node (lf 1220629) (lf 981870486714220572) (lf 1220629) (lf 1220629)) (node (lf 47834058006599) (lf 122608834625596) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856946281) (lf 118759604289572) (lf 62129856946281) (lf 62129856946281)) (lf 3506559)) (node (node (lf 270351) (lf 136347495694380) (lf 270351) (lf 270351)) (node (lf 50033618214931) (lf 14495809544) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153058410315284696) (lf 882798992432857130) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 13086916654)) (node (node (lf 59926403915789) (lf 1135009369001164858) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810525) (lf 81367887151116) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 8707854102468317904964) (lf 3326211) (lf 3326211)) (lf 1135020368882270286))) (node (node (node (lf 2483134469) (lf 963883575726948376) (lf 2483134469) (lf 2483134469)) (node (lf 33539064487979) (lf 1004418175557320724) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781927) (lf 990873288056471572) (lf 16577781927) (lf 16577781927)) (lf 3359067)) (node (node (lf 3691192343) (lf 6442827820) (lf 3691192343) (lf 3691192343)) (node (lf 8486466157489704943750) (lf 1004413780866187334) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662547) (lf 1062957271447273508) (lf 16443662547) (lf 16443662547)) (lf 13087146008)) (node (node (lf 352291) (lf 7516979246) (lf 352291) (lf 352291)) (node (lf 64327135158293) (lf 93465468026888) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329235005) (lf 945853785262669874) (lf 68727329235005) (lf 68727329235005)) (lf 837769597188259894)) (node (node (lf 92487031319405306755432466) (lf 119852807913548) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718556749) (lf 134148203511820) (lf 68725718556749) (lf 68725718556749)) (node (lf 3178789) (lf 1098989367538286666) (lf 3178789) (lf 3178789)) (lf 138551552344160))) (node (node (node (lf 13356032135) (lf 136347495694360) (lf 13356032135) (lf 13356032135)) (node (lf 33539064438813) (lf 14966128676) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040960235) (lf 990873288862040084) (lf 16040960235) (lf 16040960235)) (lf 3309923)) (node (node (lf 6107144219) (lf 100060658843692) (lf 6107144219) (lf 6107144219)) (node (lf 58829979639883) (lf 122610312216668) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104933028083) (lf 120953259130916) (lf 139104933028083) (lf 139104933028083)) (lf 1116999920441557020)) (node (node (lf 1035927981061849222) (lf 981883681256456244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804116164807) (lf 14496006152) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609204256988) (lf 891820483057057852) (lf 1153060609204256988) (lf 1153060609204256988)) (lf 107214866579514)) (node (node (lf 64324987412501) (lf 119853210615892) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827023) (lf 1062950674377408524) (lf 1827023) (lf 1827023)) (lf 3506479) (lf 100059182366744))) (node (node (node (lf 9887797121270128132100) (lf 1134992876326191132) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 680003) (lf 1004410480452206634) (lf 680003) (lf 680003)) (node (lf 68726792233005) (lf 93462515236900) (lf 68726792233005) (lf 68726792233005)) (lf 3375481)) (node (node (lf 33537050976269) (lf 119852807847980) (lf 33537050976269) (lf 33537050976269)) (node (lf 51132458639373) (lf 120952453169160) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577781975) (lf 8707745999584586399782) (lf 16577781975) (lf 16577781975)) (lf 119859854393388)) (node (node (lf 32438747488267) (lf 927841585239539766) (lf 32438747488267) (lf 32438747488267)) (node (lf 67626206978123) (lf 1062960569982205960) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058960071049438) (lf 134148204068924) (lf 1153058960071049438) (lf 1153058960071049438)) (lf 981894683016511560)) (node (node (lf 134152566751380) (lf 14965571592) (lf 134152566751380) (lf 134152566751380)) (node (lf 1990887) (lf 1062960569982205964) (lf 1990887) (lf 1990887)) (lf 3350935) (lf 819754091852234776)))) (node (node (node (node (lf 1204363) (lf 109957605818392) (lf 1204363) (lf 1204363)) (node (lf 3825655833) (lf 122609103093772) (lf 3825655833) (lf 3825655833)) (node (lf 6778560549) (lf 1062930883167944724) (lf 6778560549) (lf 6778560549)) (lf 3490127)) (node (node (lf 46732801155093) (lf 981870488190664732) (lf 46732801155093) (lf 46732801155093)) (node (lf 98531217785703672605851654) (lf 122610311200828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1657386792662171752) (lf 1098979471933243428) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 89620666875928)) (node (node (lf 778263) (lf 98961147199534) (lf 778263) (lf 778263)) (node (lf 102158438020455122562727954) (lf 134148203511816) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615707) (lf 1062942977796407338) (lf 8389615707) (lf 8389615707)) (lf 136350381572142)) (node (node (lf 25841409253391) (lf 1117002666804346952) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332555816989) (lf 81370839941132) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178773) (lf 9003074065242245660740) (lf 3178773) (lf 3178773)) (lf 136352529055828))) (node (node (node (lf 4630814725) (lf 117653516222488) (lf 4630814725) (lf 4630814725)) (node (lf 102816351084699) (lf 1099000914557960212) (lf 102816351084699) (lf 102816351084699)) (node (lf 66527500755017) (lf 972885281584218132) (lf 66527500755017) (lf 66527500755017)) (lf 3539291)) (node (node (lf 14429642899) (lf 819754091852234796) (lf 14429642899) (lf 14429642899)) (node (lf 57729259986953) (lf 1099000917913403462) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846315731) (lf 108858631045156) (lf 16846315731) (lf 16846315731)) (lf 107212853067804)) (node (node (lf 1466531) (lf 900818886621462580) (lf 1466531) (lf 1466531)) (node (lf 12544308438262509879364) (lf 945853783786012680) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 114852675792889672121417788) (lf 990889781536456754) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 927848737836482614)) (node (node (lf 8929043885775664726162) (lf 981902372551442508) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 139103053766813) (lf 118758396182540) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326245) (lf 8707854110164899299410) (lf 3326245) (lf 3326245)) (lf 1135043458626453624))) (node (node (node (lf 4899151881) (lf 1135043453861691416) (lf 4899151881) (lf 4899151881)) (node (lf 68723570810925) (lf 134155384815652) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040943819) (lf 765703198936973348) (lf 16040943819) (lf 16040943819)) (lf 3285391)) (node (node (lf 10537361547) (lf 1116992771199516716) (lf 10537361547) (lf 10537361547)) (node (lf 1053962173398212802) (lf 1062972122370768988) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135043461982863588) (lf 134148204068900) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 100066497314860)) (node (node (lf 3825524745) (lf 1135006070466150452) (lf 3825524745) (lf 3825524745)) (node (lf 9076798002144061571222) (lf 909834881834975240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974959) (lf 107759119401020) (lf 974959) (lf 974959)) (lf 981891933633462330)) (node (node (lf 64325255864357) (lf 1135043453861691476) (lf 64325255864357) (lf 64325255864357)) (node (lf 12987084341976450695200) (lf 6979813388) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3309875) (lf 5637505048))) (node (node (node (lf 3422724115) (lf 9150395794262824747036) (lf 3422724115) (lf 3422724115)) (node (lf 1728707) (lf 122607492366386) (lf 1728707) (lf 1728707)) (node (lf 138554371817700) (lf 828760191729549348) (lf 138554371817700) (lf 138554371817700)) (lf 3539321)) (node (node (lf 85837127537679366701088780) (lf 138546787221548) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12322920488879339945998) (lf 81366276538376) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926621122665) (lf 9002956955159259398182) (lf 70926621122665) (lf 70926621122665)) (lf 13087146028)) (node (node (lf 128655344099490) (lf 981884781841825846) (lf 128655344099490) (lf 128655344099490)) (node (lf 104576584825608357357895706) (lf 1098993765584617480) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034801) (lf 8117477227315245695044) (lf 8658034801) (lf 8658034801)) (lf 117660831105100)) (node (node (lf 93694038668630720082395158) (lf 122608700391432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925315) (lf 14496366604) (lf 1925315) (lf 1925315)) (lf 3260741) (lf 98963563118616)))) (node (node (node (node (lf 1597587) (lf 5637767192) (lf 1597587) (lf 1597587)) (node (lf 8120639541) (lf 122605478903828) (lf 8120639541) (lf 8120639541)) (node (lf 134156258156740) (lf 7231871355800711905300) (lf 134156258156740) (lf 134156258156740)) (lf 3277139)) (node (node (lf 99516339626117) (lf 1134992876326748188) (lf 99516339626117) (lf 99516339626117)) (node (lf 127008023060679) (lf 1004411581708681284) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990771) (lf 129749620326436) (lf 1990771) (lf 1990771)) (lf 107214463729688)) (node (node (lf 1826971) (lf 100062001020974) (lf 1826971) (lf 1826971)) (node (lf 1089988771729391762) (lf 882796790993436680) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599019) (lf 97863514685490) (lf 16980599019) (lf 16980599019)) (lf 878301994975412276)) (node (node (lf 11142328850567594852390) (lf 1117002666804510792) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133398229021) (lf 93461307228172) (lf 51133398229021) (lf 51133398229021)) (node (lf 3375385) (lf 1098987168515031110) (lf 3375385) (lf 3375385)) (lf 1117010368419266646))) (node (node (node (lf 2617319431) (lf 136347495596056) (lf 2617319431) (lf 2617319431)) (node (lf 102816283967642) (lf 122607894986788) (lf 102816283967642) (lf 102816283967642)) (node (lf 8121098345) (lf 909808495569223700) (lf 8121098345) (lf 8121098345)) (lf 3440993)) (node (node (lf 963870385950048390) (lf 927840484519739436) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14564270279) (lf 122609103339594) (lf 14564270279) (lf 14564270279)) (node (lf 68727597867093) (lf 111057654333476) (lf 68727597867093) (lf 68727597867093)) (lf 837759151358033948)) (node (node (lf 88255274414894044026257412) (lf 98962489573428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12618104422856248672278) (lf 882806686598234120) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224719085) (lf 7453367412465659838520) (lf 141304224719085) (lf 141304224719085)) (lf 981891933365026870)) (node (node (lf 33538930286643) (lf 136347495694412) (lf 33538930286643) (lf 33538930286643)) (node (lf 16913244316) (lf 882798990016725004) (lf 16913244316) (lf 16913244316)) (node (lf 3162411) (lf 1062970472834891868) (lf 3162411) (lf 3162411)) (lf 927827290380009496))) (node (node (node (lf 2885804043) (lf 900805692213264412) (lf 2885804043) (lf 2885804043)) (node (lf 516151) (lf 1004413778718703654) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 882796790993436708) (lf 15772246187) (lf 15772246187)) (lf 3457393)) (node (node (lf 14698111123) (lf 109956263641132) (lf 14698111123) (lf 14698111123)) (node (lf 8634058124478159274122) (lf 81365202731016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 801731997163995174) (lf 2023543) (lf 2023543)) (lf 109964249595948)) (node (node (lf 7046897701) (lf 837769593765707830) (lf 7046897701) (lf 7046897701)) (node (lf 136354006221000) (lf 107759119400968) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105583) (lf 111057654333500) (lf 2105583) (lf 2105583)) (lf 107214866874426)) (node (node (lf 64324987297813) (lf 136347495825504) (lf 64324987297813) (lf 64324987297813)) (node (lf 942187) (lf 118760409694220) (lf 942187) (lf 942187)) (lf 3424567) (lf 138546786959384))) (node (node (node (lf 10403094675) (lf 9150485866255372320796) (lf 10403094675) (lf 10403094675)) (node (lf 97926681115943859833552900) (lf 1099000916571226162) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16913375460) (lf 909824986230177828) (lf 16913375460) (lf 16913375460)) (lf 3416479)) (node (node (lf 121506572230805) (lf 1135020364117164076) (lf 121506572230805) (lf 121506572230805)) (node (lf 16040714439) (lf 1098959680723648520) (lf 16040714439) (lf 16040714439)) (node (lf 13872496543863466164280) (lf 1062940778773151782) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 98966985670702)) (node (node (lf 33538124898341) (lf 1116992771199991862) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510733373595) (lf 134154915053576) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105597) (lf 972892981386952772) (lf 2105597) (lf 2105597)) (lf 136352529055820)) (node (node (lf 101717107957927) (lf 14967046152) (lf 101717107957927) (lf 101717107957927)) (node (lf 1597603) (lf 129749620686860) (lf 1597603) (lf 1597603)) (lf 3211591) (lf 100061195714584))))))
set_option maxRecDepth 524288 in
private def p17710 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x68613081a0853309ac14c41fd84be07f20d1c26103450676130819c85a709b416941f984be07e20fbc25f03ed067e130819e827f04ac09f41af826206ba13dc26904f509fe134827e862b09bc18a429784d60a5a14dc26b05350c461378310863309bc18c431384de0c4a1bbc3c506ed0bde1e482f68b5317c42d445ed8be217b22f2c5f10bc917462f885d08b8b17c42e245bd8be216f208dc6450235169e32285a68bdf191430b45a38c8a168a002c5ef000916de2f785b68b2b17bc2ca458b8c72162a2c9c6390b25188631c86208cbf198432f46158cc218522e6c6610b99189633986248c5719cc31546038ce6180a334c67f0cf918c633f86308bd319fc2f445c38cfe170a325c6890c9518be344862e8c4f1a24313460f8d12183a2f3c6890bcd177634485dc8caf195c33446078cda181a2c8c66d0b2116b633c85ac8b0719e42c146198cf218622acc6910ab11a1e34585588c9f1a3c2ac464d8d1a1562325c6870ab10f8632683e08c93192c1f045ad8c920f822d5c64f07c1046e2d5811a8b5316b408d458f8b52046a002c58f0009162e2c580048b07160c0024ddb825610346ed4e1b80720a2a11ac25d04690dd61e28374867b0f1c19e433f878e0cfa1a0c3c706810be61e482f885ab09b416a431784de0c5a70cc3c307a90f461e183d087a70f0c1e94e0184ee38026f7c2751bdd0c8e25d83229ba710446e94389876e0e2270bc03905090c061e7830082eb04d40ba4179826a05e26b8c13502ed0e161e58384850709c414142df84ea0b7a16cc27505b10b5e13a82d69a3704dc68d431b84ee0c6a0a4c1330291053e099814e836b04dc0da41b7826e06da18ec2770639051e0998146855b09cc156435b879a0d6a1acc3cd06b106ee09b81ba837304dc0dc417d826a05f2157c273055d0aae13982aa854f09cc15342a984e60aa216dc27505b50b7613a82dc864309dc1904355879a0d521c6c3cb07190e1e1e5838687170f2c1c541d784ea075a675c27319d50ffe13b8d7082f704d40bd414d87fe05321abc3cd06ad377e09b8dde8c1700e43054e15818a384e31f85a18ce616825bac09b16ea09f226cc3ef09b116ee33985ba8c5b191431645df8ce6177a708c0d90201308e265827d0bf219aa610cc211845383e6f585b89aff013c1614ceb809e10c4157427d84d209f2621c3f1002a052a61bcc43065e0cac61b4c4398860cd46bf4c219c1e308419a8cea9c1f0cbc1958c1e9c1b0cd41978d8281c7038c09146298af20f1c70583090c5e18c4344867f0c7618a41ea810d067d382e069851b06120dd2704c52304810f661e183d89c0f18fc338c6730ce133c61e18127074e0f525f8c2e305e22fc2628cc511b220cb46dc4c23984633dc1968cf09c0b28dc566832d1559380e701889b07462222701c3a7076226fa0a6c3f1002a0532700c0830641366e1e683629ae30f2c1e6831a97fb10bc215856e835b04c40d64bef8a46090a2ffc57f04c90c7e13b831e8b8f17fc2e34be58a4609125f0c0d9020d05ee22f806502f52f765ee8d87056e35c2097c189025d2f7615c82b51b352e165c28bdd17c20b8c5fe4bdd970a2f741708be497d70ae4204827c97bb0b9c5c2cbef17d60bb45ee45bf85d20b946c741738062103c13f412f85e2103c2248269025e016c01881730b7e09fa2fcc6390bf1166e31c859a96eb17ec2cec5ef0b392d765ba8b8506562d726ffcdff06660ca45bb4dff96ea0cbc5c24dfd8afe152a6fdc67d0cfe196a6fcc48508d612621ebc3c30af60f5a6fbc51f0afa15ba6fac273079e0f3415745d38cf2174a6f9cdf308d611b44e04df391e211a44884323811a0c8a0fdc25f03f537c6015827a9bdf036c06b82d89bdb0f3423f802101aa048a6f5c6890b8d03de1e183d701ee37a631e85a58cfe16926f3c4e71bc1147e28f851d0801052e099814a9bcb121424d4de3890a050c0d146438c8a190a6f0c25f028612140d1811503f9377e25d808d036d37760e7833500ee026a6edc1db031a04fa6ecc0e90141375e29582f308e9375629583330999374e095802f031e04fa6e8c27b08ea373e2fa86518cda19426e6c1db1b9314b426645bf9b9216fa6e5c4f1017a0832302c6051b9319e42f94d45865e01e404d4d43882a077c09f435789e202f41ab4d3f813616cc2ccc6570b3134f605884e50192140468cc5a30c8a19d22a7c25f015e139c0fe80ab8a021774344866e814b02ac00580a4850f01f4050407f84e20b04143407d80fe01f4091454d8a9a156c2a7461f826e07a468c428584e20a122ffc6890cb117f633c86048b0b16142fe428585820a122c4c5890c3d17562c485d48b0f161c2ff467b84e20a12144c27105110a2e138828a8c1709c420e828a8b1b1634305447f816e02ec010447d88fe0f9423e43898a42036c1c441198232044c28c82350a6e179c344867a9a37079404081b69a33020425881b698ef047408341d781ae036c16e41d583aa35141788d3e83ab0bac1728d4283a30bc46a841c385660ae45b241bf837e34640e18ca10382348a0dfcc7703aa06fc0e88c8a8387070c0eb8c789a33346463bcd1b0392076c63b4d1b992e071468d4d19991a34640e68d3c804f009c6e4802500522e326e4c02715ee00bc56f4027804e00b40198ae09b7f37245fc82ef1b7d372617882ed17e9) (ReplayFast.packedGroup 6 0x13cc04c84cd0a52103403c826f1a8a03a408c858901820efc64240c18262030208cc315062e2ebc19d836b051a1832060c43908860f8423189908133128403c826f14a6294464481cf196a06b40d78cb90cd6133426585710a3213cc27a8b550c4616746a2809901de03b407580f1018214dc34086850bbe046c08c804309f207f265cc4a100f2188418a8e8d199532d625085d70ba6188433384cb09e62d52659c3e302c2058c0ad8cb3192a0c4c6344cb382b6100c1f18c970296317264bc1dd1b9203bc335859b1a892ebe18a831706760dac15683bb19692d562508079062a0c5c19d836b055a183616e8365199632ec659835f85d60adc4c8431383fe053a166c5230a8d026e0ad816102962e72002c005175e058457a4005800a33640b08b8a800b008c0028b1700aa01e458b8dd30b6a166c04d80ef16a901560ec8b54800b00140b08ccc800b01e41f383e507c6008c0058009000e058400282eb19860b7416d8e7f06d60bd465c8423056e010414b86010b123a34189400580f209bc4c88773056e32e415582ad05f60bd419d8cc300ba111c169860d0c1216740028589007e015418a8c6b013212b464581bd036e07fc64b81d319410a4617582d280a7100c74180531b8e335c600829103b235ba148c0790046374c2da859b013603bc6b7405380f2100c01184a100a637046648bf716f604ac0c781df1d26185c18b85b50b660dac2cd86571a8a133420680e90a520ef46de405380f20f9420183e300460024003805319aa2e1c5ff812b03be0a44311859d0b6e02646a2861700d23a42148c4a100f2008c0048007062a0c5c19d836b055a0b746ce8dad008201747444053894201e41f2840307c609bc7478bab15e204ac0ef80531d123a4c18a831706760dac15682dd17d22fb4166899105220d7c27984471cea0f82749c1df0256188c30c859d0b6e199c04c8617099a11bc748c0571321014e03c804117d20ab419d83150c46167402980989d13077c09584a100f209bc2c180050cce188c7444e8f9d163a3c0ee8c9c9d1f3a2c25080791d1a0c5431186190b3a199c6a284cd081a03a429483bf199d3a3619d83609d17128403c812b031e077c30b85af0b66186432b8e89862a132c19d8e8789e60d92741cc5318aa30545cb84a11d0a374c2d9865709963a0c279833b06be312a742c1db18613a0e2508dd30b5e16cc30c8657062213341b585290a560ee46274e8189aa151a72ec4f11cb939fe1f283e305f60aac00882da9cfb00dc09f4e7b80f607140d7813f0ba616ba73cc07b095a0c5a02fc54308321372021c12d00be010c0024e7781d235126e4c32f09423722336c4490cd90b561b682d48b1f177c2c74d199a32031273ac657099539ce02d806e9c3f387c2f14e7185820a0a737c5a3018917462c8806e8ab312140cf85d10ab139b602d80708b2316442d84299856e108c0208298896b12e425a4e6b8a3214da71ac0731c6939a605885791ccf04a406285a10c7e0f626a1c5751a85399627480b503f9398e05884e5067d17ae2ef85ea9cbf069425e81ee8bcb17943234df39cbe37cc4864e5584363952730c21b015e139c0fe4e5f9be6278423789bc972b10fc6a6454f887e153a0bdc0f301ea2e5206fc17b026a0e3403080df02fa0fdc0104de7887e379a72ec0bd06b5032609480c89cb7139427e4e55815e395272cc0d50201022e5c285bf1aee0bc46d440878116021c091491588da11a448a42bb88820aea3efc7df08d21f6a72bc46d10a91f263e483a9075a1ef23e4c82b07561f226dfcdbf1b0939562bc8e278252389a729c0d90245394606c82449c9f11540bc4e4d81b22fba71ec64b1c79392e15683009c93044411a4e478a2e14da722c0810369390e05e83589a8738646a185349c5717942ac495984ee09d41c346139c56184a4aacd431c31254621682ac928718c431e48778c4e18ec1ec47f992aa1fe443b491d890a378c2e3849890ef250c4ac887712a9232e06a80d7004121de2bd8e4310ee2474465848508da126433186431c320e3c1c989509c8715ec1d58e190c82197c48e88cb090a390623684988ff304a43fc4e3f81b6041a308c6310c2138f632c84989c7703645f24e1387b2384c0654e398aba158c2a5465588ea165432a4e37858e38d624382f6896b12d42b74e33890e06824a8c951020d38c612d8bd89c5f033428c82349c5b11546b84e2b8c560d02061c0ad011e030a714cdf90931389e1ec8e130191389628d82c706ed388e03982f89be314941c646799782063c68a438b81b60e2a2aac5190cf212140b686591bd6179c6f881a0893b37ac0d04497893a155424b4e21890a05b40d04e1f8c860f6270ece191c17190c2e740f9819a03e26f4c0f91bd238620cac06908da06526fccddd07b137c608982349bcf120c24d4ddd8c86198a6ebc4411bc9375624381a29ba3145c1ba4dcd8a6e350e334863c97d7192c31d495181b62542348c58b0b551a3e08d864e8d1b2bdc1978b168d17023425d81b88d13001c00980a88cff09a46e8462989ca18a207bc12701ed19f610c8de687ab15e41ea46798ae637e22a7c21b0a9d10362068dd48ce710546e6466d881a375a071c3cb01c519861e28e0a8b7f0bac2df417385e205ca322c02b17d505de09981768c7309a46f846178066350a2f8c0351bb9)) (q (ReplayFast.packedGroup 6 0x377424c459d86162ae455e8aa105de0c942ccc11f079626bc4d88397020e22022c4c30b023e0f2c5198a2d020628bc1b68589111e0c945148119146116262c48a328a6314c4513458981ea289a266c40b005e04fa21bc36d1cf110862108df515691036258808103d206e21baca91038a297c5438a7b03fe187a183c11f0796182c183404380860f3456883630a162a2c2cc8a0286d7012421382968087010c1b58aa9081a2afc1728a1a82330f3408c404380862aa41b5c3cd15a20466160836080872b741b58437008503ce09485791c3201de70385008087010c2798d9b15a1010e56e80430942166c209827f0bee195c26380770a5211c456a407786da14ac55f829115b5010e2cd8add082609fc2fb86570be6174c2fd80f313d20f341e083cb159209dc1918a7d0b12128c2ce841304d2073c2f88077099a132c09280cf023206bc0d683a106ea094c05786330c6e177c2f685a91cc2010c717459b879626ba1b5c33506560dac51a459982ba293a2cbc54308e1163620d8e1a8b170b9413f4589810628d229bc1890cd912ae1e583cf00ca117c16f448f896206e21b5c083159103ce1b5852901e611c61e583b886d711c4079836b0ace15841e583b9091e208c40f830915920ffc2578546891f2b6c2478aa909222afc1758a1a89230f2c1e782d905ae00241f2828a891f10341718abe88e311c407983cb091e212c2a18add15a2385c554808310720cac564448f85222afc238836b079e020c2478309159111c61488471157d123e40f82c7105911c654c8a35023e0f2c1e78a1b020203bc3de87c3058e1efa079c0f315aa0f2c2388ad50796123c4234471872a1242079cad5079603cc425847110a112a61e683cb05250a9e1e683cb079e0a9c15483ed00220b7a252c2ef04fd03ce08f810701e6129405240f395322b5408f83cb146a041407987c50f860e4c3de44a58ace15842a483cd09a60d8c5684491874a20e2247c39b107511c61c8884088cb01cc719436b88c60dac56a83cd0796210c1c8884486d70f2c1dd83cd023e0f2c1e78843105e20841b582c714362b6c55f82f105ae2aa408083e51c35118e1e688368807049c2018e18886f00dc527440d8522286c1788ada8807377424d436b879e0f3441783cb10860a4441082c7157d0d7e15482a7000e0f8c14442d585aa286a18cc54307710c562fc827a81070f341e58082861712bc1ff430782020eea041c08306390bf6285836285ab27ac0b08a0e852709dc191429187960f3c140c45305ad046e29280e5048904662558519035d03b61e183a5097e0f5470384fc81d7017417482d480cf0604598400583160012029c307071e014a02ac5210709014e1c2836d05d226ba022c36d135d008e22a847a800b07640778d3f027d000e0bc83ed0295000601c80230012001c183840307ca107420d8281000a000c197805305222e2c6ff868d14122bd45038b7f00aa063c6e985af0b6a16c42c285930ca20a4c1ef83dd094a0c2c254811916e20b6c17d82f516d20a6c0008047008a01ac07480ed01d60efc08d852900cd0a4e6e985b50b2616bc30c818f00f204645b882dd06d63a3418c4291800e00240118003065e014c14883e302b6052c6354291800e00240118003065e0584029406788e21244247864e80a70f8c66b8b89000e054c0a58d0080070f940298c5318aa30545cb8e85064e063c6e98c4f0b5e16d42c98119187e0b7416d837d06d62e5c6258327189e046461f8619094228d417e836100ce0cec001411980ba0bac037405387c6014c57b815502962be2029c3e302c2056c0a58c0480070c642b7800300a5026e1dc80db077d026606d838c80cf0da4275836080a701ac07483bf0afa0da2002c0230012001c029800500ce02645cc8b8d1736128404d85b30cae19cc5c7409b9bb62e3a04cc09902c2305a04cc3e508060f8c13781611832128404d8c0d05560ab473f82f50676303c22382eb013226443b986090b1a195c2c485ab062210dc1b5836d098e304c29483b8813712841378423056e1da44c882eb181e0b7416d836b05ea14dc30085870cae1624324831108c60cec2638e871821026602e84470521019e57e8af715fe2b7c25080671ba616cc32b867315f5019e0ed8afa800b0f9420183e300460024003800500ce026458a8ae1192e2c2204cc4a100f209bc09581df01322bcc04d8315062e0cec1b582ad05ba2ba45758423088e0db41f08aef0cae16642668d45018314a407483bc8137077c09586230b1218642db86670c2e1334265843908ca0f8204cc1df0256128404c86230c3216742db86671a8a185c265844300d2264204cc09903be04ac250807904de0c5418b833b06d60ab416e8b6716de108c02e836d16fa3a245c1829313220b2c1f085991cee0eea04cc1df094201e47458dd30b5e16d42d986190b36195c18b8d45099a10341b580e90a520ef45bc406787c6026c6598161094201e41f2840307c609bc04c81190262073c060859b0c42351407480f1175e0adc020899100ce162a08cc3e507c6046430d861d0b0e181c1af82eb18fe0b6c17d82f518fa14de21182b700820a5a1afc3e313220adc63e82ab1cfe0bd463f805d088e0b4a08cc315062e0cec1b582ad05ba31f41af8c7e818319ac25084cb09e603042cb861916a9030633584a10996) (ReplayFast.packedGroup 6 0x290c1788031080a00f413d82b105660ae415389f8807b11240c4805b05e200c401e407f84d20cc429b8dcf02e5011e52a803f808600fc02381611409011e021804702c227b2023c04708920094255803f00be00bc021840b07960f3c16c82d70012005c1f280c101d6374c0b081bd00fe386c4fb8473088209ec2fd85951ce503ae2da85931ce503061788e1b0b6101fe32985931bb239b2023c025095600fc02f8a2314e601fc53684ab0182218402380f514e103061e582f3077629c203fc0e9005e12ac2b3811f048a29b403f85b51ba6376c0e28a75081a29aa03fc59309560f2c1e782d905ae01641f280711c360bc4537405f831e0604539403f8522009201ec3cb0181009601e83cb00fe00fc0bb81af00be0bac012805d088e010c20280eb0a5211d4329859300e203a41dd40eb88e200f202fc025008606bc52380eb03d2017c6e941e9808627ec2da85f9080a0c1c55082f1057218e2075c04315862a440418ab9094210142968ddb03b616cc32b84c909e603aa060c5fb0bea16543288071018211d2012c02f004a27ba0d7ca050086058452a4177807e05dc54d818b14a905de0c8818f148101ee273864a807f01fc01e858d007e05dc017807a82ef06bc0f480831492010c2c681771482165c1378a570bee0cac250865704fe132c12b84c684ff13cc6cd8a4a83d3165c0c581af008616340bb808304de2a74021858d02ee020c549832b0272020c54984a10bee195c26584f31b362a520d7c58d0c0d05de2058409148501ee0188a42807f00f403f803f0b2e163404181e8807f020c1e58319007d017e0af815506e900fe01780430816163401f8ac3155a0174172826f0bf61654037403f805e010c205805f0b1a00fc13785fb0b6e13340ed830c807f00bc021840b0256017c2c68aa11546182453c826d00ba01ec25681cd099a16bc2e985830b5a06bc222844d045a29bc0bb8a5d007e27da137c04304de09fc55c832b158509fe2b083cd0ad60b9413f827b0be2143a137c58b04dd0a56212842303c328e46758a4480bf017c254858d03c207a65218a571492291c19582e511d5017e25881e900bd09fe172827b05a609fa137cab9154227ec561826f065619120f0c04303c205540b089f084ff2a9455d8ad3158a0cac2c541e183c2057c0b089f303ca159c08f81ff048a39120f0c5611c9e00440a381ff04c901fe029803c80db0ae44f64053823e0404023c3cb077500f60218295007a28cc5168053146e28cc514811f0206011c51b8a3314520cc4174859a808f01fc1988407006212942fb86570be6161413689e7079a0f041e5836d06de28bc13b8323144a04c4251806d09ea13dc2d6844b059e193c31681e1067a0cfc1598047052d07861e683cf138e0e5c445407f879a0f3c2128423144233ac515406d8946131c2978a2680a728c417483cd07960f3c0298a2f06da0b040368a2b136e269c147899280db0f341e7835e80a70f341e583ff063a0f9c005807e807b00f414a806d0166020c08c8ad30ace2b14193805281d7366c55d40b382322aea036c03d052a010c04185fd04d2102401882ef00da02cc55c8ac3064a128413f85f301d616b40958a4681d70f341e784250846297c6758aae8167010c204808301d602cc0b08a4881d70bbc018832501d6181413f40b3810627f2036c03d052a17f4021808301662ae4566805d01060bbc1988031081209fc2fd85950bda01b2059c043016627ec0b08a4681670a5402180b314ae058450540b387be00f42fe832505de00c4021840904fe17cc30c836d062217dc32b80b303c2131c297816113e9078627c83cb137239a441140b3807a17f4192804306da0f2c05989ef0572266a059c295007a17f419283df05de00c4021840904fe17cc30c836d06220c5c059805d086e17dc32b85fb0b2a15842b583cb0562186c61184c70a5e187428882131072273c0f081291cde176a30ec3cb13b60eb4036461b808613e42798437147a28fc4f781e502b608ac0ff8a388c130f341e78425084629746758a9e8bfb010c52185b182c227da2cec161149516661e683cf14c633ac5594589879a0f3c5348ceb156d108604081b8861b073453b403d852a00f2169c3cd05620d9a01ec03d005e293201ecad901062b1c2508043080e2af402e82d3061a1634553832b05ca0f341e583cf135a26bc4d2827f061e0b3c01e85f285a701741368ad900862b5c1758acf01062b1c20383cd0796385c5538a0106560ae431c89ad135e1dcc16985f2861b04ac526429580861624305859d0b320a5455342d3861e160c1698ab500822802169c3cd079e33ac532803f140100f62fe826d007a0b4a14ac2e50062010c204830b158e017413683cd07960f3c2d889ad135e26943b9827f061a0c3c16785f3007b160c2d6803d052a10822d8c5b105ca0c2c3048ac68c1b15ec2d583d28c130f341e588ef061223b22d8ca4d03162a5a2ccc59d0ace182430685b10b3118061e5839d0c3516c6185803108120ba402e83cb13fa0ae413d85fb0b2a16c430080710c370e9c4dc459985d21662306c32500a51826174830b0ace047c1e58aa306da014c4dc83a7020e220a303ca4303162a32300c2e900ba0c2c1e6836d073a2a8c2d88409006201c456285950bf609ec2f8c2b106c117b607a8a928b6329240c58a928b57))) (q (q (ReplayFast.packedGroup 6 0x11ce1d68472871303641c48242888b15b404284448bf735345e682f11a8107de05781f68bf30b9461e45f787560e4c44b45f59aca354c15c8b4e8be30f8c1f2848c8bdb115c16d45e388b205e22edc0610245083608e820c8b2f0ae45764125843604921eec3c307ba05da199c4591ae1088605884e50442165a092c571024a024c25f84f484d309a42f185dd0c86168c33782a7018a0ccc27e45d78dbe1b7420045d587de0fd424645d387920b2428d85ac89eb02bc27384f48173083410580b902950c4612083110485038607081788b8b0afc1ad40ed825203b22dbc44f08f116ce06c81b1048516c670384fe8b5b18c4343459d8ada03fc091459b889e11ea07ac48b01e916662b884bf09f90c666b083191ab1165e04b84c309e90d5613b827306a9165634c869b0801164e37c86fb0801162e37886f3080116260ee8ccc8aab04a40498e1519e114de157804d0421140e65b82b5195913fe281855309fd14c62ba83a907a114be1d183a511ed0d661798bde816f0d6405b83548a5b0c7c1c6433582520e8c19a84cc89f30b2430882ca83d302bc0f444f7825202bc266428f80e602d414744c5898a1fe2239c9551cd50be60348472851f0a3c27482f881c702f4071438b876e0e2a27acd1909f9133670a83d2899702f410843db89960f6c42d44cb8122024c46044c98aea0e9470c42f98c260be21b7c12906dd0dd62bb8374816f02dc19044c7815e389a258c1b117dd12b608e8210894b02bc13440f9824e093c07c44a38af2124a1a0c4e50681124e094849287b315ec1ec44a18af60f4224fc5df03f9124e70f8e6083872f740e1447585720adc6514473812203ea238c07d017d1136273821b0a010dbe2bd836f07b1112e48383a911d51116044812283ab07545e78bc905c62f2a107cb8716da0bac578410b817a083a07ecb871b260ad46ce40ab8156399207dc0fb021603f2065c5650abe3a02063c0cb021a031a21dccaf175a0b94660443988d611b44cc44378b8a1992173c2e7198232bc1708cd0809f013c0a54425816202bc4b941c396f6070c5ad442396d22e241598b62883f142c20f440d8af20ffe09483d887c302040db43df856e0ae46b943dd8a362faa03bc07707b10f6e04b886487ab142c1b443c189ce1402173c3c119560b9c65243c185c60bb465e438983ca04021bac4930a0219c432e436f8c820d7e32f8492867b2f4c1718bd086470c8c65282eb17490c8e17882e3174d0c661728bd8862f365c6d882e518050c4e0088178862301840bc430d895a39ea183c1291c250bf6207867e800b00bc00240ed8ae203b2169c2510aa905de0938176859701cc71b42c981a63892153c3c307a90a5e1308de2852b0ec4300412b8256185a13fc3cb071109ee1bc82dc84df13c4721426b8962079c26d426989ce07ea0f4c057042e03220f0c1e1184e071460841e183b2071c64141d383ca04120d7c4b5037106b61e7812282ef0e5c70c417382e60bb41718d5c82e735541738d50825f0e9c6244119961e2ce40e28b4e81eb122420040eb88d615cc24c40c180c60dfc16e407f8afa143a036c5791cb5011e2bc812910ee398a01fc1df039e28f2019c567023e090a016c02d13fe1674016c047005a00940368a12805b00b401f807f08160584019830b13fa01e4075407f8232290a023c15f02c627ba016c07f08120acc02380c102be29045078025005a03bc01f807903a62dd2060c06d018103ae4fa800513d5030651f8a13004a00b4204803f008e01e40028a80808f01fc159840906162864012802d007e09f42fd85b7008d01d6313866e808f0094204830b14922a4c0ec818b1cf900fe01f80c1079a011c55282fd01d5011e18583cd065a2b1417e812e807f03d406085b101ea00cc205812b0182023c03f826b008e0f341e583cf066a0acc7028a6904ee0c8c18e83ff14fe01d400b801307de127c1fa81cb05be2b0c01f81ad03e2053a01fc5d70baa17e41f0827b03de00fa07ac0c101ea290c19a8a5681eb03d41858a48825f2a240b189fc81eb03041968a4281d727dc0b18a828183030408c89fe8183058408c8a4a80ff01fc1e683cf03c101fe0b080f4808f1094211804701e901c60ff81b700260c4a023c0470846109403f858900e2076c060407f884610942cc806d084610940b1807e808f108c0238609084a04642cc40478846109402380eb066a0cb40b9858881d703ac21184250b3204bc2c4850b1b361662097c047006a0f6c1ee8176808f108c212859901d60f6c1ee804700e2020c0368037025e16241958177887610e46114173861604be1e683cf14c233ac55840f5879a0f3c4fc8ceb13e103ae212842300fe057c03840c1951e0f341e78ceb14b501fe1e683cf150a33ac52c4071879a0f3c14a406d8a16366a022c32505c20112023c025141900fe1e583cf05960b244a2403d942212ac50b403195820db45654025804a0a440128043008e00fc03884ab144610142488a2900620bc4036803d04f501c60218047007e00942558a23146601c42488a2880e30bcc2248189080a00c403685310cfd00fe023803f004a12ac0218a3b018229340388491148501c617984490312016c2028269006201fc52b808314920c940b9812f0be617ec2fa822d0c321654328840d00e211d451e83a11cf103062558a3b0922) (ReplayFast.packedGroup 6 0x2e8209fc409082501ae017813f0b2201aa43ec46d08de275243bc915122611bc4f2447787ee0fa423b410b84de013c085472d91960402147c487051d1a463968a4c825b04b4348472d808605845004677824e37a2339c22704c916f621f84948a0703942928242883b0fac1fe84d688031074141401980321002268c0e51be1133e1f6847a8807120c1d38402898b01cc33944c382860f040b385bd0ced03d626784d101e913066858d0f056e2caa23ac4c108ea140a260cb1316160acc58644b7896e1e643db84c30e5912de25b879709821c9225bc4bf098912ce25b84b30add21861938ca690970cac66245338a2e0e6c299484780e6375228fc581068308a413242dd89ca140214fc0b1068102de6fc8de480ff148428e856306ba01fc26880b7053e147a00cc01905b9210e0a181fc903710b42b7481980e6171a144c41b05111dce19283311b75171e24284990b8e068a37dc16d0cf119ce2438e350ce6068a18dc4af063516d62da8d948d0f0e6c25f8c508d0300e433d42d788b60b5a27fc4ff0cea190c206467988ca38d4339c5ef0b9d00b60168042880715ec20146298882125a22cc3910c51023622c808c8ccf105c33944a584361292218c4871c450e2e290838a821713c4085404f8862013a2acc2610ab11946130891c8c8b063c636461d830e187231cc8d1028622b231bc79d0f4a0c243ca4187830e18da313ccd50c4e2ffa0c3c191030e06345cf46378c6e2e8c0c18bbc8c6f063c4214623993a2f5c0c08d068c0f0e7c1d589ce89ab1354077859c8bdb2e740c28c568b6b36ec1968c548b57338c64c81551aad16766058c1f02aa30ea26acbb5174a05545f144bb8c46181a249c4e706eb10fc1ba44458af616ac250442b8df61a1c0b0815319f90c56215814885fb06c470440cb9cba0d8a046c42b0919009e2ff84450aca157c17e8027088a032c31c808d0c6e089418a865109260c1417f82830385124e32288a70fa2233447288e30af611260a18492862b1a0431642fd89a6151a013c02709a90ac664a8bcf0302340a013c445011a0c54013863700b72dec5908155161d009e15884450c720c5418185290aca157c06585470c6e07ac31880270976199c17e805b05160bac00485ed19e6054c65d4315858211141588529037a15942af8639011a18dc2a381eb004e0bf4316831516262b845818b0b080a1dca18ac66d027e1a6c33c85b505e20c5217ec6310d02112440c868d103618c422488190b3a0bf4656481982a605846768819177102362b2855f0119210e0c4819118dd206e1788cad02b6317a340c6310d020624346481985e20bf23b9c2f100b5023622c8333011a038231cc4450c6e1442316c6390c59199e5db81531751188e3118c7103122ea231cc189031e2c0a303cd1517f20604665459d880a18c40b0815b00b62e72288c51119fe33540a98b868a23144458a8155164d14460b08666888b111426ac63702b1111610985690ee6144431c84610aca13541c486df0c0e0e3c2a1859b060a0f9c17f82250386111432281ef0b3a206404780ad1085181e2b2855f0c0d1356288844f0dbe13540e185e588520bfc24644d5890211843b98213044a15942af86450b3613542a4838f0bca06940f7808f103204a44218609015e259240cc81b1032211621f8616908704a4266482f99f2054c66445118ee620bc2888368905f1dcc411c22906d1179632285e50c12185c093843f10fd208657482b315e1205e15c82b51b3d1f0e0c5817f17611efe5ea8c9b0302341236ec6dd0cad1ef6198832516ed1dce18187698be2166a37dcb23162205545c046f39756054c5dc46578cae2b840c28b028dbf106c2cd46dd8c621a040c2868c8d23012434846578d36060432b469b95c60554578468d9756056c5ce4687999e056c63246818c62054c0b081811771194e61081530ca518de21586368827104c66b466798d2056c66a41598cfe199c5898b0102b22c1a333c66702be054459246678cce2d1a33fc67f02c6055c0ae8c668cff19fc62d815b192519fe0b0815319c119e65af8155163d19ce207840919a919b62058411082e364a335c42b0295199e0aa8b1a8ccb32b462f815b1615195e59781551631195632a8b511612055458e46558caa32740ad8c5c8cab054c0b08ce48ca730840ad8cd71c1a3052328c5650abe17fc1ea85468a9f050c2a745e590fa20644d08965024e15e42f24645902e249c4b1899f133a050c2bb854e8c73134c03f4637829208942ff4633888611044e146318c62056c0b08c568c6331cc0a98cdc8c5b2b940c18ae08c4f060468b406795e6019c58a4623830619e225dc411080a3322046c1e70a8d01be25d808c80b711240c4805b0caa01ba310cdeb08c90e5e1cb89ae89eb086c27a461f8af604a4714461d97b234240c08c9e863b021c18e461b82da119230cc4e703f1185e2508ddd092d184e15a8be88c2307f4300819e8c1315ec714412f812604ba2f2c4a50bca3862303c54903d60422288c55f0ad2134c28840e19c1203845f7460584e609c41614445888a06ea2dfc4bf074a350a045cb85011616fc17982ef1af518062e685e08bfb09644c545d38732174a2d3c6690a6501de2bc84e500ed02360468320841b06c41068242854b0a9402840fb8b4e03ea04ec09d020115b617082ef17d9)) (q (ReplayFast.packedGroup 6 0x2c3c01b8b43082e00ac30287230232181413982771cba1db413a8b6b16e62d9434a83fb003e099c0ff81b9164208b40248513061e0c2413e85f30b0a160c168836a806f09dc5b986050e460fec00f827303822ce40db81b91cba08b43b6851306121daa015c02b006e2c3a2f4c4850e11179e24287188bc309c413b85d9986e362c626832d1b650d561b483548b9b1d2472e87a08b83097c13087028b7b006c1fb858f82f238ea2acc4850c1915460fc81e6837706ec0804541840e053a289c27504ee1d2c268876e89d71a340b086f289971d0472e879a893b09c413986f70e5212743b844af895e1eb42bd87b0895f15dc2bc87aa893b04e423a41bb81b206ea24cc6bd1cba1b0a02ac27504ee015224ac4830c11118e1ae84eb06a911462348498889f036c4ac443b84e609d4240848306021e0a202c3e907ee09c413a84050ee910de0ed8c8286470c8c21d41dd883211ea0e3c1c703b6079a0e3c1c71832072460341c7838e077464544118a8214f42b7440588f6022a1f7c0cd0756093c03486768713113c228856e86fb02bc10d80c886f312bc19043778cda199c657840519590d7e2c08512859b15fc166434182f205d422e8242865f30540e38c86800319ec000828285770f6431f860305750c7622080b78af602da189cdfb09290bf627884ca85af0de403740c1810e0de418e82fd068e0fd406042af82b61312060c0c10245001617880051666001417882af02c231ea157c2f1000a3492142c4b3064109ee1be82d680f30dfc07f83ba800b01e43408005185201e417582f304f6001403c868102c2301a03cc2c106ee2ce2002c005001619ec157807906be34ca03cc00500160a12002c3ef055e0bac1798005086e01e41c4828280f30b04002c313065e0abc1a08d2f190e01e420880051a3d0cbe1f782eb05e6118a189c3ef055e0bac1798437093a0abc6418d2d065e34d42008161062512761578e7107130b0433d8001071234ba21bc4371a6e0bf469544639a520bf46984437886e0bf40b08c84886f058463f43ef855e0f9c1bb828287130584640437786260d7e160834182c2320a189c2c11a650abe17582f3055e09ea17ec379064109ee141867b07ca2cec59a8009000209ec59b42af85822ce20fcc1cd03b6077c61241e783ce072c0ec8d2283cf30cc0e28c2a83c702bc2c784a482af12d40dd40d3858e146c06982c902ae18d4087861505ed067e1a982ae82af38644a183768227055c0ad850081bb148c6fe407f8fae037441f807f02d6044c3e087e502da202408d883d107215dc242819f03c62104189825b08d6391c341843f06bd078e41e848501ba20fc2bb807f02d615fc17e85231c1217fc3ff81a503ce084c0a184e70a8e10fc0fc846106be17820cfc83d01ba20fc08987c10fe6095409c8193887e327206ec58106821fcc0c988410fae04e408987c104aa01fc0b587e502da20245f28e090bfe037411381b70ffe0fbc0a1814918b9064e3eb883d033e064c3f2419f88d615cc3f981130f820964189807f02d639ac7238809023620e20c9c4850d06197c075407f8fae1f9441e8485032621042b9831300fe044c3e0825b08d6067c1328581107620fc093843f092a198c32182a6833f089411387f3107e04e421f8116807f287c01f8a56832701fc0c982270bfd02e60ba8d71002e02e20c9c83f107a1f5c03f87e5090a15dc21f81130f8217fc11287f304aa04e44478117832610dc24a407f907a0e2442087d70afe1ffc08987c1022e0d043f98255042a04e424e846309be155c274883700fe1f940a1819f1c1e059a03fc3cd0d561ab4220881506ba01fc2b7850f01ea12f441681e30bb218843f2449d8afe0d043f981a5034e20242918bef1c1217fc08f80610bc6393c2b785050a8d118e1c48841022e1ffc2bf83410fe608543f28485028621fc0cf4117907e0e2442085770ffe139c2bf87e5090a050c21f82190c22067c08b85cb1bd6156433886590a2a13ec24a84bd08c2151a1c4c3890fad0c4e08983130f810e2641e846b02261f0412d85730ffe1f940a18485033e17246f585c30cb2064c24a8139087e1fcc28f883e86270ed440f42358292051c1f6831283a716041324113903e044c3eb419d8b0219ca089c389108211bc0898265107616041d4883f108a20f2089c389108211bc3f28213093a1fcc112851f0ffe20fc0a184e70ae2044c40480d9046a118c2f085cd033a05ac08d823f0772074a231ce6508c6222a11ac4e7028604540fe85e10cbe20f424285bc8227094428c816d0bd2044c08a82350bd607f224ec1390712210412b846f08fa327a1c4c5ff07121fcc3eb87e5107a225c242881f08da15444048be1071e20ec2bd860d0932043c24e86588aa3121409c8249032617042e18deb0bce196c0d0819f0226050c11a87ff0aa2089c24a843f107d225e0b5816d1c762022447c46d103d0e263f285ff071220243eb816d044a1ffc0a1851f107e139c109883d0aee10fc2428611033e02b405a8deb106e19641e68495030e176e2ed81748713148c1c4488b83fa02b472945e984a205b428c819d0b9617242ef85e91c9207f243fc60103f1144e11384ed0a2502e61f683f5037202e2354c21d04461fe2353c06f1cb9008635486a7004111c623881228b232eb40bf8bc2882710740f644098322) (ReplayFast.packedGroup 6 0x1d7c26880470c6e1e941cc83d10c7e19c402a85df04e639743a2802904e201ec6bb4047803609cc13b80470f3a39743a287ab095e00a404c827500421d7c26887a50732033c13883d10c7e177c33880551b0201ee1dc8e4d034a1294357405584e609dc72e874509ce1abc057821b066a13f2023c01b0f56033c02386ae8053006c3d5801b04ee09d4010875f09a21e943658099019e15e467883bb0c76183c38a82cb0f16026400d827704ea00843af84d10f4a0e6413883030ee209e41b48d848037008413a827700520e3c00d83bb09a201ec23686da8037025423680550042006c1fb858f0db5025602a8029071e008404a84450b7a1d6a04ac0cf108a09f203dc27304ea09dc268875b088a120424183010ea1015604c80cf07f60fa4138827509ae11dc02a84bf01a50156014802104ea09dc3b384d1077100a61388275005211dc045402987d200a42918055004638242bf85ff04d6152202ac0dd0053015404c80210eae0e64129807b0052153203dc27104ea09dc6d08d8105c636da014c4bd04e209d404c802100aa1d5c1cc80cf0aee09cc13b83090eaa08b412f84e700f611b423381731c720d6c17380ad0d4a086c27e86750cde168c2ee81fb061a025401480c680f709d403d8da884a70fa41fb847a80f70f141b8807b0e0d08b613982770eaa397439840ed8ac6152206fcd8d17c60ba46bc409981321e6401087530b7a09dc13a80210ea613443c882710d820e7c3c983bb024e022c3ca84610876183204cc0210ea614a413b827509a20ee4202407b890a38f2010c0df0042033c04c857107f60fa403d84d70f2603b425b870f080a0ee41c2855b04ca089435684490e7103b63c9827101da094c23b8d9681db1464076822d04a711a43ca422d84ea11dc6d840ed87520b8c1b5853081bf008403d8099019e12fc1fd83e909ae09c413a847701a70c5c5f88d7d05d62f9a010c099019e09cc13b87750ef6037c72e80d3003e005400d800f04e609dc72e87350042086c076417784e609dc72e80df86c600aa04cc07b0f5e01ec06f86d10132033c276879904ba0f0c2bc822d0f520e4407d863b0c961204170839101f605dc31d422d80f6037c368844f019e1ebc2bc83c3071e0264276825d0e3a0f4431d864b090a1ed20bbc62f05921e0207dc57907a1026613a82770a2a146c04c87a881bf03a41fd83e900f6135c067801f04e2003c13b822d077a05dc06f87790eea028c34340df82ee094c28c807b01d208b41de827f07f60fa426b80cf01f605dc12980cf0ae214643c9812708e6118406f40fb8ae209c413a8277097e36ac6dc8d910a6a0b9419680fb0d0905de03d822d04fe097406784ed0f021ea43d7857902ee0f7431d84810c5e0b24170c5830f1d09fe13f83b507621e6213fc78107661dd2116c07b070a1454116417384e209d40b98d611ab20b846b540df80f603a41df80cf04e209d406f422d80f603a41df80cf04e209d423b80df8b4e101404581270f02094c2df407b80f609fc11680f704ee148400a83e907ee003c06f847b0806093c30e4403819e0fec1f483f707e21ba42c586f70dca10fc201427f80f601541c7827704fe033c363857907a2190432f86cb087e379435b43ef89ca16b433043558f8617b2069c4e70e6901ee07b835500f6034c24184870e29034e25780d30f221e8c3d283a30942190432f8e410ddd01ee1e484af04ba033c13982770eea1dec3be85e90ef211641c8851b0eee128472e863b00f61cd2069c3ef0726034a1f7c25d019e132c2e9879286ab12bc12e80cf0f061e243c58787078611641c8851b0a260f4427386430c9e121438540f7860603da067c0cf06aa1d8a067c27504ee134406783b90b99033e2de80ce86ab1eb43bf87b10f2e0e8c250863b0c5e179c25780cf0bd60f0c13a83ef0f6e0e2c3d382c90a3619843c6864b0f3e0c0c26f835487df1eb43bf87b10f2e0e8c25086410cbe179c257845081ef0da401540cf8d9e0fbc3d380cf0be61eb43cb877f074612bc07b80930d610fbe36787ad0efe0fec1f483f707e209d413b84d10ec612bc1f785928be71b3c3bf83fb07d20fdc1f880690b250e1613a8277071a026c1c245eb84c21c622e6c3fb07d2135c3bf87b10f2e09c413b87b708ee0ebc2348db71b1e0cac6e245a784e209d4045877a8b0709cc13a830082ef15e40bb42f984aa0be2276c27304ee139427644cb84e609dc27284e70995144e13982770e6e39743c2406d8af209cc13b84fd00da13b627385cc893309cc13b84e509ce12621b5c5a70c790c3e291854884fb1214388420b836e071a0e0c01f002a006c0078020829b047c2b74119831e326a054c4ed0415016e06c823e8093076c0ec8c4c805709c413981c30056053401bc05b105e05840ad8c62805700dc0158b7b02be2c3a015c02b044a2d0a01bc02b044a00dc64781611a8d00de0ae8163199100ae138802b16b632a413881611b0d00ae01b802b1886318c0ad8cc8806f18140158723006e01240e281611ac900de302802b006e05840ae81531a8e07fc67c40498092007c00780a6806f0fec00f800f036e00dc053804984ee34b4613832d0ed500de39181c5039630b439181c5039a35a43998723034e1d2c1fd801f036e0fec00f83e9001e137472680a88057181439183fb003e00ac0db81188057)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec0b680c702fe147c3b08579026e04d400e8e090a3e1d8403d85ff042608943ae843f09861cba01ac05b026e04d400e8e0900f61bd424285ff006a031c09740a182861b5a01ac21300f6147c11286990df200d436b405b826e04d400e8e0900b61d6409b8135003a382403d875d0bfe15ec09780c70a3e089435187610a9e1cba02dc05b049e04ba02dc137026a0074704807b0d92121409780c70a3e17fc11286970d9a084c35d8035828602bc2738610803b01ec09b801d026604d400680d3006a033c37e81430ae6031402d82410d66145406880cb0daa096404880a11839031606980cf0dfa15cc03d8035028604dc09986d90a32034406286d5034e337a068c07b0286121413081330a3e1be434c843f09ce39845338e2a819f00d41f583f908f201ec0998135028603dc03d8035028604d40998354806b01ec069848507d60fe423c8137026604d4067803500b603ec39e86bb0e8e1b5c1d0825b0ae611ac6738c9f02aa0342067c3eb07f211e409286d7019e0442092c07b01a61214130813702660bf409286fd0d321b6437585730a320f1c05486f909ca1934338843f04460b72054c137026602a2097c133026a024e66d809318dd04961f583f908f204d430e8137018a147c1128412822304d430e40d387d60fe423c807b026a1ecc37a80d302861d0c07d875d04a2187207dc137026604d4120823f0ac612b2069c137026604d4069875d00b61b2412d80f799b631740c18ce681a701ec099813502da094466d40d18626391a054c2270151033e3a382510e5d032e1fe83eb07f20fcc2ca40c9887e126a04cc133026a026432b81850c61031e06380c90db2095435f40c98492092c35940c78daa1c8412786b8818b031436a872104a21caa062c0c5049a095c36c40c58dfa09243b240b5846607cc0fa868e815b0e9c37340998266025e275869b15c102560998095176605545eb4095826604d40c08cdb0127054c594407b812601ec3828097012a1bfa04bc099044a1c04114871709ce1a74109809700f61c1409981350e2615dc21f84fb0cde1774252822f0c622cba04cc13701321bfc0f685ff0a3e107204cc07b0e0a09342ff871a812f04dc25e8097037e07b437f40978426024c25e807b0e0a04dc0998135012e1bfc0f78229044a023c38b869d0e021c4c2bb843f078219d433785a30bba031c252822f0c61025e049807b0e0a025612486d2812704cc32a407b826e04d402d86b5012608fc120855b04ca1a74099811d0ac60844380807b0e3608a438b81250e19024e09b813500b61ad41fe83eb0dfe382411f871b023e0964049809509ba04dc0f38ca0812b003414340938d6a1bfc12c8137003a003434e80a1012207e4604403581ca00d203dc137026a382203ac22504c901b62ae826480cf15e41e0405589ce02bc2d085df0ce2031425284fd011e397a023c2dd00ea0a7a01ac137026a1494123402b871a0e1c29083be803f0da41374015802a2d2c15b8d56802b0ad41598b50801f310c023802b002a00d4033801f04e2003c13b850b188608a439280a70ca5011e33f8035988605640368035008e15ec0338055002a08a411384c70e3d00d601a801500ce08a4393406d80ce1a7c28f801480cf00ac0078015003e06f405383fb18860564113850b04161952023c04700ce0054114849c808f01b43a2804700f601543ce87ab0d5e13a405a80c90b3e1c542ee884280f701b402a801500f6011c35787950f561094094877d0746133404b851f0e5101ee3b880570d5d01b600a82270069019e357805504e209cc3b88057167e2d041598b4680ab084c01a404788c6005201ac1d3002900a63168066804315942a4401b8572344a00ac05504ee09d401084d100da00d40148129019e15e400f8271001e09cc00a80a30d82126402382a70c7e16842ef86710a0213f461b83631cba1af4730815b06f9005600d87750042005472681a5006a00a4067807b01260fec00f83e9001e09cc13b84db014e06dc06585e08127008400a8523003616cc39a407b825215e427380af04d1008600d80210e9d01b600d80210e9e007c01a800f01d2028c0148129019e15e400d827104e609d413b84d10eea0eec04983a7025e311461c83630656397427a873480ab00d411180ce808f011c1c883a70d89011e363839d0f4500d600d81c0802b0054014c01b0ef500560bb80cf005201b41d280fb0c7e19c40108015008e1cc200ac0cf005201b41d280fb0c7e19c4023827704ea134439f83fb07d2135c03d80cf0af201b401483a501f618f433485330a2e18ec307863f0c4a190c32380550792005413383f104e609dc2e0814f0e06121c0398e350862193c16882cf09be139427084e30e760d6c35080ad025216a41b980d1066e0ce467b840f006a04b2036c07b019e00a413b827500421d9c26887a9072203ec31f867100da0fec1f484d704e608643a48e5d0f420c241b18db280f7033c01484bf00361e0202ac0f700520084067827504ee1e3c3a8878909a20e9407d87870c7e18ec31586710c5e011c28984e506120cfc0888dd0808f139c10c859880531dd400dc0990042033c139827504ee006c3af84d10f4a0f141cc84af0f56011c31b8e5d0e8a097c27383d10c7600a41b882c70c961e2c24085828053033c04c801b095e1eac13b82750042) (ReplayFast.packedGroup 6 0x11746b8412f9ace04bc665420b83162f3a0e8c18d031e2f1a0c1c1d1067900a6014818302c605743138bab031231ca0e8c2eb03a107ee6ac8b53057235b205ac3bb016a0efa0fcccc902c62c3a0facb7d1b8205846654123817a048c6e541838562060c0c4864483072e840c18bba83e71954288818d032213ac57040fd88ea03f40c781ae83db276c4e5898909f224c20f3c349022905f6030817c83cb15e42b889e080ff176403f41e387561f1a0efc84d012222620ebc1150a4d053e008814e839f0d241b34087810e0c7a0e0c04b028d06be0d788210572184a0d7cbdb17c60adc57341ab87ea05f20d4c3510065068e02f831e833f17e4620419b97222e641718b92833311bc72b419793a6275c1d68892832722841d2889a82ef116c01e41738a0a142401e4171961e332415c8ca8829f005c05f412d8a0e143401e404d809a04b207ec0fd07be2d841598b66803713040a7801b1659053e15982b5165d005600a814f1a9d05be5fb859717bd016e02d834d0585055e217854082a30d0c01583ba829f356c15c8b4c8157139c055414583be35a209fc083036d04f61c1845b05bd04ee1c0814c826f08f40be405d8a42039a012c05d004904ce0c6812f83162fe2096c35312a102ae0a18219015504960948057057503162a880c51811012e0258032824708dc0194121802e029a08fc061006502b605688e311be11a447340ad8872265423789a2803b00740564115803a0e22088c01d0509041600e84108207007423840f7803a176a060c01d02ad02ce00e80c0813b00740d74087803a12ca041c01d096901f600e8e5280bf00740434053803a2ff2022c01d0139010e00e8286807f007403e403d803a15ba019c01d024500be0a184c4804b374c01785d0803b00cc507801d004900ce019803d003b023c00e403d804a27aa019c1610085007600e80530d2100c600b817c805b07940ff822a803b00fc059802d127e0444022801c805b00b41c785670ac200c42a2811080630f2c1e6831b005a0f2c059803f137223c401980310956017c52a8189147500c6018818f01ed00ce50e8a0f1432060c1b6803c805b02cc01f8083020600cc016810512d100b6090856b04220504016410591e226140d381391479040e1e583cf050202cc01f89b911e20f34149813901ef291c1b68a4881070494088403f807e0072022c38f023e011201fc38f023e00fc0888045822a041201fc3cb016604b407d812f01ee290c01f804514920a44255832514aa28ec507818911d500fe1e683cb010612a418d803e81ef0074059838f0ace15841e584910206291c2a2830b0c16292407b8a1e825f04bc1c8813911dd04be09c88ea8207047c2c68102825b24f41c8893a822302cc1e580fb022226e2022c3cb1492290c0228a46824b0e3c2b385610a9104561c785670ac20f2c1e7854b0a92020c140858d09a6366c5528ac5008a2aea088c9c1073626c207dc0fb074a0e444dd40b18162399a07dc9b5072a26ba07bc36d065226ba00ec0b30796007407b83a7072d03de44183911101034e1fa83e708f502ce06980b305d20b52069c29101a502ce0598aa105de285a07ac41b08f5034e24880d315560bcc50a40d385da0bbc50e401d8796007444888850732225200ec3cb052a00744d840d18cf60a0c00383e30555033e0af815d041d03361aa8cdb1766060462e406d844a01b4106855b04c9032e11485fe818f0394292811b048601946ef84d080cb019422f8178818b32840e78c78816b14842a340ad8852206a007c00f0e5902a600788ca8143003c07a409d801e37da04cc00f1bd90256007847e81270bac1788ce880f704a418e405b885a067a02ac417027d00d6241836e803b0ec4303401981aa0272002c019000a01ec0998135003a00d40b6814319b500d600e80350032001403d8137026604d40a18cdb19be08cc0d386d50a3e03442bb86f8803b00d400e85ff042615fc00c800500f604dc099805505fa067403a805b02da05c40b786930dd61be434c86d50aee10fc6728c9d1a3e011c0a2813d027606ac0d4812c80b7001409740558032001403d8133026a1b5c0b68092806b0064002807b0dea05b40974019826e04d400e8e09000a0fac1fc86d908f60442002c00f026e04d400e8e0901321b64002822f0dc20fe41f5847b006a01ec1fe83f3001a01541c783b705161b9c00c86ed09f21b8c18185d704f22efc68882eb1a19001604c86e107f20fac23d8137026a007470486d9006a01ec1fe83f3001a01541c783b705161b9c37684f90dc60c0c2eb82791a4e00145e240558212041c0eb808b0c16153201ac03500b61bc404a83c30d66049c09b8135003a382436c80cd00f60984063822f0462147c34c86f90af2028410982250dae139c02a81e303361932050c5ff0039025602d86f107861acc0938137026a007470486d9019a00d403d82610266025462e8c790332065c37a857b016a1b5c05481930df1025602d86f10d66049c00e807b012a1bd42ff84850af6084c05680a10b9e068c08a83fd07d60fe41f986e70aaa1652050c643024e0f5a04ac07b014204dc09982fd0dd61bd42bd80a90d321be40a8815302aa34f202dc035026e04d400e8e0900f605b43ac805b012a016c03d816d026e04d400e8e090d7e2e8c034874c80b704dc09a801d1c12)) (q (ReplayFast.packedGroup 6 0x117409b40878d4e372a02fc05f010d06a60bb81a8835711b430b41a383222c22031c06305b505760ae823c810f068c2ea808682bf10f40af413f80c208dc0d5822c810b021409f40ab887e02aa09fc2e10baa04fa0cfc19f08860c220c0c48506e9006e23a801b030206ba13bc277065e0b4212fc37f04bd0ade15b82eb1af1060e0c1831886e7158c2ad82b0851f22fc46188b7051e228a1b8c475035e062c00a436f937e09cc4d4436d883611ec2cd82790512114c0038e4a86d7110c21f899c83e7061c11a81f286af318463482eb173900966af8d6d193a00945eb4355873e27620cac13904aa06521a9cb7d19f6056c6e0433d96c22d5c1758ae6839b073468d8048867322fc45e88a3118a13e445c433782060ebc488430d861a1f5a19ac14309450cae1ab8536864f2fdc57681611751057e193832a82bb05745c0815f16210cc62fb889883df0e4c1d489d0804b063c01241db8af6375a09ec48b03b502ee031813c80b702ec02d40e581ca07ba101c185040500c62f18030804317c401042d785ae12544554021804216da040c08107c20cf40da41cb83960ce419a8326864b11540708e2c806300c401e42039182080c464430f88aa38b417080e0861b240c46884a312090af619283311295051646b87dd09ee243a024c145009216246084145985a051464d42b9857a0b041374055866e01546588407195909361a38345057104ee02f813a847715cc3284239834e07da101c43f0471065e126824b0bf9064e0cb8193074e0ecc4f140a9813e02a20e2c201040608ec0a68032837707146994019803206ea151c1e50aea15ec4f241a9835200f2010c55f004103b62ae80ec845f0c0c2ea41db854608ba060c0c103b611d20e4c655061a0c3c0e48c8718b2056c582435183fe00da1a7c0ff006504860048120808f10fc2bb804680df0bf40378e5c8353014c246413b827615a41a78086827704542f28087027606a219ec4b91ca108ee019823b04590cde02a8415081636520e5c33703960cf219ac16106690c4e2158335064e0584189433f810a06d2193c773064d0cf64308cb0864f360c1938d9486732d7419b816106550cde669884b19550cae6e18d8d065636d219ac7bd16b20c9c5b1433192920e4c49d4325864a24f41c8893e865b10fc24b42e59b1a2fec1728da6842331dc18e8210862b013c0a481c1062a10bc08e832982760d6a192c3a30732253a18bcd7f028d01be18b806e863b04245f084208637052401b431782361a2a189c1cb10c20c3e58b8cd702b631aa186c1c503b634e40b08b3c83970cc41928cc682ab072c13b8155061d072e13b81d9061905560e5815519bd0c3e60e815518110c360e281551835093644e824d10f107360e6830d039210da186cd35038a33320e6cd691a3a073464d42b785ca0bc46d64163817a13c415c8e5c80bb052402985230292051c0e080530022004c02e415d82ba058c66742398b6a3834623832b1875030621188171aea0adc6ca403188ba08e401880c0853b0a741518360854f0bac01742a581760a9210fc6a90fe2087c414413382660a9a130c46f0a320982185c01300950c26220891285d3150c23e42e780a6096a170c085036d0136026830085bf23c447482d9881a377413942b9827600ca14ac2b90fba08643e742719c9e0612123c5ff08f907e612381f902be0b620bac23500da35c4138817480970044073804a842b0a5423e420b904e11ac41541d183a208541058c9483a308540e8840885b305745bd42d7890a182216ac6a90fba087c3e6422d810a06e210acbc7191a063c69d41338d52087c10a412f89aa16aa077cb9d01de301208cc12f023204ca0e3c18b031a2ffa08cc1910231061e0c3822c818b071c06242d184ee3272167c11d02010b261f184d8854f0a9c3fc42bb8372175404e42b98446085c46b427d84fa11f215ac29108f90ace01f80a6854f088c153419f91ca10fc471419b8336067c17582f118690ac620c81150a7211e209dc13b04cd022649f89410fe201ec48b40858112021401942818c660a0210ac215100d093e2bf824e82ef115c0bb42ab91be23c447987d300f622a2153c2190fdd0a7e23e857d04fa143a049ccef01262ed214ac57d0a910a4e5fa80ef18910a46013810485170d8c6e582d71cb905f606c817c850f158c2ad850e850b01ec46a41d78212040408281d68507121430f4281932e10fc4ca427f910e10fc444427d883214fc08a847a84f30f8c267427784ee07640e28c2884ef347c0e58c30801f001400741e58aee079213ac57f061d09ce2bb8de684e30fb4008814a83c307846168c9b03963472135c87100e62232012c2eb004909861d4826084d309a457582e315e509a617882e516dd099e02f811084c315d46e6853084bf018c16c425b8096052a12cc1031205075e06d81d684a7234c0a188ae849f148401e42438286090c73041d7829a03640eb4247991e351c0b08b4284871804423424185fa013c72e41038a5e112a054c0a9020508fe36e865483df149429641858f7e06145e0817f175106160c2818b18e106ee0dd81ee847b2d146a48161192108ce3f381431005028e01f80a28463050c423421b84362492117c4ef086506260c48d06803f007c1b3422d8c3a16440c2818b18e904ce5d4813317a9086e0a18960841b) (ReplayFast.packedGroup 6 0x982008c543185d002600480130045002623e8099001209d4716400988aa00440bc8e2d064a018425881b3003211540088179064a018471681b3002e0194004802b00e203941dd402b8a7a0eec0a8852c802311540bc806b08aa05e400b832500ca0024008829101a606da008c0610ad200aa004c455026a11f40be81791c5a04040198009002239345f08121056a06c41a6808081331064011408f91be11f406982790bfe026449b8019011e0954124887b1c76260a04cc995124a12142ff82131026032c11289970502258410d814909ce02bc6338ce502fe1842047c27908fa17fc3118281011e089c04ac1490199023e10d82270501022615f82fb0609021e084803e8107046402240818152028a03fc0ef18b901e602c813f0b36061a02cc08300b100960c38065038e009203bc45301e901163fc88c7008a230a03ac97b00da2622038c0e3010d01ae0a7811e80a7158c2ae805302e1014600782cf00a1016e338844c80ab146c1e283ee80970a0413b40458f9a04a44648045087e01da022c4f305a9008624184851259004e00983e303f2089418d401980b60c3a009c419004211f40fc801908360f941f18003008a08ac02d803700aa052c12d80e1018a004c02587f906f6080a02dc13f064901161f1835f0635010e11f88ba8007000c021402183f2008420c82870429008600c841b0832007401080f1008a01240b788748043106c20c83e70456098c1f18303058611f4010804f027603b402c832a8033106c20c83e708c2016c1c7847d0afe0edc03580ff01b2035419085d900fe006411680c51296253412c8918803301d400c406b87c6096c01b405b87c607e41318109003a01d418d4059838a0b8202ac3e707c601c2022c10901e200fe3dc803f00aa21b201fc03f10de21ac21f88690252088c0d48864807f21a4432886b0af600fc42f83ff0c7e19c402a886d06d210f4022844d10ce2174137828d0249015601f885f10d221ac2bd851f10b60f6c02b821d060d00fe434886b0af60154436851f10b60f6c10e8e67016202bc433885d06ba00fa02ac30310c621a416c886a808b21a4435857b0252088442d85ff044a2164055885c807f089c08540318af637e4139402d88a60772006c003007e00b406b8107006602f40e0800d006100e604489368063016401b80bd045607ac0de80e9069a025c1b482c106060ad402a81f30a2201ac16d82f10cc900b60018005007e098c04c8095069e00cc06d802d014e08940f5831500a208f4152811102ae067c0688def01be057a016c00304520aca00ec0030565003611480a680070024001804f02ae000c02782630012001c00681790bc6117401e803706920afc00e400d800600b415f83050006013c016803106920d2c131800b001204f417f81ad007a003415880d308fa0414127852301ce027c108808100f1003601c800d0a220da420f80451be6026c081842a806300b4001800700620aa414e82ac806300b415f8002805b000c02780368007001c0188145000600c402d811d0072002400380a5044a0814100802d068208fa02dc039058500c6001800b000e023c018822706ba02fa018c303023a098c01c8009000e0d8c05e834700b6051c115803103d6027c11f82a106260ad405a408f80060da408e82630012001c11482270a0e142c0a382370062072411f82888007000c1818153011e0d820a9c003060600e40048007028a0294112802d012709c408c405f830e0734144400380be00e400480070126054c0528225005a000c0abc0970caa08fc0c88e4f0a21000e00480070006052c13c8186805b067c01b8d651992070c01681bb1175054e0498007028b089c052c147006d024e049805f04c6002400380a50452089c28581470caa054c105808503910296049805f06c9024e02f808f8012001c1b48229044e141c285814706b619546ef815300f30724144405f84c600e400382c30066017c1ae808f00f2055c335832880f3144404b865503220b6c17982f1085601e4049408f80720b0c02f835d04c60024003808f04261184727847d04f21da40a58163049a08fc11582d103d6137c076838f028a022c4868181115d022e149861701e61f6a02fc00700be09e4069814b014a00cc04f834f01b60d8c18e842b0a16072415e405f8066098c01c80a5069e37bc02f836302f6022c2858187039623aa052c3630452029216dc8f511e60b7c3e942898f9a22ec45188c900f6231a103cdbf040e0d646c4420785de0bb45fc41a9897e16c4264418b81ea0a2408a800702ad05c6103814882df17d40b7818b02e102ee1028207006602ec0d442d186d217141b142a18c720c320c4c1891ad90a4e21f88d50fb60cd4458416180d238c20a6c14d02c20c8a018c03106810846076821082bf237c47588f502be23ca0bdcc7717c203da078c0f102f60a4a078cc2d17aa03c46b1428f80d202445c7423d854208f2134c2cf1c2203da09fc201027e00ca12cc1290ab1082e14788ba833306641054245866217dc1aa423d812a01420e7c2bf060a0a941b3412d825a073a015c10507760d1401541119c0217540884237867e0f8425c83f502f209120d7c33704b1054e0f98e4f0db9007600e82ac826f04dc019409381260c8c0a9814c819f033c191414d84d20cf206fc2e50ada037a09bc061029a))) (q (q (ReplayFast.packedGroup 6 0x14181802b0bfe089401e8577007210fc023c8af11a600b46f2403d8fb61f543e587cf04e600b6021865880570014181851f05b606bc01687dd0fb21f6c0158844805b0014181851f007a00b4487891302520b5a016c03d000a0c0c28f82db035e11f4016822503f20afc16082231a960a2c0ea402d83ca0a54016810f00722434457865111a5010e6f585dd0cf900f6002847d0606147c16d88771be60794111840d0c7e18ec338860f007a0894149803909fe113429588d8807b07e416085fb03aa10fc16288fb1c6a22c201cc40d0c82197c31f867104460a4c079844d0aae010446a402d805a0b5c45788f91222234c48780730ae21942016c913005a243447c88d30906124a016c08b05ae139c46a401f809600a200bc217002d006e57081a31629006600e80c4802f02bc0398143005e0a5c13685cb0b9e16ec2ef85ef02ce05940fe81f71cca10c421a8553094e04c414c86510b0e111c3244015804e002e004823e800b0c1400b836900160014056801508fa00b200bc00508fa04640058005015a0052002c00b0afe005c002801f0072006c00c84ba807323843e888e3114e067c09480b6803f002c00b800908c2061400a4005802e17fc0058229044e0014004827901a6052414f80430a0a0732002c0170bfe001401c801f014210040b9853b040d007e2ff82270452005c2bf82cd0a8e006428e805e802f0d842bf80170bfe0da428582cd00321534113822900160c5405a800d00d6010a00bc3690016118400a8279001217fc1138149047d005647087d111c60a0c453400b802e15fc0058015008e006e2ff82cd07aa046200bc0390016006c01e8049002a005c237802b00ae04a41e9863f0b4207a44c0819d003e110c4f2401780720054005801b007a0134024807700ae04a45be83d30c7e16840f48079002e01ec4c0407980ae006c094803d07a618fc2d0807903d200545be8039001601244af807b833a0da203cce11018601f203bc039002a002c00d803d009a012442a8017101a384434081fb01fa095c02787f706a6147c1b4404d8092013442a87c700560582026c05702520f4c31f863d0b4216940f4804d00d20be407c8af308de26044ad806d131d013644f846f077e2e0a024c441035500f600d803907520eac01e80490f92227c03d887280930e3c00580150afe0374023403d871e006c005801500722f8401e857f008f00640c3403d874621f41d483a313aa15ec31486630cb2190c6f583d907fe043c4088e210fd9006603280f7041a0ccc00c803c8037002c00a8039003621343f3844108da18a432e86590bbe37ac023884f17fe370433e806906ce200c3e280bd00fa202c07b816d1a2d011e01c800b003621342368441002a147c3fa813919a9006e01c80150016006c016c1d3004f089c0f9401b80ae006c4ef836b003f2e1c1078af100ca06440c4401b888211b45c3400b802a00e4016819f0036243c3ec822300ae002c1078b7b05f6007a00dc02d033e005401c8047004e006c02b820f16f6022400f4047871e0e8c1d58393007e38fc480402d8072074c10982270452002c013838f07560074043400b921a22bc3ec88d30882015c02685b90b7637ac2ee865d0015009e00d812907a618fc2d081e9050a229200dc7db0f9612846ee81da802b011c23e85ff0036012400a81c3004e0c0401680c110460a22013c47d0ad2009c13e80c10511012636f80770601011e23e857f009e011c07a836d03ce00da023c2ff05f6013c23e85ff003600e401b80470092037c076819f0882093c0658227119210ac122801d00d5006e23e857f001201e400d804f047d01e600486df01ea01dc1b68185022a0d24180404986e604b413e40478a7a04b4082403980920aac02a8071008e00e2038c22503e501560c381d303a2087c025c17502b10126155800908fa023c2bf85ff047e013c0c58370808f0aac0c3804900ca0c0400e80468093061c2b2833309120c4409f81f2808f098c17f8059018a012c28581e08027384472c82630576027417f8e591c2206d411381b907ce123c3458e5d060601e400f80490089003e7088e590456098c04080710ff2003c08080d70456084c009828d009e0bf402a88c90f9a011c4614055809e073c049401380e2098c028810101b609a47088e59021208ac02987f9071e026402a8187022a11ec1b1801280ab22e445188c9118a2304461825d090a15dc02a409984de09041b48321045e099a038ce111cb208ac1318071018a02060ff82bb013a0bfc02840718202036c247837904820d8c0f0406b837a0314708833e80c301841148227126a04e44058879126a02444ae8923028631746048689028d018643c825503a608a449a404d842e050c0b440418aee0322005cde10aa63792003c9c908da23e2000c04d05d60184000818d17ad000602682e305d62f8c0308001172e385c5fb400197ee0b0473884010cf6000418283e307ce2bc4600800700162fcc17a831f02560cec1a185af17d21614020829b084e052c5dc4061809a0bac5d5404d97da118415b804d1c2e3692026cc3f17da118415b8cbf031e01346d18b6d1b4a0b047388401060a19ec1b083e31b5e0bd4003833b068604ac6cc85af0082161414d8427029633d2026c00105823692015c1990fbd008e1d181ee803315a4026401784a2) (ReplayFast.packedGroup 6 0x544a089390fe20b643fc4015800a0c0c00080070026089c16d800d04c6007409c803b030e006c007813f04ee056c13f807f00a6023410281368027001c000800d04c60074002830304560214009850b062e0ddc0f988bd11e61f4c47488a9119e055400b4013801a001c11580010026009c45e401384c600340028303010a0062000c00d000e0074002830300020b0c02785110caa025c17882f3032204bc332859d007e0764708810101b60ce2000c00d000e007400180050606004c0c1819b064605340ec8001004a1f344648035117d004e006800704c6007401d8005057e0c0c03281870026144404b805105e204bc01f401380a602ec0bb80630381001e009800500060c0c0ac8141002a00a402a8065000d00563ed87d30faa1f2c2bd8073098a171c162814d0001004e0028003060604a400981590282015447488a911e600bc4234013800a07e415f8003001a0c0c00382c500ca00a40ac81410bfe004c1d4815d04f6097c059803305ce096c0e08e5d0412160416481bf0089004e47f84c51169001e06781d48007000c0fc800d0bfe074c132847d1be61574003818703a204cc05c812306c5001e48687d90062243a001c00d003a001418180030fce24a448d88af000e0a3c438810904d2004c0c3805308fa1da40824013801a0074134823e800f095412488711c22248a001c00d003a084c0028303000627244d48947000e23e42428139002a089c4e580410aee10fc32e86590b7619c46f5816705ba050401c89c7022e068417e8255002609aa00ac0050606000c47c800d128e04e44d4896f028600b40c38065046a0d5a001c00d003a00141818023028200ac00180150041000e4de801f00061bec70889868043121c01c84650cf2173c2e48deb058a17bc2e1865904e60dbc07580210596278c1c589da807305040b5823e8057008c0a08073090e084c006890d04a6089c48780410aee10fc32e86630cb219c42f78deb05ba10c40d08909051a05ac0374023890e084c0068847098a172c2e48deb0bbe170c32c801f04e6008c46388f1121e1f6416382271216031c469823911b5008e002800d003e09cc18180eb005600e40108227077600b401180dd13820b1c4ee402d801200b2011c00500c2098c0068303044e008a01cc00d003a00141818e1102120e3c01c81ed06dd00e6006801d04d2089c0c3802d84f20252015c00d003a00ac06d81008057098c006800506060084113802b001211f402e80cc805700140068227018e0184131830300470214011805d0029008e6f9897d12ae065c0d38d2080431fe41b781951135007e48689bd058e276400180db003a0402001c9531132000c0ef825500d22e3a006c0050606003400f8021139224bc4268023044a090c4bc4023801a007c0028021109a088c4de892f060627240fc85ff058211f46f98d4d03aa2d2416282ae8043007c006802b004601b411285ff08fa37cc0188020804700342bb801f005600141818023005900c61118b94805b209441887e7046611b440c4023803e0034279802b000a0c0c011803108da24a4016836e8063003400283030056007c011843f0aee0cb402d865c804725a44b7891f090609cc03986630cb217bc6f582cb034225d40b5816d0236257200fc00d00560014181801f0bfe0894011803902521034320865f007a0cb4018846d12cd00e600283030056003400f85ff044a008c109857900720f6408781270086120c139865d0cc619c42f782f7058a011c3fd87e10f760b2c1c58800808f10fc03340438fc620743fe846d0ca100e631d86410cbe09cc3f180430ff900be2e7864307b1008e1098579008e00e43f48827100a008c24384e7028600bc4068847058a0b1c0b685cf10921844321838b021a078c70c4039808e103431d8deb0071011e419803d12e100e601c87e90462201201cc047108e11940b681430072257a023c03d124100e601e8921007225aa01ec40d0c7e19c42bc84a309ce044c72a4039881a18ec3078deb0c7e177c01c833512e20b2c4bb40398236140c0b581a508ca12944b840238fd2209c41988050432050c0178847058e172c42485df0a06069430c401f805611f4038801e801b00ac0028303001a147c41487eb106a213c429846d00e615ec328880700da08942ff880f05a6215a010c80b10a21f9c169884c801b00ac0028303001a07c403682250bfe00f402382a30252008c70c863b0c8237ac32f80211266273430d898c8043008401c80eb1389011e4ef893113c60b4c03a403d844a074a006c0050606003401e8df30a3e277c498897b1396278c039823a807b003401580050606147c2ff89bf13be24c44bd89cb042611b4057814300e6211c32885cb0aa6127a006c02b007a147c01185ff071e003470189b30756224a006c109020e003406b83630125008e1c781931c7e008c07d403d80560014181851f025200f401c893312fe273405782170286211c2e585cf0bbe190c0fe85531c3100f64e1892b135625b41eb80731c160a5a01cc46d00421832015c0050606147c16d802b0bfe089401c890f122622cc3ee88fd11ae04a42bd804b00e6387414b4039805617fc11280050606147c16d803d007201242bb843f008e012e1d182a0809322c4486833511a900e60028303005617fc112803d009224342bc80388093)) (q (ReplayFast.packedGroup 3 0x2c0098059003a00ec0018129024e1f3401f80c503c2142c0074009801211f470488f311ba23243ed83ab0496031404880108027091c000400b800211f42ff8005000211f42bf83030ed209e40698009001a016400e8e090016014c0a581d7049e0c2a005c00b0001001e0028001058207e423e857f01ea045402980368003001400082c10232001c006800500020b040fc8263003a0c0c45e82db044e02140f04007801a001400082c103f2098c00e8303000e004c113808503c20c9c0fa88b711460a9c45f4013858207e411582b901060d440f04007800a000416081188003001c001800d000a0c0c0008013044e) (ReplayFast.packedGroup 1 0x506060034001800108c211f43b4857f0016004c02c801d000e0b5c4648009018a00fc1748108800f0014006800106061da423e857f000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17710 : (runProg 6 (evenMask 217) (s17710,get4 s17710 0) p17710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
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
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h72 h76 h82 h84 h88 h94 h96 h102 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u72 Z1216 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1222 72) 88) 96)
  have u120 := (R u96 (R u88 (R u72 Z1228 72) 88) 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s17710 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4986 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1370,(R Z6016 u68 68),Z1370,Z1370⟩,⟨(R u113 Z2540 113),(R (R Z7035 u70 70) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3647⟩,⟨⟨(R u65 Z440 65),(R (R Z5158 u102 102) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1754,(R Z6452 u94 94),Z1754,Z1754⟩,⟨Z2806,(R Z7221 u82 82),Z2806,Z2806⟩,Z3876⟩,⟨⟨(R (R (R Z718 u70 70) u80 80) u94 94),(R (R Z5398 u86 86) u106 106),(R (R (R Z718 u70 70) u80 80) u94 94),(R (R (R Z718 u70 70) u80 80) u94 94)⟩,⟨(R Z2029 u71 71),(R (R Z6748 u68 68) u82 82),(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨(R Z3096 u44 44),(R Z7396 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4318 u87 87)⟩,⟨⟨Z1082,(R Z5651 u120 120),Z1082,Z1082⟩,⟨Z2340,(R (R Z6878 u68 68) u116 116),Z2340,Z2340⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7755,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩,(R Z4620 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5023 u76 76) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1410,Z6108,Z1410,Z1410⟩,⟨Z2594,Z7062,Z2594,Z2594⟩,Z3704⟩,⟨⟨(R Z506 u76 76),Z5192,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1800,Z6540,Z1800,Z1800⟩,⟨(R u49 Z2920 49),(R (R Z7247 u82 82) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4072 u76 76)⟩,⟨⟨(R u79 Z753 79),(R (R Z5440 u87 87) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2134 u106 106),(R (R Z6774 u44 44) u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3153 127),(R Z7586 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4374⟩,⟨⟨(R Z1153 u24 24),(R Z5786 u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2358,(R (R Z6905 u70 70) u82 82),Z2358,Z2358⟩,⟨Z3434,Z7804,Z3434,Z3434⟩,Z4692⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5041 u76 76) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z6192 u82 82) u94 94),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u20 Z2666 20),Z7150,(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3761⟩,⟨⟨Z567,(R (R Z5333 u86 86) u106 106),Z567,Z567⟩,⟨(R u104 Z1855 104),Z6624,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2978,(R Z7270 u82 82),Z2978,Z2978⟩,(R Z4164 u106 106)⟩,⟨⟨Z917,(R (R Z5556 u102 102) u120 120),Z917,Z917⟩,⟨(R Z2214 u44 44),(R Z6820 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3217,(R Z7649 u116 116),Z3217,Z3217⟩,(R Z4456 u112 112)⟩,⟨⟨Z1290,(R (R Z5813 u102 102) u112 112),Z1290,Z1290⟩,⟨Z2401,(R (R Z6941 u44 44) u70 70),Z2401,Z2401⟩,⟨Z3527,(R (R Z7846 u44 44) u116 116),Z3527,Z3527⟩,(R (R Z4914 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5079 u86 86) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6272,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2753,(R Z7180 u82 82),Z2753,Z2753⟩,Z3830⟩,⟨⟨(R u79 Z658 79),(R (R Z5378 u86 86) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1929,(R (R (R Z6714 u68 68) u70 70) u82 82),Z1929,Z1929⟩,⟨(R u63 Z3019 63),(R Z7340 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4278 u86 86) u102 102)⟩,⟨⟨(R u20 Z986 20),(R Z5608 u102 102),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6846 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3251 127),(R Z7710 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4506⟩,⟨⟨Z1309,(R (R Z5870 u112 112) u120 120),Z1309,Z1309⟩,⟨(R u49 Z2524 49),(R Z6997 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3577,(R (R Z4953 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4995 u76 76) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1381,(R Z6027 u68 68),Z1381,Z1381⟩,⟨(R u49 Z2544 49),(R (R Z7042 u82 82) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3666⟩,⟨⟨(R u65 Z449 65),(R Z5163 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1762 u106 106),Z6472,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2846 127),(R Z7225 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3881⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u94 94),(R (R Z5404 u86 86) u112 112),(R (R (R Z723 u70 70) u80 80) u94 94),(R (R (R Z723 u70 70) u80 80) u94 94)⟩,⟨Z2084,(R (R (R Z6753 u68 68) u82 82) u94 94),Z2084,Z2084⟩,⟨Z3110,(R Z7442 u94 94),Z3110,Z3110⟩,(R (R Z4336 u87 87) u102 102)⟩,⟨⟨Z1086,(R Z5703 u112 112),Z1086,Z1086⟩,⟨Z2344,(R (R Z6882 u68 68) u116 116),Z2344,Z2344⟩,⟨Z3324,(R Z7761 u44 44),Z3324,Z3324⟩,(R Z4636 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5027 u76 76) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1433 96),Z6132,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2632 113),(R Z7104 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3718⟩,⟨⟨(R Z510 u106 106),(R (R (R Z5318 u86 86) u87 87) u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1813,(R Z6560 u116 116),Z1813,Z1813⟩,⟨(R u49 Z2929 49),(R (R Z7252 u44 44) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R (R Z4088 u76 76) u102 102)⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5477 u87 87) u102 102) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2143,(R (R Z6782 u68 68) u94 94),Z2143,Z2143⟩,⟨Z3177,(R Z7607 u44 44),Z3177,Z3177⟩,(R Z4412 u120 120)⟩,⟨⟨Z1241,(R (R Z5792 u102 102) u112 112),Z1241,Z1241⟩,⟨Z2362,(R (R (R Z6912 u44 44) u70 70) u82 82),Z2362,Z2362⟩,⟨Z3463,Z7813,Z3463,Z3463⟩,Z4708⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5048 u76 76) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1505,(R Z6212 u82 82),Z1505,Z1505⟩,⟨(R u49 Z2707 49),(R Z7163 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3765⟩,⟨⟨(R Z590 u44 44),(R (R Z5337 u86 86) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1874,(R Z6664 u116 116),Z1874,Z1874⟩,⟨Z2987,(R (R (R Z7284 u44 44) u82 82) u116 116),Z2987,Z2987⟩,(R Z4178 u120 120)⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R Z5567 u106 106),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2223,(R Z6827 u68 68),Z2223,Z2223⟩,⟨(R Z3226 u94 94),(R Z7682 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩,Z4468⟩,⟨⟨Z1295,(R (R Z5832 u112 112) u120 120),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6972 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3538,(R Z4920 u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z5084 u86 86) u112 112),Z267,Z267⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6292,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2767,(R Z7186 u82 82),Z2767,Z2767⟩,Z3847⟩,⟨⟨Z671,(R (R Z5382 u86 86) u102 102),Z671,Z671⟩,⟨Z1933,(R (R Z6722 u68 68) u70 70),Z1933,Z1933⟩,⟨(R u63 Z3037 63),Z7354,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4288 u86 86) u106 106)⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R (R Z5621 u102 102) u112 112),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6855 u68 68),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3257 127),(R (R Z7726 u44 44) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4561 u106 106)⟩,⟨⟨Z1324,(R Z5942 u116 116),Z1324,Z1324⟩,⟨(R u113 Z2528 113),(R (R Z7006 u70 70) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3591,(R (R (R Z4963 u76 76) u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5001 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1393 u95 95),(R Z6044 u70 70),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2548 49),(R (R Z7048 u44 44) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3682⟩,⟨⟨Z471,(R (R Z5174 u106 106) u112 112),Z471,Z471⟩,⟨Z1773,(R Z6504 u94 94),Z1773,Z1773⟩,⟨Z2870,(R Z7234 u82 82),Z2870,Z2870⟩,Z3886⟩,⟨⟨(R u15 Z731 15),(R (R Z5414 u86 86) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2104,(R (R Z6760 u68 68) u82 82),Z2104,Z2104⟩,⟨(R Z3119 u116 116),Z7451,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4356 u87 87) u112 112)⟩,⟨⟨Z1096,(R (R Z5754 u102 102) u106 106),Z1096,Z1096⟩,⟨Z2349,(R Z6891 u70 70),Z2349,Z2349⟩,⟨Z3375,Z7765,Z3375,Z3375⟩,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5032 u76 76) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1456,(R Z6152 u44 44),Z1456,Z1456⟩,⟨(R u113 Z2636 113),(R (R Z7125 u94 94) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3735⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5324 u86 86) u87 87) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1818,Z6580,Z1818,Z1818⟩,⟨(R u113 Z2947 113),(R Z7256 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4116 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5504 u87 87) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2153,(R Z6791 u68 68),Z2153,Z2153⟩,⟨Z3197,(R Z7623 u44 44),Z3197,Z3197⟩,Z4424⟩,⟨⟨Z1262,(R (R (R Z5798 u102 102) u106 106) u112 112),Z1262,Z1262⟩,⟨Z2366,(R Z6917 u70 70),Z2366,Z2366⟩,⟨Z3491,Z7817,Z3491,Z3491⟩,(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z5053 u76 76) u112 112),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1509,(R Z6225 u82 82),Z1509,Z1509⟩,⟨(R u113 Z2731 113),Z7169,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3813⟩,⟨⟨(R u15 Z631 15),(R (R Z5345 u86 86) u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1886,(R (R Z6680 u44 44) u116 116),Z1886,Z1886⟩,⟨Z3002,(R Z7288 u82 82),Z3002,Z3002⟩,Z4188⟩,⟨⟨(R u20 Z972 20),Z5579,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2230,(R (R (R Z6836 u68 68) u94 94) u116 116),Z2230,Z2230⟩,⟨(R u63 Z3232 63),(R Z7689 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4484⟩,⟨⟨Z1299,(R Z5846 u106 106),Z1299,Z1299⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6982 u70 70) u94 94),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3543,(R (R Z4942 u76 76) u86 86)⟩⟩,⟨⟨⟨Z272,(R (R Z5098 u87 87) u112 112),Z272,Z272⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6336,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2775,(R (R Z7197 u44 44) u82 82),Z2775,Z2775⟩,Z3860⟩,⟨⟨Z689,(R (R (R Z5386 u86 86) u102 102) u112 112),Z689,Z689⟩,⟨Z1943,(R (R (R Z6728 u68 68) u70 70) u116 116),Z1943,Z1943⟩,⟨(R u127 Z3063 127),Z7361,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4298 u86 86) u112 112)⟩,⟨⟨Z1038,(R Z5629 u120 120),Z1038,Z1038⟩,⟨Z2312,(R Z6862 u68 68),Z2312,Z2312⟩,⟨(R u63 Z3265 63),(R Z7736 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4580 u120 120)⟩,⟨⟨Z1341,(R Z5968 u68 68),Z1341,Z1341⟩,⟨(R u113 Z2532 113),(R Z7015 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3620,(R (R Z4970 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5018 u76 76) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1403 20),(R Z6080 u70 70),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2572 113),(R Z7052 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3697⟩,⟨⟨Z483,(R (R Z5187 u112 112) u120 120),Z483,Z483⟩,⟨Z1789,(R (R Z6524 u94 94) u116 116),Z1789,Z1789⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7238 u82 82) u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u15 Z738 15),(R (R Z5424 u87 87) u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2109,(R Z6764 u68 68),Z2109,Z2109⟩,⟨(R u63 Z3128 63),(R Z7567 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4364 u87 87)⟩,⟨⟨Z1142,(R Z5760 u102 102),Z1142,Z1142⟩,⟨Z2353,(R Z6899 u70 70),Z2353,Z2353⟩,⟨Z3417,(R Z7773 u116 116),Z3417,Z3417⟩,(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5037 u76 76) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1491,(R Z6172 u82 82),Z1491,Z1491⟩,⟨(R u20 Z2656 20),Z7133,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3756⟩,⟨⟨(R u79 Z555 79),(R Z5328 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1834,Z6608,Z1834,Z1834⟩,⟨(R u113 Z2956 113),(R Z7264 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4134⟩,⟨⟨(R u20 Z875 20),(R Z5551 u102 102),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z2159 u44 44),(R (R Z6813 u44 44) u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3208,(R Z7631 u116 116),Z3208,Z3208⟩,(R Z4444 u106 106)⟩,⟨⟨Z1286,(R (R Z5807 u102 102) u112 112),Z1286,Z1286⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z6929 u70 70) u116 116),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3508,Z7839,Z3508,Z3508⟩,(R (R Z4905 u76 76) u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z5073 u86 86) u87 87),Z194,Z194⟩,⟨Z1519,Z6248,Z1519,Z1519⟩,⟨(R u113 Z2739 113),(R Z7175 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3826⟩,⟨⟨(R u79 Z647 79),(R Z5351 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1919 u102 102),Z6700,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3013,(R Z7292 u82 82),Z3013,Z3013⟩,(R Z4266 u86 86)⟩,⟨⟨(R u20 Z979 20),(R Z5584 u120 120),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2240,(R Z6842 u68 68),Z2240,Z2240⟩,⟨(R u63 Z3247 63),(R Z7695 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4498 u112 112)⟩,⟨⟨Z1305,(R (R Z5863 u112 112) u120 120),Z1305,Z1305⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6990 u70 70) u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3563,(R (R (R Z4948 u76 76) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5134 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1723,Z6412,Z1723,Z1723⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7216 u82 82) u94 94),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3866⟩,⟨⟨Z695,(R (R Z5393 u86 86) u112 112),Z695,Z695⟩,⟨(R Z2002 u40 40),(R Z6732 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3086,(R (R Z7389 u44 44) u116 116),Z3086,Z3086⟩,(R Z4306 u86 86)⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R (R Z5647 u112 112) u120 120),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2326,(R (R Z6874 u44 44) u68 68),Z2326,Z2326⟩,⟨(R u63 Z3270 63),(R Z7745 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4604 u102 102)⟩,⟨⟨Z1363,(R Z5996 u68 68),Z1363,Z1363⟩,⟨(R u113 Z2536 113),(R (R Z7029 u44 44) u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3639,(R Z4977 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4987 u76 76) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1371,(R (R Z6020 u68 68) u116 116),Z1371,Z1371⟩,⟨Z2541,(R Z7036 u70 70),Z2541,Z2541⟩,Z3654⟩,⟨⟨(R u65 Z441 65),(R Z5160 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6456,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u63 Z2814 63),(R (R Z7222 u44 44) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3877⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R (R Z5399 u86 86) u106 106) u112 112),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u104 (R u72 Z2063 72) 104),(R (R Z6749 u68 68) u82 82),(R u104 (R u72 Z2063 72) 104),(R u104 (R u72 Z2063 72) 104)⟩,⟨(R Z3097 u44 44),Z7432,(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4320 u87 87)⟩,⟨⟨Z1083,(R Z5663 u102 102),Z1083,Z1083⟩,⟨Z2341,(R Z6879 u68 68),Z2341,Z2341⟩,⟨Z3317,(R Z7756 u116 116),Z3317,Z3317⟩,(R Z4624 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z5024 u76 76) u102 102),Z35,Z35⟩,⟨(R u20 Z1414 20),Z6112,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2597 49),Z7067,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3706⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5313 u86 86) u87 87),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1808,Z6548,Z1808,Z1808⟩,⟨(R u49 Z2921 49),(R Z7248 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4074 u76 76)⟩,⟨⟨(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95),(R (R Z5450 u87 87) u112 112),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95)⟩,⟨Z2135,(R Z6775 u68 68),Z2135,Z2135⟩,⟨(R u127 Z3154 127),(R Z7587 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4384⟩,⟨⟨(R Z1154 u24 24),(R Z5787 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2359,(R (R (R Z6906 u70 70) u82 82) u94 94),Z2359,Z2359⟩,⟨Z3437,(R Z7805 u116 116),Z3437,Z3437⟩,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5042 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z6196 u82 82),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u20 Z2667 20),(R Z7158 u44 44),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3762⟩,⟨⟨(R Z587 u44 44),(R Z5334 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1868 u68 68) u116 116),Z6628,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2981,(R Z7271 u82 82),Z2981,Z2981⟩,Z4168⟩,⟨⟨(R u20 Z922 20),(R Z5557 u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2217,(R (R Z6824 u44 44) u68 68),Z2217,Z2217⟩,⟨Z3220,Z7650,Z3220,Z3220⟩,(R Z4458 u120 120)⟩,⟨⟨Z1292,(R (R Z5814 u102 102) u120 120),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6944 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3528,(R Z7850 u116 116),Z3528,Z3528⟩,(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5080 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z6276 u44 44),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2761,(R (R Z7183 u44 44) u82 82),Z2761,Z2761⟩,Z3831⟩,⟨⟨(R u79 Z659 79),(R (R Z5379 u86 86) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1930,(R (R Z6715 u68 68) u70 70),Z1930,Z1930⟩,⟨(R u63 Z3023 63),(R Z7343 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4282 u86 86)⟩,⟨⟨(R u20 Z990 20),(R Z5613 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6847 u68 68),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3253 127),(R (R Z7723 u44 44) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4508⟩,⟨⟨Z1310,(R Z5871 u112 112),Z1310,Z1310⟩,⟨(R u113 Z2525 113),(R (R Z6998 u70 70) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3578,(R (R Z4958 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4998 u76 76) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1389 u95 95),(R Z6028 u68 68),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u49 Z2545 49),(R Z7043 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3668⟩,⟨⟨(R u65 Z450 65),Z5166,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6484 u116 116),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 Z2849 127),(R Z7226 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3882⟩,⟨⟨(R u15 Z726 15),(R (R Z5408 u86 86) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2086,(R (R Z6754 u68 68) u82 82),Z2086,Z2086⟩,⟨Z3113,Z7444,Z3113,Z3113⟩,(R Z4340 u87 87)⟩,⟨⟨Z1093,(R Z5704 u112 112),Z1093,Z1093⟩,⟨Z2345,(R Z6883 u68 68),Z2345,Z2345⟩,⟨Z3325,(R Z7762 u44 44),Z3325,Z3325⟩,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5028 u76 76) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6136,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2633 113),Z7106,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3719⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5319 u86 86) u87 87),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1814,Z6564,Z1814,Z1814⟩,⟨(R u49 Z2930 49),(R Z7253 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R Z4094 u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5479 u87 87) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2144,(R Z6783 u68 68),Z2144,Z2144⟩,⟨Z3194,(R Z7609 u116 116),Z3194,Z3194⟩,Z4418⟩,⟨⟨Z1242,(R Z5794 u102 102),Z1242,Z1242⟩,⟨Z2363,(R (R (R Z6914 u70 70) u82 82) u116 116),Z2363,Z2363⟩,⟨Z3465,Z7814,Z3465,Z3465⟩,(R (R Z4712 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5050 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1506,(R (R Z6216 u44 44) u82 82),Z1506,Z1506⟩,⟨(R u49 Z2712 49),(R (R Z7164 u44 44) u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3767⟩,⟨⟨(R Z591 u44 44),(R Z5338 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1879,Z6668,Z1879,Z1879⟩,⟨Z2989,(R (R Z7285 u44 44) u82 82),Z2989,Z2989⟩,(R Z4180 u120 120)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5568 u106 106) u112 112),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2224,(R (R Z6829 u68 68) u94 94),Z2224,Z2224⟩,⟨(R Z3227 u94 94),Z7683,(R Z3227 u94 94),(R Z3227 u94 94)⟩,Z4476⟩,⟨⟨Z1296,(R Z5833 u112 112),Z1296,Z1296⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6974 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3539,(R (R (R Z4937 u76 76) u86 86) u87 87)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z5085 u86 86) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6300,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2768,(R Z7187 u82 82),Z2768,Z2768⟩,Z3848⟩,⟨⟨Z676,(R (R (R Z5383 u86 86) u102 102) u106 106),Z676,Z676⟩,⟨Z1934,(R (R Z6723 u68 68) u70 70),Z1934,Z1934⟩,⟨(R u127 Z3050 127),Z7356,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4290 u86 86)⟩,⟨⟨Z1023,(R (R Z5622 u102 102) u120 120),Z1023,Z1023⟩,⟨Z2295,(R (R Z6858 u44 44) u68 68),Z2295,Z2295⟩,⟨(R u127 Z3258 127),(R Z7728 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4564 u106 106)⟩,⟨⟨Z1330,(R (R Z5956 u68 68) u70 70),Z1330,Z1330⟩,⟨(R u113 Z2529 113),(R Z7012 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3593,(R (R Z4964 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5012 u76 76) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1394,(R Z6056 u70 70),Z1394,Z1394⟩,⟨(R u49 Z2549 49),(R Z7049 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3683⟩,⟨⟨Z472,(R Z5176 u106 106),Z472,Z472⟩,⟨Z1774,(R Z6512 u94 94),Z1774,Z1774⟩,⟨(R Z2880 u40 40),(R (R Z7235 u82 82) u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,(R Z3911 u86 86)⟩,⟨⟨(R u15 Z732 15),(R (R Z5415 u86 86) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2105,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2105,Z2105⟩,⟨(R Z3122 u116 116),(R Z7458 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R Z1098 u24 24),(R Z5756 u102 102),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2350,(R Z6893 u70 70),Z2350,Z2350⟩,⟨Z3378,(R Z7766 u116 116),Z3378,Z3378⟩,(R (R Z4660 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5033 u76 76) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1465,Z6156,Z1465,Z1465⟩,⟨(R Z2645 u116 116),(R Z7127 u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3737⟩,⟨⟨(R u15 Z525 15),(R (R Z5325 u86 86) u87 87),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1821,(R Z6584 u44 44),Z1821,Z1821⟩,⟨(R u113 Z2952 113),(R (R Z7260 u44 44) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5506 u87 87) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2155,(R Z6808 u68 68),Z2155,Z2155⟩,⟨Z3198,(R (R Z7624 u44 44) u116 116),Z3198,Z3198⟩,Z4432⟩,⟨⟨Z1274,(R (R Z5800 u102 102) u106 106),Z1274,Z1274⟩,⟨Z2367,(R (R Z6921 u70 70) u94 94),Z2367,Z2367⟩,⟨Z3493,(R Z7836 u44 44),Z3493,Z3493⟩,(R Z4726 u120 120)⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z5054 u76 76) u120 120),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1510,(R Z6227 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2732 113),(R Z7170 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3816⟩,⟨⟨(R u15 Z634 15),(R (R Z5348 u86 86) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1894,(R Z6688 u44 44),Z1894,Z1894⟩,⟨Z3004,(R Z7289 u82 82),Z3004,Z3004⟩,(R (R Z4254 u86 86) u87 87)⟩,⟨⟨(R u20 Z973 20),(R (R Z5581 u112 112) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2235,(R (R Z6837 u68 68) u94 94),Z2235,Z2235⟩,⟨(R u63 Z3233 63),(R (R Z7692 u44 44) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4488 u106 106)⟩,⟨⟨Z1300,(R (R Z5848 u106 106) u112 112),Z1300,Z1300⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6984 u70 70) u94 94),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3553,(R (R (R Z4943 u76 76) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5101 u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6344,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2776,(R (R Z7199 u82 82) u116 116),Z2776,Z2776⟩,Z3861⟩,⟨⟨Z690,(R (R (R Z5387 u86 86) u102 102) u120 120),Z690,Z690⟩,⟨Z1944,(R (R Z6729 u68 68) u70 70),Z1944,Z1944⟩,⟨Z3071,(R Z7372 u44 44),Z3071,Z3071⟩,(R (R Z4300 u86 86) u112 112)⟩,⟨⟨Z1048,(R Z5640 u120 120),Z1048,Z1048⟩,⟨Z2313,(R (R Z6869 u44 44) u68 68),Z2313,Z2313⟩,⟨(R u63 Z3266 63),Z7739,(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R (R Z4593 u102 102) u106 106)⟩,⟨⟨Z1355,(R Z5984 u68 68),Z1355,Z1355⟩,⟨(R u113 Z2533 113),(R (R Z7024 u70 70) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3632,(R (R Z4972 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5019 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1404,(R (R Z6092 u70 70) u116 116),Z1404,Z1404⟩,⟨(R u113 Z2573 113),Z7055,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3699⟩,⟨⟨Z484,(R Z5188 u112 112),Z484,Z484⟩,⟨Z1791,(R Z6528 u94 94),Z1791,Z1791⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7243 u44 44) u82 82) u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R u15 Z741 15),(R (R Z5427 u87 87) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2130 u106 106),(R Z6767 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3140 63),Z7577,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4366 u87 87)⟩,⟨⟨Z1145,(R Z5769 u106 106),Z1145,Z1145⟩,⟨Z2354,(R Z6900 u70 70),Z2354,Z2354⟩,⟨Z3418,(R (R Z7788 u44 44) u116 116),Z3418,Z3418⟩,(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z5038 u76 76) u106 106) u112 112),(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1492,(R Z6176 u82 82),Z1492,Z1492⟩,⟨(R u20 Z2657 20),(R Z7134 u116 116),(R u20 Z2657 20),(R u20 Z2657 20)⟩,Z3758⟩,⟨⟨(R u79 Z556 79),(R Z5330 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6612 u44 44),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2958 113),(R (R Z7267 u44 44) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4138⟩,⟨⟨(R u20 Z878 20),(R (R Z5552 u102 102) u106 106),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z2189,(R Z6814 u68 68),Z2189,Z2189⟩,⟨Z3209,(R Z7641 u94 94),Z3209,Z3209⟩,Z4448⟩,⟨⟨Z1287,(R Z5810 u102 102),Z1287,Z1287⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6934 u70 70),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3510,(R Z7841 u116 116),Z3510,Z3510⟩,(R Z4908 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5074 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1520,(R Z6252 u94 94),Z1520,Z1520⟩,⟨(R u113 Z2743 113),(R Z7176 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3827⟩,⟨⟨(R u79 Z648 79),(R (R Z5359 u86 86) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1920 u102 102),(R Z6704 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z3015 u106 106),(R Z7296 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R Z4268 u86 86)⟩,⟨⟨(R u20 Z980 20),(R Z5585 u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2241,(R (R Z6843 u44 44) u68 68),Z2241,Z2241⟩,⟨(R u127 Z3248 127),(R (R Z7702 u94 94) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4500 u112 112)⟩,⟨⟨Z1306,(R Z5864 u112 112),Z1306,Z1306⟩,⟨(R u49 Z2509 49),(R Z6992 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3569,(R (R (R Z4949 u76 76) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z5148 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1735,Z6420,Z1735,Z1735⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z7217 u82 82),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3873⟩,⟨⟨Z696,(R (R Z5394 u86 86) u120 120),Z696,Z696⟩,⟨(R u104 Z2004 104),(R (R Z6737 u68 68) u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3093,(R Z7390 u44 44),Z3093,Z3093⟩,(R Z4308 u86 86)⟩,⟨⟨(R Z1074 u86 86),(R Z5648 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2328,(R (R (R Z6875 u44 44) u68 68) u116 116),Z2328,Z2328⟩,⟨(R u63 Z3272 63),Z7746,(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R (R Z4608 u102 102) u112 112)⟩,⟨⟨Z1364,(R Z6000 u68 68),Z1364,Z1364⟩,⟨(R u113 Z2537 113),(R (R Z7031 u70 70) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3641,(R (R Z4982 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4988 u76 76) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1375,(R Z6024 u68 68),Z1375,Z1375⟩,⟨(R u49 Z2542 49),(R Z7037 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3661⟩,⟨⟨(R u65 Z446 65),(R (R Z5161 u102 102) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6460,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u63 Z2815 63),(R Z7223 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3878⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R (R Z5401 u86 86) u106 106),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R (R Z6751 u68 68) u82 82),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120)⟩,⟨Z3101,(R (R Z7439 u44 44) u94 94),Z3101,Z3101⟩,(R Z4322 u87 87)⟩,⟨⟨Z1084,(R (R Z5676 u102 102) u112 112),Z1084,Z1084⟩,⟨Z2342,(R Z6880 u68 68),Z2342,Z2342⟩,⟨Z3318,(R Z7759 u44 44),Z3318,Z3318⟩,Z4628⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1421 96),Z6120,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2598 49),(R Z7096 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3710⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5314 u86 86) u87 87),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1809,(R Z6552 u44 44),Z1809,Z1809⟩,⟨(R u49 Z2926 49),(R Z7249 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4076 u76 76)⟩,⟨⟨(R u15 Z759 15),(R (R Z5464 u87 87) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2141,(R (R Z6776 u68 68) u116 116),Z2141,Z2141⟩,⟨(R u127 Z3166 127),(R Z7594 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4396 u106 106)⟩,⟨⟨Z1235,(R (R Z5789 u102 102) u106 106),Z1235,Z1235⟩,⟨Z2360,(R (R Z6907 u70 70) u82 82),Z2360,Z2360⟩,⟨Z3452,(R (R Z7809 u44 44) u116 116),Z3452,Z3452⟩,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5043 u76 76) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z6200 u82 82),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2700,Z7159,Z2700,Z2700⟩,Z3763⟩,⟨⟨(R Z588 u44 44),(R Z5335 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1871,(R Z6656 u44 44),Z1871,Z1871⟩,⟨Z2984,(R Z7279 u82 82),Z2984,Z2984⟩,Z4172⟩,⟨⟨(R u20 Z924 20),Z5561,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2218,(R Z6825 u68 68),Z2218,Z2218⟩,⟨Z3224,Z7665,Z3224,Z3224⟩,(R Z4460 u120 120)⟩,⟨⟨Z1293,(R Z5816 u102 102),Z1293,Z1293⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6961 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3534,Z7851,Z3534,Z3534⟩,(R (R Z4917 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5081 u86 86) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),Z6280,(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,⟨Z2762,(R Z7184 u82 82),Z2762,Z2762⟩,Z3832⟩,⟨⟨(R u79 Z660 79),(R Z5380 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1931,(R (R Z6716 u68 68) u70 70),Z1931,Z1931⟩,⟨(R u63 Z3024 63),(R (R Z7350 u94 94) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4284 u86 86)⟩,⟨⟨(R (R u20 Z991 20) u24 24),(R Z5614 u120 120),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6851 u44 44) u68 68),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3254 127),(R (R (R Z7724 u44 44) u94 94) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4510⟩,⟨⟨Z1317,(R Z5872 u120 120),Z1317,Z1317⟩,⟨(R u113 Z2526 113),(R Z6999 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3579,(R (R (R Z4959 u76 76) u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4999 u76 76) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1390 u95 95),(R Z6032 u70 70),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2546 49),(R Z7044 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3670⟩,⟨⟨(R u65 Z452 65),(R Z5168 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,(R Z6496 u94 94),Z1765,Z1765⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7227 u82 82) u94 94),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3883⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5412 u86 86) u112 112) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2095,(R (R Z6755 u68 68) u82 82),Z2095,Z2095⟩,⟨Z3116,Z7445,Z3116,Z3116⟩,(R (R Z4342 u87 87) u106 106)⟩,⟨⟨Z1094,(R Z5705 u120 120),Z1094,Z1094⟩,⟨Z2347,(R (R Z6884 u70 70) u82 82),Z2347,Z2347⟩,⟨Z3326,(R Z7763 u116 116),Z3326,Z3326⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5029 u76 76) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1447,Z6140,Z1447,Z1447⟩,⟨(R u113 Z2634 113),(R (R Z7123 u44 44) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3722⟩,⟨⟨Z512,(R (R (R Z5320 u86 86) u87 87) u106 106),Z512,Z512⟩,⟨Z1815,Z6568,Z1815,Z1815⟩,⟨(R u49 Z2932 49),(R (R Z7254 u82 82) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5486 u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2145,(R Z6784 u68 68),Z2145,Z2145⟩,⟨Z3195,(R Z7618 u44 44),Z3195,Z3195⟩,Z4420⟩,⟨⟨Z1259,(R (R Z5796 u102 102) u106 106),Z1259,Z1259⟩,⟨Z2364,(R (R Z6915 u70 70) u82 82),Z2364,Z2364⟩,⟨Z3467,(R Z7815 u116 116),Z3467,Z3467⟩,(R Z4716 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1507,(R Z6220 u82 82),Z1507,Z1507⟩,⟨(R u49 Z2719 49),(R Z7166 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3771⟩,⟨⟨(R u15 Z621 15),(R Z5342 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1880,Z6672,Z1880,Z1880⟩,⟨Z2990,(R (R Z7286 u44 44) u82 82),Z2990,Z2990⟩,Z4182⟩,⟨⟨(R Z967 u84 84),(R (R Z5569 u106 106) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2225,(R (R Z6830 u68 68) u94 94),Z2225,Z2225⟩,⟨(R Z3228 u94 94),(R Z7685 u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩,(R Z4478 u102 102)⟩,⟨⟨Z1297,(R Z5835 u120 120),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6979 u70 70) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3540,(R (R Z4938 u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z5086 u86 86),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6308 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2769,(R Z7190 u82 82),Z2769,Z2769⟩,Z3854⟩,⟨⟨Z682,(R (R Z5384 u86 86) u102 102),Z682,Z682⟩,⟨Z1941,(R (R (R Z6726 u44 44) u68 68) u70 70),Z1941,Z1941⟩,⟨(R u127 Z3051 127),(R Z7359 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4294 u86 86)⟩,⟨⟨Z1025,(R Z5623 u102 102),Z1025,Z1025⟩,⟨Z2300,(R (R Z6860 u68 68) u116 116),Z2300,Z2300⟩,⟨(R u127 Z3260 127),(R (R Z7730 u94 94) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4568⟩,⟨⟨(R (R Z1336 u82 82) u94 94),(R Z5960 u68 68),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2530 113),(R (R Z7013 u70 70) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3596,(R (R Z4965 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5014 u76 76) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1396 20),(R Z6064 u70 70),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2550 49),(R (R Z7050 u82 82) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3684⟩,⟨⟨Z474,(R Z5183 u112 112),Z474,Z474⟩,⟨Z1783,(R (R Z6516 u44 44) u94 94),Z1783,Z1783⟩,⟨(R Z2881 u24 24),(R Z7236 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3934⟩,⟨⟨(R u15 Z735 15),(R Z5417 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2107,(R (R Z6762 u68 68) u82 82),Z2107,Z2107⟩,⟨Z3124,(R Z7481 u44 44),Z3124,Z3124⟩,(R (R Z4360 u87 87) u120 120)⟩,⟨⟨(R Z1102 u24 24),(R (R Z5758 u102 102) u120 120),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2351,(R (R Z6896 u44 44) u70 70),Z2351,Z2351⟩,⟨Z3380,(R Z7767 u116 116),Z3380,Z3380⟩,(R (R Z4664 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5034 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1471,(R Z6160 u116 116),Z1471,Z1471⟩,⟨(R u20 Z2654 20),Z7129,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3738⟩,⟨⟨(R u15 Z531 15),(R (R Z5326 u86 86) u87 87),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1822,Z6588,Z1822,Z1822⟩,⟨(R u113 Z2953 113),(R Z7261 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4130 u87 87)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5528 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2156,(R Z6810 u68 68),Z2156,Z2156⟩,⟨Z3200,(R Z7626 u44 44),Z3200,Z3200⟩,(R Z4436 u102 102)⟩,⟨⟨Z1282,(R (R Z5801 u102 102) u106 106),Z1282,Z1282⟩,⟨Z2368,(R Z6922 u70 70),Z2368,Z2368⟩,⟨Z3495,(R Z7837 u116 116),Z3495,Z3495⟩,(R Z4728 u120 120)⟩⟩,⟨⟨⟨Z150,(R (R Z5055 u76 76) u120 120),Z150,Z150⟩,⟨Z1517,(R Z6228 u82 82),Z1517,Z1517⟩,⟨(R u113 Z2733 113),(R Z7171 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3817⟩,⟨⟨(R u79 Z645 79),(R (R Z5349 u86 86) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1896,(R Z6692 u116 116),Z1896,Z1896⟩,⟨Z3009,(R (R Z7290 u82 82) u116 116),Z3009,Z3009⟩,(R Z4258 u86 86)⟩,⟨⟨(R u20 Z974 20),(R Z5582 u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2236,(R (R Z6838 u68 68) u94 94),Z2236,Z2236⟩,⟨(R u63 Z3234 63),(R Z7693 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4492⟩,⟨⟨Z1301,(R (R Z5851 u106 106) u120 120),Z1301,Z1301⟩,⟨(R Z2477 u44 44),(R (R (R Z6987 u44 44) u70 70) u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3559,(R (R Z4944 u76 76) u86 86)⟩⟩,⟨⟨⟨Z406,Z5105,Z406,Z406⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6348,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2778,(R Z7200 u82 82),Z2778,Z2778⟩,Z3863⟩,⟨⟨Z691,(R (R Z5388 u86 86) u102 102),Z691,Z691⟩,⟨Z1977,(R (R Z6730 u68 68) u70 70),Z1977,Z1977⟩,⟨Z3073,(R Z7374 u116 116),Z3073,Z3073⟩,(R (R Z4302 u86 86) u120 120)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R Z5643 u112 112),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2318,(R Z6870 u68 68),Z2318,Z2318⟩,⟨(R u63 Z3267 63),Z7740,(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R (R Z4596 u102 102) u106 106)⟩,⟨⟨Z1356,(R (R Z5988 u68 68) u94 94),Z1356,Z1356⟩,⟨(R u113 Z2534 113),(R (R Z7027 u44 44) u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3635,(R (R Z4975 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5021 u76 76) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1408 20),(R Z6096 u70 70),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2575 113),(R Z7057 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3701⟩,⟨⟨Z491,(R Z5189 u112 112),Z491,Z491⟩,⟨Z1797,(R Z6532 u94 94),Z1797,Z1797⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7245 u82 82) u94 94) u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,(R (R Z4062 u76 76) u87 87)⟩,⟨⟨(R u79 Z747 79),(R Z5429 u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2131 u106 106),(R (R Z6768 u68 68) u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z7583 u44 44) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4368 u87 87)⟩,⟨⟨(R Z1150 u24 24),(R (R Z5783 u112 112) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2355,(R (R Z6901 u70 70) u82 82),Z2355,Z2355⟩,⟨Z3420,(R Z7794 u116 116),Z3420,Z3420⟩,(R Z4684 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5039 u76 76) u106 106) u120 120),Z88,Z88⟩,⟨Z1493,(R Z6184 u82 82),Z1493,Z1493⟩,⟨Z2664,Z7135,Z2664,Z2664⟩,Z3759⟩,⟨⟨(R u79 Z557 79),(R (R Z5331 u86 86) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 Z1845 104),Z6616,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2965,(R Z7268 u82 82),Z2965,Z2965⟩,Z4140⟩,⟨⟨(R u20 Z879 20),(R Z5554 u102 102),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z2210 u44 44),(R Z6817 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3211,(R Z7642 u94 94),Z3211,Z3211⟩,Z4450⟩,⟨⟨Z1288,(R (R (R Z5811 u102 102) u112 112) u120 120),Z1288,Z1288⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6935 u70 70) u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3515,(R (R Z7843 u44 44) u116 116),Z3515,Z3515⟩,(R (R Z4912 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5075 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6256,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2744 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3828⟩,⟨⟨(R u79 Z656 79),(R (R Z5360 u86 86) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1922 u102 102),(R Z6708 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z3016 u106 106),(R Z7304 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4274 u86 86)⟩,⟨⟨(R u20 Z984 20),(R Z5594 u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2276,(R Z6844 u68 68),Z2276,Z2276⟩,⟨(R u127 Z3249 127),(R Z7708 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4502 u120 120)⟩,⟨⟨Z1307,(R Z5865 u112 112),Z1307,Z1307⟩,⟨(R u49 Z2515 49),(R Z6993 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3572,(R (R Z4950 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5154 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1736,(R Z6440 u116 116),Z1736,Z1736⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z7218 u82 82),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3874⟩,⟨⟨Z697,(R Z5395 u86 86),Z697,Z697⟩,⟨(R u104 Z2006 104),(R Z6746 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3094 u44 44),(R Z7392 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4310 u86 86)⟩,⟨⟨(R Z1075 u87 87),(R Z5649 u112 112),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2329,(R (R Z6876 u44 44) u68 68),Z2329,Z2329⟩,⟨(R u127 Z3291 127),Z7747,(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R (R Z4612 u102 102) u120 120)⟩,⟨⟨Z1366,(R Z6008 u68 68),Z1366,Z1366⟩,⟨(R u113 Z2538 113),(R Z7032 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3642,(R Z4983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4989 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1376,(R Z6025 u68 68),Z1376,Z1376⟩,⟨(R u49 Z2543 49),(R Z7040 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3665⟩,⟨⟨(R u65 Z447 65),(R (R Z5162 u102 102) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1761 u102 102),Z6464,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2826 63),(R (R Z7224 u82 82) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3880⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u94 94),(R (R Z5402 u86 86) u106 106),(R (R (R Z721 u70 70) u80 80) u94 94),(R (R (R Z721 u70 70) u80 80) u94 94)⟩,⟨Z2083,(R (R Z6752 u68 68) u82 82),Z2083,Z2083⟩,⟨Z3107,(R (R Z7441 u94 94) u116 116),Z3107,Z3107⟩,(R Z4324 u87 87)⟩,⟨⟨Z1085,(R (R Z5702 u112 112) u120 120),Z1085,Z1085⟩,⟨Z2343,(R (R Z6881 u68 68) u116 116),Z2343,Z2343⟩,⟨Z3320,(R (R Z7760 u44 44) u116 116),Z3320,Z3320⟩,Z4632⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1427 96),(R Z6128 u94 94),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2610 49),(R Z7102 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3716⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5317 u86 86) u87 87),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1812,Z6556,Z1812,Z1812⟩,⟨(R u49 Z2927 49),(R Z7251 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z4086 u76 76) u102 102)⟩,⟨⟨(R u15 Z762 15),(R (R Z5469 u87 87) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2142,(R Z6777 u68 68),Z2142,Z2142⟩,⟨Z3175,Z7595,Z3175,Z3175⟩,(R Z4408 u112 112)⟩,⟨⟨Z1236,(R Z5791 u102 102),Z1236,Z1236⟩,⟨Z2361,(R (R Z6909 u70 70) u82 82),Z2361,Z2361⟩,⟨Z3456,(R Z7812 u116 116),Z3456,Z3456⟩,Z4704⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5047 u76 76) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1499 u95 95),(R Z6204 u82 82),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2706 49),(R Z7160 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3764⟩,⟨⟨(R Z589 u44 44),(R (R Z5336 u86 86) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1873,Z6660,Z1873,Z1873⟩,⟨Z2986,(R Z7282 u82 82),Z2986,Z2986⟩,(R Z4176 u112 112)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5562 u112 112),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2219,(R (R Z6826 u68 68) u116 116),Z2219,Z2219⟩,⟨(R Z3225 u94 94),(R (R Z7679 u44 44) u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩,Z4466⟩,⟨⟨Z1294,(R Z5824 u112 112),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6971 u70 70) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3536,(R Z7852 u116 116),Z3536,Z3536⟩,(R (R Z4918 u76 76) u120 120)⟩⟩,⟨⟨⟨Z256,(R Z5082 u86 86),Z256,Z256⟩,⟨Z1659,(R Z6283 u116 116),Z1659,Z1659⟩,⟨Z2765,(R (R Z7185 u82 82) u116 116),Z2765,Z2765⟩,Z3842⟩,⟨⟨Z669,(R Z5381 u86 86),Z669,Z669⟩,⟨Z1932,(R (R Z6721 u68 68) u70 70),Z1932,Z1932⟩,⟨(R u63 Z3025 63),(R Z7351 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4286 u86 86) u106 106)⟩,⟨⟨(R (R u20 Z992 20) u24 24),(R Z5617 u102 102),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6854 u68 68),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3255 127),(R (R Z7725 u44 44) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4512⟩,⟨⟨Z1318,Z5882,Z1318,Z1318⟩,⟨(R u113 Z2527 113),(R Z7000 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3589,(R (R (R Z4962 u76 76) u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5000 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1392 u95 95),(R (R Z6036 u70 70) u82 82),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2547 49),(R Z7045 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3680⟩,⟨⟨Z459,(R Z5173 u106 106),Z459,Z459⟩,⟨Z1770,(R Z6500 u94 94),Z1770,Z1770⟩,⟨Z2860,(R (R Z7233 u44 44) u82 82),Z2860,Z2860⟩,Z3885⟩,⟨⟨(R u15 Z728 15),(R (R Z5413 u86 86) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2096,(R (R (R Z6759 u44 44) u68 68) u82 82),Z2096,Z2096⟩,⟨(R Z3118 u116 116),(R Z7450 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4344 u87 87) u106 106)⟩,⟨⟨Z1095,(R Z5706 u120 120),Z1095,Z1095⟩,⟨Z2348,(R (R Z6890 u70 70) u94 94),Z2348,Z2348⟩,⟨Z3327,Z7764,Z3327,Z3327⟩,Z4648⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5030 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1452,Z6148,Z1452,Z1452⟩,⟨(R u113 Z2635 113),(R Z7124 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3733⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5323 u86 86) u87 87) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1817,Z6572,Z1817,Z1817⟩,⟨(R u113 Z2946 113),(R Z7255 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4112 u76 76) u120 120)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5503 u87 87) u112 112) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2146,(R (R Z6790 u68 68) u116 116),Z2146,Z2146⟩,⟨Z3196,(R Z7620 u116 116),Z3196,Z3196⟩,Z4422⟩,⟨⟨Z1260,(R (R Z5797 u102 102) u106 106),Z1260,Z1260⟩,⟨Z2365,(R (R Z6916 u70 70) u82 82),Z2365,Z2365⟩,⟨Z3488,(R Z7816 u116 116),Z3488,Z3488⟩,(R Z4720 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5052 u76 76) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1508,(R (R Z6224 u82 82) u116 116),Z1508,Z1508⟩,⟨(R u113 Z2727 113),(R Z7167 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3773⟩,⟨⟨(R u15 Z622 15),(R (R Z5343 u86 86) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1885,(R Z6676 u44 44),Z1885,Z1885⟩,⟨Z2992,(R (R Z7287 u82 82) u116 116),Z2992,Z2992⟩,Z4184⟩,⟨⟨(R Z969 u87 87),(R Z5577 u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2229,(R (R (R Z6834 u44 44) u68 68) u94 94),Z2229,Z2229⟩,⟨(R Z3229 u94 94),(R Z7688 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩,(R Z4480 u102 102)⟩,⟨⟨Z1298,(R (R Z5843 u106 106) u112 112),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6980 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3542,(R (R Z4939 u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z5087 u86 86),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6312,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2773,(R (R Z7191 u82 82) u94 94),Z2773,Z2773⟩,Z3858⟩,⟨⟨Z688,(R (R Z5385 u86 86) u102 102),Z688,Z688⟩,⟨Z1942,(R (R Z6727 u68 68) u70 70),Z1942,Z1942⟩,⟨(R u127 Z3061 127),Z7360,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4296 u86 86)⟩,⟨⟨Z1037,(R Z5628 u112 112),Z1037,Z1037⟩,⟨Z2303,(R Z6861 u68 68),Z2303,Z2303⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7731 u94 94) u116 116),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩,Z4572⟩,⟨⟨(R (R Z1339 u82 82) u94 94),(R (R Z5964 u68 68) u82 82),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2531 113),(R Z7014 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3613,(R Z4966 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5017 u76 76) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1402 20),(R Z6072 u70 70),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2551 49),(R Z7051 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3686⟩,⟨⟨Z475,(R Z5184 u120 120),Z475,Z475⟩,⟨Z1788,(R Z6520 u94 94),Z1788,Z1788⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7237 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,(R Z4050 u76 76)⟩,⟨⟨(R u15 Z737 15),(R (R Z5422 u87 87) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2108,(R (R Z6763 u68 68) u82 82),Z2108,Z2108⟩,⟨(R u63 Z3127 63),(R Z7486 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4362 u87 87)⟩,⟨⟨Z1141,(R Z5759 u102 102),Z1141,Z1141⟩,⟨Z2352,(R (R Z6898 u70 70) u116 116),Z2352,Z2352⟩,⟨Z3412,Z7768,Z3412,Z3412⟩,(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5036 u76 76) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1490,Z6168,Z1490,Z1490⟩,⟨Z2655,(R Z7132 u44 44),Z2655,Z2655⟩,Z3741⟩,⟨⟨(R u79 Z551 79),(R Z5327 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1828,Z6600,Z1828,Z1828⟩,⟨(R u113 Z2955 113),(R (R Z7262 u82 82) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4132 u87 87)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5542 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2157 u44 44),(R Z6812 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3201,(R Z7627 u116 116),Z3201,Z3201⟩,Z4440⟩,⟨⟨Z1285,(R Z5802 u102 102),Z1285,Z1285⟩,⟨Z2384,(R (R Z6927 u44 44) u70 70),Z2384,Z2384⟩,⟨Z3496,Z7838,Z3496,Z3496⟩,Z4732⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5056 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1518,(R Z6232 u82 82),Z1518,Z1518⟩,⟨(R u113 Z2738 113),(R Z7173 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3823⟩,⟨⟨(R u79 Z646 79),(R Z5350 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1918 u102 102),Z6696,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z3012 u106 106),(R (R Z7291 u82 82) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4262 u86 86)⟩,⟨⟨(R u20 Z978 20),(R Z5583 u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2238,(R Z6840 u68 68),Z2238,Z2238⟩,⟨(R u63 Z3241 63),(R (R Z7694 u94 94) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4496⟩,⟨⟨Z1303,(R Z5852 u106 106),Z1303,Z1303⟩,⟨(R Z2478 u40 40),(R (R (R Z6989 u70 70) u94 94) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3560,(R (R (R Z4945 u76 76) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5113,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6408 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7215 u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3864⟩,⟨⟨Z693,(R (R Z5389 u86 86) u102 102),Z693,Z693⟩,⟨(R Z2001 u40 40),(R (R Z6731 u68 68) u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3082,Z7387,Z3082,Z3082⟩,(R (R Z4304 u86 86) u120 120)⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R Z5644 u120 120),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2319,(R Z6873 u68 68),Z2319,Z2319⟩,⟨(R u63 Z3269 63),Z7744,(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4600 u102 102)⟩,⟨⟨Z1362,(R Z5992 u68 68),Z1362,Z1362⟩,⟨(R u113 Z2535 113),(R (R (R Z7028 u44 44) u70 70) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3637,(R (R Z4976 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1409 20),(R Z6104 u82 82),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2593 u82 82) u116 116),Z7058,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3703⟩,⟨⟨Z502,(R Z5191 u120 120),Z502,Z502⟩,⟨Z1799,Z6536,Z1799,Z1799⟩,⟨Z2912,(R (R Z7246 u82 82) u94 94),Z2912,Z2912⟩,(R Z4068 u76 76)⟩,⟨⟨(R u79 Z750 79),(R (R Z5439 u87 87) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2133 u106 106),(R Z6769 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z7585 u94 94) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4372⟩,⟨⟨(R Z1151 u24 24),(R Z5784 u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2357,(R (R Z6902 u70 70) u82 82),Z2357,Z2357⟩,⟨Z3432,(R Z7795 u116 116),Z3432,Z3432⟩,Z4688⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5040 u76 76) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z6188 u82 82),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u20 Z2665 20),(R Z7149 u116 116),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3760⟩,⟨⟨(R Z562 u76 76),(R Z5332 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u104 Z1849 104),(R Z6620 u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2977,(R (R Z7269 u82 82) u116 116),Z2977,Z2977⟩,Z4142⟩,⟨⟨Z889,(R (R Z5555 u102 102) u112 112),Z889,Z889⟩,⟨(R Z2212 u44 44),(R Z6819 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3214,Z7644,Z3214,Z3214⟩,Z4452⟩,⟨⟨Z1289,(R (R Z5812 u102 102) u112 112),Z1289,Z1289⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6936 u70 70),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3517,(R Z7844 u44 44),Z3517,Z3517⟩,(R Z4913 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5078 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6264,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),(R Z7178 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3829⟩,⟨⟨(R u79 Z657 79),(R (R Z5373 u86 86) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1923,(R (R Z6713 u68 68) u70 70),Z1923,Z1923⟩,⟨Z3018,(R Z7321 u94 94),Z3018,Z3018⟩,(R Z4276 u86 86)⟩,⟨⟨(R u20 Z985 20),(R Z5595 u120 120),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6845 u68 68) u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R (R Z7709 u94 94) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4504 u120 120)⟩,⟨⟨Z1308,(R (R Z5869 u112 112) u120 120),Z1308,Z1308⟩,⟨(R u49 Z2518 49),(R (R Z6996 u44 44) u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3575,(R (R Z4951 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5155,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1737,Z6448,Z1737,Z1737⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z7219 u82 82),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,Z3875⟩,⟨⟨Z704,(R Z5396 u86 86),Z704,Z704⟩,⟨(R u104 Z2009 104),(R Z6747 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3095 u44 44),(R Z7395 u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4314 u87 87)⟩,⟨⟨Z1081,(R Z5650 u120 120),Z1081,Z1081⟩,⟨Z2330,(R (R Z6877 u44 44) u68 68),Z2330,Z2330⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7754 u44 44),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩,(R Z4616 u102 102)⟩,⟨⟨Z1369,(R (R Z6012 u44 44) u68 68),Z1369,Z1369⟩,⟨(R u113 Z2539 113),(R (R Z7034 u70 70) u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3644,(R (R Z4984 u76 76) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17710 ok17710)
