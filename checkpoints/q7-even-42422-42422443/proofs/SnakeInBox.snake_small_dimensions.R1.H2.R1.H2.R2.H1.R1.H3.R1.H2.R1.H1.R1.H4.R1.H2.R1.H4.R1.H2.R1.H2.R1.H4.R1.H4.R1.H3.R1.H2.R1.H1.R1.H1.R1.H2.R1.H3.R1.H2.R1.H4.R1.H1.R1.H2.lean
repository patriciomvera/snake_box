import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s34774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 846751503716155400) (lf 57349)) (node (lf 1826971) (lf 783705503489703952) (lf 103361072824368) (lf 1826971)) (node (lf 96718788228421268019740704) (lf 117660629778496) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781959) (lf 105015708942372) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740061028098951421956) (lf 3375473) (lf 8117396131735627300876) (lf 9740061028098951421956)) (node (lf 26940786663433) (lf 11677319192) (lf 7453367414664683094076) (lf 26940786663433)) (node (lf 1495254456089526284) (lf 981901273039798324) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 2056435) (lf 105015708942384) (lf 2056435) (lf 2056435))) (node (node (lf 10035244958226898321416) (lf 963859940924637212) (lf 8117396136133673811988) (lf 10035244958226898321416)) (node (lf 11216124835161333678120) (lf 7600815248872875294748) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510330671253) (lf 666607518017028104) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058959399813308) (lf 891820484734795844) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 3825410057) (lf 1008919579315667022) (lf 882808885621522468) (lf 3825410057)) (node (lf 66524816023605) (lf 7084333443002902364200) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853205) (lf 1004411577950584844) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 7231754255613330292744) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3244363) (lf 666609713080860684) (lf 1335435)) (node (lf 6509830161) (lf 7822257235954015617040) (lf 990907372917112880) (lf 6509830161)) (node (lf 1728707) (lf 123159932829786) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 122610311200804) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3441023) (lf 8117459182130410602508) (lf 11476770955)) (node (lf 12349415590) (lf 1008901980485435416) (lf 891820485338775620) (lf 12349415590)) (node (lf 1695889) (lf 8043645209526441345082) (lf 1695889) (lf 1695889)) (node (lf 2023543) (lf 12818645040) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 1335348) (lf 8117459186528457113620) (lf 5570453523)) (node (lf 33538930286643) (lf 136349911810076) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510272597) (lf 860290892048072712) (lf 6510272597) (lf 6510272597)) (node (lf 2056431) (lf 909835989198389318) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 1117010368419266646) (lf 1062970465587003428) (lf 14698373275)) (node (lf 136352328261800) (lf 8855301938875533361192) (lf 136352328261800) (lf 136352328261800)) (node (lf 1843297) (lf 1062926485121916940) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 8707529810309797806088) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3211609) (lf 909804095509135372) (lf 9463472261)) (node (lf 10773132748219717271556) (lf 9150539902853831098384) (lf 882803390479368242) (lf 10773132748219717271556)) (node (lf 127008023109831) (lf 8855274920576303972398) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 882796792805621798) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 92369915805720) (lf 882786895388770324) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 1008906378532012056) (lf 8117513257211776352326) (lf 1053937981793255562)) (node (lf 102158438002440724053245970) (lf 8855446067257749012544) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417144) (lf 1004423675128807474) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46732801155093) (lf 16107462768) (lf 990883183660941348) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 7600923335263932383260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278171) (lf 1004423672310235144) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105593) (lf 1004418179181199434) (lf 2105593) (lf 2105593))) (node (node (lf 86322065875085) (lf 1008885487810838544) (lf 8707745999584586399782) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 11677368366) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 860290892853379092) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 7231889363602151653384) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 882782497342357516) (lf 13355786375)) (node (lf 127005875314855) (lf 981870486713761816) (lf 7305793459875714990136) (lf 127005875314855)) (node (lf 1053962173398212802) (lf 1008906378532012084) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 70926084186217) (lf 122606955397162) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892722831) (lf 117660831105048) (lf 945837291111579668) (lf 13892722831)) (node (lf 855780147877691534) (lf 981901273039798296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933445) (lf 9150666041026793046100) (lf 5704933445) (lf 5704933445)) (node (lf 2056429) (lf 1004423675531460664) (lf 2056429) (lf 2056429))) (node (node (lf 3691192343) (lf 954870335600754742) (lf 828760191729549348) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 8855401011470265925660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 860280996711710732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 1062972121699680338) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939724) (lf 7084306408210998558736) (lf 990889780730806320) (lf 8117414157133615939724)) (node (lf 105565801365660) (lf 15033172020) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315726437) (lf 1004423673115541524) (lf 7315726437) (lf 7315726437)) (node (lf 3375413) (lf 7453286321284087955464) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 8707745983091911983112) (lf 155659)) (node (lf 1564815) (lf 7822203192758487072784) (lf 990899676335603760) (lf 1564815)) (node (lf 1153027620231151800) (lf 136352327729216) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642343) (lf 107758515421220) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 92918464454789) (lf 3539313) (lf 7748479264659274694668) (lf 92918464454789)) (node (lf 31339370061861) (lf 12885426200) (lf 8707746011679214305340) (lf 31339370061861)) (node (lf 12322920488879339945998) (lf 1008923970718318644) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 107764957872176) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 1080949679992627228) (lf 7305757411287486660628) (lf 9731956877)) (node (lf 63225610018867) (lf 8855193845887406506012) (lf 63225610018867) (lf 63225610018867)) (node (lf 1761367) (lf 122604673597448) (lf 1761367) (lf 1761367)) (node (lf 1007735) (lf 1004413780731969604) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 963886881576763476) (lf 909834881834975268) (lf 3959660571)) (node (lf 35737953443865) (lf 864783491727261736) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101304989) (lf 1004413776973873164) (lf 15101304989) (lf 15101304989)) (node (lf 3375385) (lf 8117197971152999383048) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 6936642381429482881036) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 7896071233846752313360) (lf 1062970465587003440) (lf 15100813469)) (node (lf 14295801989) (lf 136354475212896) (lf 14295801989) (lf 14295801989)) (node (lf 16040943787) (lf 129755190755364) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 107212047581200) (lf 8117477196528920117260) (lf 11476885643)) (node (lf 1400875) (lf 102258474123288) (lf 909834883848290372) (lf 1400875)) (node (lf 1974497) (lf 7896134310629814681664) (lf 1974497) (lf 1974497)) (node (lf 16712130791) (lf 860290894866645042) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 12886237248) (lf 8117477200926966628372) (lf 12013707411)) (node (lf 33538661834773) (lf 8855220867485170778140) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510272537) (lf 882780300131205128) (lf 6510272537) (lf 6510272537)) (node (lf 2023647) (lf 945864779774967878) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569883) (lf 1117015863829921888) (lf 846767993437683750) (lf 51131384569883)) (node (lf 67623924949035) (lf 7896161319033439420456) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564941984) (lf 122605478903828) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178789) (lf 828737101985251336) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 747674507178983436) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 8265123208911926280208) (lf 8117459203021131530290) (lf 10773348927598900822020)) (node (lf 1630345) (lf 9150449847353957941294) (lf 1630345) (lf 1630345)) (node (lf 16175194347) (lf 909832139229970470) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771571798148) (lf 1597464) (lf 81370840072212) (lf 85771571798148)) (node (lf 26941189349415) (lf 963872580610506776) (lf 945866979402203210) (lf 26941189349415)) (node (lf 133605092925651) (lf 8265096221399022469198) (lf 133605092925651) (lf 133605092925651)) (node (lf 2056315) (lf 1062954527366152242) (lf 2056315) (lf 2056315))) (node (node (lf 83418980732527781374738436) (lf 954870335063883822) (lf 93465468026916) (lf 83418980732527781374738436)) (node (lf 93696104730988573316399126) (lf 8855301932278463594524) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 1062924286098399240) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018097) (lf 111057654505546) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719730843) (lf 85771570872336) (lf 990883184466690086) (lf 121508719730843)) (node (lf 9224227823600260169882) (lf 116559910174766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1004410478975811604) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 801715503818473480) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 76972793659404) (lf 13355901063)) (node (lf 127005875298439) (lf 11274616856) (lf 882806689014251576) (lf 127005875298439)) (node (lf 8634058124478159274122) (lf 1080966172666970164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209264) (lf 882798991828877354) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13892706439) (lf 131954482479128) (lf 7231925398996240449556) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 981902372551442456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 8855446079352376918102) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846266557) (lf 882810542942093372) (lf 16846266557) (lf 16846266557))) (node (node (lf 5838921751) (lf 927843788759089210) (lf 909824986230177828) (lf 5838921751)) (node (lf 1515577) (lf 95668786282536) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 801717705861644300) (lf 53332555816989) (lf 53332555816989)) (node (lf 3260681) (lf 1062970465587028060) (lf 3260681) (lf 3260681))) (node (node (lf 270351) (lf 95667175669776) (lf 882806686598234160) (lf 270351)) (node (lf 516151) (lf 113261912113206) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1062954525352886292) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 8707664918298619166728) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 8117477194329896861704) (lf 1204357)) (node (lf 2214830105) (lf 864770297587728400) (lf 945864778902454320) (lf 2214830105)) (node (lf 1597507) (lf 117661971955796) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004648) (lf 122608834625572) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 756683911430455428) (lf 3506553) (lf 7305793435686459179020) (lf 756683911430455428)) (node (lf 57728185999397) (lf 14630469656) (lf 8117477222917199183932) (lf 57728185999397)) (node (lf 13893197967) (lf 7822284278442500816950) (lf 13893197967) (lf 13893197967)) (node (lf 2040051) (lf 108858027065392) (lf 2040051) (lf 2040051))) (node (node (lf 10805715085) (lf 11275624488) (lf 846758100785922068) (lf 10805715085)) (node (lf 92487031301390908245950482) (lf 100066027552796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 1004396184519131144) (lf 135804116164807) (lf 135804116164807)) (node (lf 909407) (lf 990899676537126980) (lf 909407) (lf 909407))) (node (node (lf 10537361555) (lf 1080980471888609364) (lf 108858631045156) (lf 10537361555)) (node (lf 106115288719529) (lf 1080956277062271016) (lf 106115288719529) (lf 106115288719529)) (node (lf 794719) (lf 990896930777956364) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 666607514862911496) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 7748299120674179547148) (lf 2483101701)) (node (lf 1008911880453062800) (lf 9150449830861283524624) (lf 7231970451485188653106) (lf 1008911880453062800)) (node (lf 12027664488512300269574) (lf 864786790262145070) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234301610) (lf 122606686961702) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 954852740864573456) (lf 8707809035685718540300) (lf 1155085)) (node (lf 10994736881380318601250) (lf 117653515960344) (lf 8707809066472044118084) (lf 10994736881380318601250)) (node (lf 131956429406352) (lf 8265096213702441074752) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577880247) (lf 882803389875388466) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 14228414548) (lf 990873288862040084) (lf 12013756563)) (node (lf 31339638464533) (lf 954848888547082268) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120868889) (lf 1004411577682149384) (lf 8120868889) (lf 8120868889)) (node (lf 1827007) (lf 1004423676470984774) (lf 1827007) (lf 1827007))) (node (node (lf 51131384569877) (lf 756683904919994384) (lf 1062940778772693030) (lf 51131384569877)) (node (lf 103916399648923) (lf 9150539916047970631720) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 860280997248581652) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 74773770305544) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 8707610877302113878028) (lf 2617319431)) (node (lf 56628540203047) (lf 10469212184) (lf 909824988243640370) (lf 56628540203047)) (node (lf 6107553867) (lf 8265105211006091182126) (lf 6107553867) (lf 6107553867)) (node (lf 16040943823) (lf 990896932522786854) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 107214866432024) (lf 6567806583544469602324) (lf 3154255887)) (node (lf 61026049810471) (lf 981890277923356696) (lf 1062960569982451786) (lf 61026049810471)) (node (lf 133605092909203) (lf 8265123242996786741326) (lf 133605092909203) (lf 133605092909203)) (node (lf 2056427) (lf 882810542673657912) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670533) (lf 105564055535668) (lf 103358119936036) (lf 117108525670533)) (node (lf 101717107859607) (lf 8265069172313467502620) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 860268902083624972) (lf 138003542139083) (lf 138003542139083)) (node (lf 17248821441) (lf 1062972121162809418) (lf 17248821441) (lf 17248821441))) (node (node (lf 121508719763613) (lf 7600761199080276983824) (lf 6936777505910978658346) (lf 121508719763613)) (node (lf 33539064504349) (lf 136351119769646) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 909832138022010900) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 891787497708060680) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13745036271623) (lf 3211625) (lf 7305712370893166362636) (lf 13745036271623)) (node (lf 8486322021408760414342) (lf 864783491727163416) (lf 8117477220718175928376) (lf 8486322021408760414342)) (node (lf 7315628107) (lf 981890277923356724) (lf 7315628107) (lf 7315628107)) (node (lf 140753663541484) (lf 909832139498405930) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9346855575561) (lf 10940022812) (lf 8117369114535909539860) (lf 9346855575561)) (node (lf 35737416622097) (lf 1008926169741606936) (lf 35737416622097) (lf 35737416622097)) (node (lf 51132995510293) (lf 9150666047623862812768) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105533) (lf 891816086688284732) (lf 2105533) (lf 2105533))) (node (node (lf 14429642887) (lf 927847087293972544) (lf 1062947375842476068) (lf 14429642887)) (node (lf 35737953558569) (lf 105564391079976) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321749) (lf 860290892316508172) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 129757338239080) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 105562780467216) (lf 990893079265738800) (lf 1319067)) (node (lf 1564855) (lf 136351656640566) (lf 1564855) (lf 1564855)) (node (lf 1876165) (lf 91265840758820) (lf 1876165) (lf 1876165)) (node (lf 3359035) (lf 7453313342881852227592) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 8707809033486695284744) (lf 1204359)) (node (lf 2214797329) (lf 7084369458605781860368) (lf 945866977925742640) (lf 2214797329)) (node (lf 680003) (lf 119861129461846) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 115455096930340) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885902347) (lf 3416479) (lf 882782499758440460) (lf 2885902347)) (node (lf 57727649128457) (lf 95661001654296) (lf 990895279094595644) (lf 57727649128457)) (node (lf 131405532717255) (lf 7896161326730020814902) (lf 131405532717255) (lf 131405532717255)) (node (lf 2040021) (lf 115461539381296) (lf 2040021) (lf 2040021))) (node (node (lf 3422724115) (lf 963862690173468712) (lf 7748515297854340235284) (lf 3422724115)) (node (lf 1089973376620322978) (lf 116558702215196) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 999917328870719638) (lf 860285394489851912) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105583) (lf 122608700686404) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 1008923977362178134) (lf 111057654333476) (lf 12550627475)) (node (lf 105565532897448) (lf 8264979106917989695528) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843423) (lf 76972794044428) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 7231790284410349322248) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 828739301008506892) (lf 4630618117)) (node (lf 417827) (lf 7896161305839299887120) (lf 7305793456577180106802) (lf 417827)) (node (lf 14430101703) (lf 1080959575597154350) (lf 14430101703) (lf 14430101703)) (node (lf 1639371844329750628) (lf 1004403883113906214) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9887580933094851559428) (lf 1116999919636250640) (lf 81367081975828) (lf 9887580933094851559428)) (node (lf 129205167055019) (lf 136347495333912) (lf 7748542346939895201862) (lf 129205167055019)) (node (lf 63227623530515) (lf 8265105220901695832128) (lf 63227623530515) (lf 63227623530515)) (node (lf 9150697582724241866934) (lf 909832140035276850) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 14631067738) (lf 828753594659684388) (lf 1220629)) (node (lf 1499191) (lf 7084387479601361141788) (lf 1499191) (lf 1499191)) (node (lf 1549304248285167640) (lf 945830694914506760) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8658034753) (lf 1062958376529264710) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280084) (lf 819734300642705424) (lf 7453331373773036159014) (lf 85837127663781805736280084)) (node (lf 102816351084699) (lf 9150548923247225389096) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 860285395295158292) (lf 942187) (lf 942187)) (node (lf 3227943) (lf 8117315064743311228936) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 8707628891700623392780) (lf 4765048839)) (node (lf 100617059377319) (lf 864776894657298456) (lf 1062947375842918450) (lf 100617059377319)) (node (lf 58829979639883) (lf 9150666020136072118318) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 122606687420454) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 113262784528408) (lf 846758097833033748) (lf 5301985295)) (node (lf 96218744414351) (lf 963883575726948376) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 9150548947436481200212) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315707) (lf 1004411580903374904) (lf 16846315707) (lf 16846315707))) (node (node (lf 116558232961156) (lf 131952334995508) (lf 115454224236580) (lf 116558232961156)) (node (lf 135801968418983) (lf 8265096193911231774748) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 76972189581324) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 115461539561554) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730829) (lf 8855139796094808195088) (lf 7748542331546732412970) (lf 121508719730829)) (node (lf 106115557187741) (lf 13825065012) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990819) (lf 945837291984273428) (lf 1990819) (lf 1990819)) (node (lf 3162419) (lf 74773770403848) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9739988966106397196292) (lf 3178861) (lf 7231952416195958210572) (lf 9739988966106397196292)) (node (lf 31338833174565) (lf 981877083783626776) (lf 990893080071340088) (lf 31338833174565)) (node (lf 6241689613) (lf 963883575726948404) (lf 6241689613) (lf 6241689613)) (node (lf 8255332435) (lf 1004423674591936554) (lf 8255332435) (lf 8255332435))) (node (node (lf 26939175837705) (lf 878301993364799516) (lf 7231952420594004721684) (lf 26939175837705)) (node (lf 62126769446953) (lf 1117024657037197336) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916741) (lf 860264503768612872) (lf 14295916741) (lf 14295916741)) (node (lf 1941725) (lf 990896933999181884) (lf 1941725) (lf 1941725))) (node (node (lf 2214797333) (lf 954876381639639118) (lf 909828284765110308) (lf 2214797333)) (node (lf 66524279136297) (lf 119858042454056) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839366271999406669852) (lf 882782499154460684) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3457297) (lf 6272523563778688778248) (lf 3457297) (lf 3457297))) (node (node (lf 1826977) (lf 119856431841296) (lf 891816085010481200) (lf 1826977)) (node (lf 96716463925156082222497824) (lf 131953878499386) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047274535) (lf 14965669924) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 8707691939896383438856) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 8707709954294892953608) (lf 155653)) (node (lf 1237135) (lf 6715398548333900709904) (lf 1062952873400696880) (lf 1237135)) (node (lf 106115557171361) (lf 119859653066816) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781927) (lf 105015977410596) (lf 16577781927) (lf 16577781927))) (node (node (lf 92918464454791) (lf 3457393) (lf 8707691942095406694412) (lf 92918464454791)) (node (lf 57727649128487) (lf 426008) (lf 7748515319844572790844) (lf 57727649128487)) (node (lf 1495254456089477132) (lf 1008922871206674484) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1990867) (lf 122607894986800) (lf 1990867) (lf 1990867))) (node (node (lf 10035244966473436872716) (lf 963877533110681628) (lf 828743702276407316) (lf 10035244966473436872716)) (node (lf 11216124826914795094032) (lf 7822176177757792567324) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832803989) (lf 1004384089891045384) (lf 14832803989) (lf 14832803989)) (node (lf 1056891) (lf 1004411581708681284) (lf 1056891) (lf 1056891))) (node (node (lf 84626873552489231146975240) (lf 1117005970372755534) (lf 909830483788398628) (lf 84626873552489231146975240)) (node (lf 31339638497305) (lf 7822203205952626606120) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832853149) (lf 909804095509356556) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 7305541231908302716936) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3260747) (lf 666609713886167052) (lf 1597579)) (node (lf 6510092321) (lf 8855274904083629555728) (lf 115455700910128) (lf 6510092321)) (node (lf 1613893) (lf 131956025983066) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 12818645028) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3473791) (lf 891789699013197836) (lf 13624254603)) (node (lf 11342758024) (lf 1080959575597105176) (lf 8707755023276515573828) (lf 11342758024)) (node (lf 16175079631) (lf 8855301948771138011194) (lf 16175079631) (lf 16175079631)) (node (lf 8121147447) (lf 6980100144) (lf 8121147447) (lf 8121147447))) (node (node (lf 82814444134824463330082835) (lf 1597492) (lf 891794097059708948) (lf 82814444134824463330082835)) (node (lf 31339638579237) (lf 7084333436405832597532) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120885333) (lf 846751503112175624) (lf 8120885333) (lf 8120885333)) (node (lf 2056415) (lf 909835982755938374) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 1008926176385433690) (lf 129749620686884) (lf 8043618171440365453450)) (node (lf 1531963) (lf 9150449844055423057960) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 1062972117002059788) (lf 8657838173) (lf 8657838173)) (node (lf 3473695) (lf 747672307484622856) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3277145) (lf 945832893064970252) (lf 10000343173)) (node (lf 10773348927599102173218) (lf 8265105194513416765456) (lf 8707746006181656166450) (lf 10773348927599102173218)) (node (lf 8486466157489704943750) (lf 7822284274044454305838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 1004410480183771174) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174300680324) (lf 286744) (lf 891794094777729044) (lf 79174300680324)) (node (lf 1053944578863022218) (lf 1116992771199516696) (lf 990900776652734534) (lf 1053944578863022218)) (node (lf 102158438020455122562727954) (lf 9150593972437638709312) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130745) (lf 105015306682418) (lf 16712130745) (lf 16712130745))) (node (node (lf 29139004465157) (lf 16107724912) (lf 91266444738596) (lf 29139004465157)) (node (lf 93696104730989123407855654) (lf 7822284264148849655836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626206978075) (lf 105012488110088) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105585) (lf 990902975072010314) (lf 2105585) (lf 2105585))) (node (node (lf 103914386186389) (lf 1080943082922508304) (lf 8117459196424061763622) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 100067235512366) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 1004406080929234964) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 7305676339897124077576) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 891789696731316236) (lf 11208351879)) (node (lf 100617059360903) (lf 1008892084880637976) (lf 7453367412465659838520) (lf 100617059360903)) (node (lf 981897982089117834) (lf 1116992771199516724) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722695729) (lf 860285396771553322) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222795) (lf 119859854393368) (lf 990873288056373268) (lf 11745222795)) (node (lf 1071961176664260774) (lf 1008922871206674456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933397) (lf 8265123247394833252438) (lf 5704933397) (lf 5704933397)) (node (lf 2056413) (lf 105015709335608) (lf 2056413) (lf 2056413))) (node (node (lf 5838675991) (lf 1008913531129298998) (lf 846774590507466788) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 8265123215508996046876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 105012756086796) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 120959097700444) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 7822176171160722800656) (lf 97863514603568) (lf 8117414155484147122316)) (node (lf 1564735) (lf 16107044916) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 105013293416468) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 7748434226463977652232) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 8117459179931387346952) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 7895990169053459496976) (lf 107759119401008) (lf 1826959)) (node (lf 9445602264933595545760) (lf 123159127523406) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528037642281) (lf 122608700391460) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731907717) (lf 3252619) (lf 8117414146134136815628) (lf 9731907717)) (node (lf 26940786647049) (lf 13825064984) (lf 7453376421863937851452) (lf 26940786647049)) (node (lf 12322920488879339913230) (lf 1008926169741606964) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 107758515421232) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956873) (lf 1080971123422527516) (lf 7453331363877431509012) (lf 9731956873)) (node (lf 63225878454323) (lf 9150341751067296202780) (lf 63225878454323) (lf 63225878454323)) (node (lf 5839151175) (lf 860278797419986952) (lf 5839151175) (lf 5839151175)) (node (lf 1007727) (lf 945863680263340100) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 981901280086278228) (lf 990899676335603748) (lf 6107144219)) (node (lf 66524816023593) (lf 954855485616848936) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832803997) (lf 945860934504169484) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 630578721601978376) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3440975) (lf 7231790286609372577804) (lf 1089541)) (node (lf 12953329809) (lf 8043645186436697161744) (lf 129749620686896) (lf 12953329809)) (node (lf 1026937276495052932) (lf 136355548954736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 129757338239012) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 10939924496) (lf 909804097522712588) (lf 13624369291)) (node (lf 32438747488267) (lf 105557411659800) (lf 8707773037675025088580) (lf 32438747488267)) (node (lf 1843345) (lf 9150512907644345892928) (lf 1843345) (lf 1843345)) (node (lf 16712130775) (lf 1004406082942500914) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 13087801408) (lf 909808495569223700) (lf 14161191059)) (node (lf 29140480991253) (lf 819740897712701468) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120885273) (lf 1004410478170505224) (lf 8120885273) (lf 8120885273)) (node (lf 2023615) (lf 1004418178912763974) (lf 2023615) (lf 2023615))) (node (node (lf 33537319477269) (lf 1117015865977405536) (lf 882796790993518630) (lf 33537319477269)) (node (lf 67623924949019) (lf 8043735271623384268840) (lf 67623924949019) (lf 67623924949019)) (node (lf 843877) (lf 860278798225293332) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 846751500763168776) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 6936723446222775697420) (lf 13221666949)) (node (lf 1368103) (lf 9150593946049359642640) (lf 891810589734125618) (lf 1368103)) (node (lf 1613961) (lf 8265096203806836424750) (lf 1613961) (lf 1613961)) (node (lf 16175194343) (lf 1004413778718703654) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 107214061027352) (lf 1062930883167944724) (lf 1171471)) (node (lf 26941189349391) (lf 927847081589604376) (lf 8707809069770579001418) (lf 26941189349391)) (node (lf 118211795902611) (lf 8043744299713359953998) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255332443) (lf 1062947375842844722) (lf 8255332443) (lf 8255332443))) (node (node (lf 83418980840614172431630340) (lf 963877534318641198) (lf 1062942977795899428) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 9150449837458353291292) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 1062954524547579912) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018081) (lf 122609103339594) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223348365) (lf 6420169578360718196752) (lf 1062940778773151782) (lf 88521223348365)) (node (lf 1548349) (lf 119858445107246) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 891817739512496148) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 828737101985349640) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 1062926485121531916) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 92362466721816) (lf 8707746009480191049784) (lf 6715398561535624495238)) (node (lf 6241738821) (lf 927847081589604404) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132188991536) (lf 1004410480452206634) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 13892968591) (lf 136350381572120) (lf 7305712375291212873748) (lf 13892968591)) (node (lf 35737416622121) (lf 1008923970718318616) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820741) (lf 9150593984532266614870) (lf 6241820741) (lf 6241820741)) (node (lf 16846135485) (lf 882808887433527356) (lf 16846135485) (lf 16846135485))) (node (node (lf 12282159251) (lf 963872585778118714) (lf 945853783786012708) (lf 12282159251)) (node (lf 35737953558581) (lf 11274715176) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241869909) (lf 1004400582834143244) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 1062972122370768988) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 9664102416) (lf 891813885987192880) (lf 221199)) (node (lf 516143) (lf 116560447045686) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 1062930883168428052) (lf 6778560549) (lf 6778560549)) (node (lf 3408183) (lf 6936804508817045258248) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 909801898499457032) (lf 1335429)) (node (lf 2214830097) (lf 954842291477315600) (lf 990900775847247920) (lf 2214830097)) (node (lf 565315) (lf 123159530176596) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 111063492804644) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1138699) (lf 3539321) (lf 7453367388276404027404) (lf 1138699)) (node (lf 57727112224777) (lf 15033171992) (lf 909830485801779260) (lf 57727112224777)) (node (lf 16040714439) (lf 8265006136212335362102) (lf 16040714439) (lf 16040714439)) (node (lf 16712098005) (lf 122608834625584) (lf 16712098005) (lf 16712098005))) (node (node (lf 10805715081) (lf 11274838056) (lf 8707709960891962720276) (lf 10805715081)) (node (lf 92487031319405306755432466) (lf 102265050841116) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 118211661586583) (lf 105012487651336) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138689183988937637950) (lf 1004423676336767044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 1117009268907638868) (lf 1062958370958917668) (lf 10537361547)) (node (lf 136902151184567) (lf 7084369471799921393704) (lf 136902151184567) (lf 136902151184567)) (node (lf 778331) (lf 990868890211549196) (lf 778331) (lf 778331)) (node (lf 3391773) (lf 6567707497755597504520) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 666609717644263436) (lf 4630585349)) (node (lf 303139) (lf 7822347307946563190800) (lf 7748479285549995622450) (lf 303139)) (node (lf 12027736546106338197510) (lf 954858784151732270) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 860285396503117862) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559947) (lf 954870333050617872) (lf 990868890815528972) (lf 15944059559947)) (node (lf 10994736874783047434250) (lf 119852807651352) (lf 990899677141106756) (lf 10994736874783047434250)) (node (lf 1728595) (lf 8855392024062220468288) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1004410480989077554) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 14228676692) (lf 8707854076080038838292) (lf 14161240211)) (node (lf 33538661720085) (lf 1008892084880834588) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967193) (lf 909832137216704520) (lf 8120967193) (lf 8120967193)) (node (lf 9445859000902036996286) (lf 108864469794886) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 9663873040) (lf 6936777503711955402790) (lf 51131384569869)) (node (lf 138001394393267) (lf 8043744278822639026216) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 105013292957716) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 1062924286098178056) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 765688905688498188) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 783712100156669976) (lf 8117513246216660074546) (lf 88859811120685952419553314)) (node (lf 7181295691) (lf 8855401021365870575662) (lf 7181295691) (lf 7181295691)) (node (lf 16040943791) (lf 1004423674323501094) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 105557411520536) (lf 6936741465019331723284) (lf 5301739535)) (node (lf 91277957943850287122169870) (lf 1008911876090232856) (lf 990907373722501202) (lf 91277957943850287122169870)) (node (lf 8929206034056162730178) (lf 8043744303011894837332) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2056411) (lf 882806688410271800) (lf 2056411) (lf 2056411))) (node (node (lf 85771907383428) (lf 116559171977268) (lf 107756703318052) (lf 85771907383428)) (node (lf 135802102669479) (lf 8855364982673246896156) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 666609717040283660) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 990907379560972370) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 7822122127965194256400) (lf 7231925411090868355114) (lf 103914386137229)) (node (lf 35738221977629) (lf 12214255668) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 909808494965243924) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 909801896485978120) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13745036271621) (lf 3228009) (lf 801717706465624076) (lf 13745036271621)) (node (lf 8486322024707295297670) (lf 927833887449874456) (lf 8707773031077955321912) (lf 8486322024707295297670)) (node (lf 6241738765) (lf 1008911876090232884) (lf 6241738765) (lf 6241738765)) (node (lf 1990771) (lf 1004413778987139114) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854093) (lf 10469531676) (lf 801722104512135188) (lf 26939175854093)) (node (lf 62126769446959) (lf 1117012562409111576) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330785989) (lf 122607895044152) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248919773) (lf 1004411581171810364) (lf 17248919773) (lf 17248919773))) (node (node (lf 14429905047) (lf 954868679756480547) (lf 846777889042399268) (lf 14429905047)) (node (lf 35737953558553) (lf 113260972589096) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555767837) (lf 846753702135431180) (lf 53332555767837) (lf 53332555767837)) (node (lf 3375377) (lf 5460866824533992112136) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 113259361976336) (lf 101162049536048) (lf 1319063)) (node (lf 1564847) (lf 105565599039546) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 122606686879780) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 7748461248061741924360) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 990866691792273416) (lf 1335431)) (node (lf 4362346521) (lf 7822239221555506102288) (lf 990902974870536240) (lf 4362346521)) (node (lf 1614019) (lf 123159664394326) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 122609640030244) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3359103) (lf 8707745985290935238668) (lf 5033517067)) (node (lf 57728185999369) (lf 819750793317302296) (lf 8707854098070271393852) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 8265096208204882935862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16711983317) (lf 122609640030256) (lf 16711983317) (lf 16711983317))) (node (node (lf 5570207763) (lf 1008898686447255592) (lf 8117450179329202356244) (lf 5570207763)) (node (lf 1089971177395601554) (lf 117658213859356) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553951382) (lf 801715506838388744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105567) (lf 1062957277017636932) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 1080981569252753494) (lf 1062960569982205988) (lf 14698111123)) (node (lf 1116998273120780456) (lf 7822284270745919422504) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827035) (lf 122604942589964) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 7453151213295266594824) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 846753699786424332) (lf 2483200005)) (node (lf 1368227) (lf 8043735258429244735504) (lf 7453367409167124955186) (lf 1368227)) (node (lf 13893165191) (lf 7084369475098456277038) (lf 13893165191) (lf 13893165191)) (node (lf 16175177963) (lf 860290894061338662) (lf 16175177963) (lf 16175177963))) (node (node (lf 86321394720907) (lf 85764256006168) (lf 801722100888141844) (lf 86321394720907)) (node (lf 129204361715851) (lf 864791188308672536) (lf 8117477228414757322822) (lf 129204361715851)) (node (lf 63228026216531) (lf 8855401031261475225664) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 1004413779524010034) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 14631329882) (lf 846767993437601828) (lf 29139004465171)) (node (lf 31339772796967) (lf 7600896313666168111132) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248956272664) (lf 1004418174752014344) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8657969249) (lf 1062958370959122502) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280076) (lf 864770297587499024) (lf 846767996390572070) (lf 85837127663781805736280076)) (node (lf 138001260109995) (lf 8265123222106065813544) (lf 138001260109995) (lf 138001260109995)) (node (lf 942115) (lf 801722103908155412) (lf 942115) (lf 942115)) (node (lf 3309863) (lf 747672311913824264) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 801717702841729036) (lf 9597689991)) (node (lf 96218610196615) (lf 927827290380009496) (lf 7231970454783723536440) (lf 96218610196615)) (node (lf 99740291233317385788735498) (lf 864791188308672564) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 1062954526560845862) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 116559171977240) (lf 882786895388868628) (lf 9731956875)) (node (lf 131403384971431) (lf 1008919572671741976) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 8265123246295321624660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250203) (lf 1004413779926663224) (lf 16846250203) (lf 16846250203))) (node (node (lf 954848892909928580) (lf 878307492667850806) (lf 120952453464100) (lf 954848892909928580)) (node (lf 135801968418967) (lf 8855392004271011168284) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191345281055680184474) (lf 122604942032908) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3260675) (lf 115455701016658) (lf 3260675) (lf 3260675))) (node (node (lf 6936696433977169445004) (lf 92368640737296) (lf 828760191729549360) (lf 6936696433977169445004)) (node (lf 12953559227) (lf 14227767348) (lf 12953559227) (lf 12953559227)) (node (lf 1597603) (lf 1004418175557320724) (lf 1597603) (lf 1597603)) (node (lf 3195187) (lf 1062924286098276360) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740061023700435124228) (lf 3244397) (lf 7305739392490930634764) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 1008898681950502936) (lf 8707854095871248138296) (lf 22542605918217)) (node (lf 7315431437) (lf 981897974504865844) (lf 7315431437) (lf 7315431437)) (node (lf 8255332403) (lf 105014769811498) (lf 8255332403) (lf 8255332403))) (node (node (lf 26940249612301) (lf 927831143905607708) (lf 7305739396888977145876) (lf 26940249612301)) (node (lf 62125695639569) (lf 92369446043676) (lf 62125695639569) (lf 62125695639569)) (node (lf 117112149942421) (lf 630578720997998600) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941693) (lf 1004423675799896124) (lf 1941693) (lf 1941693))) (node (node (lf 31337759285257) (lf 954876383787122766) (lf 990893079265738788) (lf 31337759285257)) (node (lf 66524279136281) (lf 123156577386536) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890978005) (lf 1004410478438940684) (lf 123709890978005) (lf 123709890978005)) (node (lf 3490065) (lf 630578717843881992) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 123154966773776) (lf 909830483788398640) (lf 1269911)) (node (lf 96718788228421268288241712) (lf 136351925076026) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6912794663) (lf 105015306240036) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 7231970428395444469768) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 7453367386077380771848) (lf 90119)) (node (lf 1564823) (lf 6862972500923845558288) (lf 909834881834975280) (lf 1564823)) (node (lf 141300197728441) (lf 123158187999296) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 122608163455012) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907719) (lf 3482023) (lf 7231970430594467725324) (lf 9731907719)) (node (lf 57728185999399) (lf 12214255640) (lf 8117450201319434911804) (lf 57728185999399)) (node (lf 1695823) (lf 1080980466318344244) (lf 1695823) (lf 1695823)) (node (lf 1990835) (lf 105015977410608) (lf 1990835) (lf 1990835))) (node (node (lf 10035244966473436872712) (lf 1008913529384468508) (lf 8707691946493453205524) (lf 10035244966473436872712)) (node (lf 1466419) (lf 8043537106642709839900) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 105012487553032) (lf 14295802005) (lf 14295802005)) (node (lf 1056887) (lf 909834889686761540) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 963886874261880867) (lf 103361072824356) (lf 1269787)) (node (lf 66524279119913) (lf 8855220874082240544808) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305045) (lf 909832137485139980) (lf 15101305045) (lf 15101305045)) (node (lf 3293461) (lf 7453115184498247565320) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3391821) (lf 6567707499954620760076) (lf 1335443)) (node (lf 10805813393) (lf 7600923328666862616592) (lf 1062964968028782640) (lf 10805813393)) (node (lf 5704818693) (lf 136354072559706) (lf 5704818693) (lf 5704818693)) (node (lf 15906726059) (lf 6980100132) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3506559) (lf 8707754992490189996044) (lf 11476787339)) (node (lf 101166412513416) (lf 1116988373152940056) (lf 7748542345840383574084) (lf 101166412513416)) (node (lf 15101190289) (lf 8265096210403906191418) (lf 15101190289) (lf 15101190289)) (node (lf 7986896951) (lf 129757338239024) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 12215148598) (lf 8707754996888236507156) (lf 10134659219)) (node (lf 31339638579221) (lf 7600842270470639566876) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167513) (lf 1004406080123928584) (lf 5839167513) (lf 5839167513)) (node (lf 2056383) (lf 1004413780866187334) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 1117012567442522202) (lf 801731996492890150) (lf 1286173)) (node (lf 33539064487979) (lf 7822347321140702724136) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 105013292859412) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490079) (lf 74770012209160) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3342681) (lf 76972793561100) (lf 13221568645)) (node (lf 10773348921001831055364) (lf 8855401004873196158992) (lf 7453376416366379712562) (lf 10773348921001831055364)) (node (lf 1630405) (lf 7896071250339426730030) (lf 1630405) (lf 1630405)) (node (lf 7584210991) (lf 891817740720455718) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771571798154) (lf 1335320) (lf 909808493555646484) (lf 85771571798154)) (node (lf 8633913991695749628042) (lf 864793387331960856) (lf 8707854103567829532742) (lf 8633913991695749628042)) (node (lf 102158438020456222074355730) (lf 9150666030031676768320) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17249018041) (lf 97863514972210) (lf 17249018041) (lf 17249018041))) (node (node (lf 46732801187861) (lf 16644333688) (lf 1062940778772611108) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 8043645193033766928412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 74773770788872) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105569) (lf 1004423676739420234) (lf 2105569) (lf 2105569))) (node (node (lf 103914386186381) (lf 1116971880478343184) (lf 8707755006783841157158) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 102266258800686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 882810540257738772) (lf 1876163) (lf 1876163)) (node (lf 3260715) (lf 765686710423339016) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 909804095509233676) (lf 13355835527)) (node (lf 127005875364007) (lf 1080949679992307736) (lf 7748515317645549535288) (lf 127005875364007)) (node (lf 1053955576127045770) (lf 954865381221548084) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577312605488510992432) (lf 860288695306485802) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13892706443) (lf 123156241842200) (lf 81370840170516) (lf 13892706443)) (node (lf 1071961176664260750) (lf 1080980466318344216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995625029) (lf 8855419057754612645974) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056381) (lf 101162049855544) (lf 2056381) (lf 2056381))) (node (node (lf 3691175955) (lf 1116999922186387510) (lf 882803388063301668) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 8855419025868775440412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 122604942131212) (lf 53332555817045) (lf 53332555817045)) (node (lf 3178761) (lf 120953259155548) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615890572) (lf 8043537100045640073232) (lf 1062947375842476080) (lf 8117414157133615890572)) (node (lf 532543) (lf 16643981364) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 81370840555540) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 8117369107938839773192) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 891787499989942280) (lf 1106053)) (node (lf 8191210140627507527822) (lf 8855220860888101011472) (lf 1062957271447273520) (lf 8191210140627507527822)) (node (lf 1153027620231151776) (lf 131955220676686) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196226605860044900) (lf 108864469516324) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11342520453) (lf 3424633) (lf 846753702739410956) (lf 11342520453)) (node (lf 57727649128485) (lf 14227767320) (lf 891816087292264508) (lf 57727649128485)) (node (lf 13893198023) (lf 1080983764853276724) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 122608700391472) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 1116999920441557020) (lf 7748479269057321205780) (lf 88520417976457)) (node (lf 63225878470707) (lf 95667980976156) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839151127) (lf 1004393985495842824) (lf 5839151127) (lf 5839151127)) (node (lf 1007711) (lf 1004418178778546244) (lf 1007711) (lf 1007711))) (node (node (lf 3959644179) (lf 1008922875703066708) (lf 107759119400996) (lf 3959644179)) (node (lf 66524816023577) (lf 963862685005807656) (lf 66524816023577) (lf 66524816023577)) (node (lf 1008927827197329564) (lf 945832893937762316) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3473689) (lf 8707493781512778776584) (lf 3473689) (lf 3473689)))) (node (node (node (lf 872488965) (lf 3457359) (lf 7305577262904345001996) (lf 872488965)) (node (lf 15100813457) (lf 8265006115321614434320) (lf 6936804531906789441586) (lf 15100813457)) (node (lf 1630279) (lf 819750793317351470) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1004396186532397094) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 13087408144) (lf 8707773006888699510796) (lf 13624500363)) (node (lf 58827831894059) (lf 113254932578328) (lf 8117513256112264724548) (lf 58827831894059)) (node (lf 1974417) (lf 7896161332227578953792) (lf 1974417) (lf 1974417)) (node (lf 16712130743) (lf 882803388063408178) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 13825761358) (lf 8707773011286746021908) (lf 12013723795)) (node (lf 33538930286629) (lf 864776894657495068) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120967253) (lf 891817738707189768) (lf 8120967253) (lf 8120967253)) (node (lf 1958111) (lf 990900782491205702) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 1117024662070427760) (lf 990883183661023270) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 8265096200508301541416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 747678908379611156) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 882780298319003656) (lf 3227941) (lf 3227941)))) (node (node (node (lf 882786900221427845) (lf 3473755) (lf 7305658327697637818380) (lf 882786900221427845)) (node (lf 30239724216359) (lf 9150666003643397701648) (lf 8707755013380910923826) (lf 30239724216359)) (node (lf 13289160840) (lf 8855392014166615818286) (lf 13289160840) (lf 13289160840)) (node (lf 16175194319) (lf 945860936248999974) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973579) (lf 13086654488) (lf 747678905225494548) (lf 1140973579)) (node (lf 26941189316623) (lf 954868679756480536) (lf 990902975675990090) (lf 26941189316623)) (node (lf 133605361361107) (lf 8265105228598277226574) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255135803) (lf 1062972119552196658) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840616371454885892) (lf 1008913530592428078) (lf 97859890708516) (lf 83418980840616371454885892)) (node (lf 101717107957911) (lf 7822347314543632957468) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 1062924286098661384) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018049) (lf 1062960575552520266) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638221) (lf 702640710196887568) (lf 846770192460939306) (lf 103914654638221)) (node (lf 35738222026805) (lf 123156980039726) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 891794096455729172) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 846751500763267080) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 6936777489418304241676) (lf 7305658333200028598407)) (node (lf 8486322024707362447522) (lf 819747494782369816) (lf 8117459206319666413624) (lf 8486322024707362447522)) (node (lf 7315480645) (lf 954868679756480564) (lf 7315480645) (lf 7315480645)) (node (lf 16175194349) (lf 891817740988891178) (lf 16175194349) (lf 16175194349))) (node (node (lf 7600842263877932630150) (lf 136352529055768) (lf 7453286327881157722132) (lf 7600842263877932630150)) (node (lf 26941189333009) (lf 1080981565829988376) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820693) (lf 9150666042126304673878) (lf 6241820693) (lf 6241820693)) (node (lf 2105581) (lf 1004410481660166204) (lf 2105581) (lf 2105581))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 990889780730806308) (lf 14429642899)) (node (lf 31339772813337) (lf 100066832859176) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294557) (lf 860288693293219852) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326217) (lf 129755190755432) (lf 3326217) (lf 3326217))) (node (node (lf 188431) (lf 100065222246416) (lf 909828284765110320) (lf 188431)) (node (lf 1581247) (lf 123157516910646) (lf 1581247) (lf 1581247)) (node (lf 1941733) (lf 1062972117538930708) (lf 1941733) (lf 1941733)) (node (lf 3424567) (lf 7231952413996934955016) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 8707773004689676255240) (lf 1597573)) (node (lf 4362346525) (lf 1008885487811067920) (lf 108858631045168) (lf 4362346525)) (node (lf 581699) (lf 131955623329876) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 122609103093796) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 2885787659) (lf 3187075) (lf 7748515293456293724172) (lf 2885787659)) (node (lf 31339370061833) (lf 16107044888) (lf 8707773033276978577468) (lf 31339370061833)) (node (lf 13893165199) (lf 8855301946572114755638) (lf 13893165199) (lf 13893165199)) (node (lf 1990869) (lf 111063492804656) (lf 1990869) (lf 1990869))) (node (node (lf 720655664502898824) (lf 13087604776) (lf 7305793440084505690132) (lf 720655664502898824)) (node (lf 102816619585683) (lf 105563585773596) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 74773166424072) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105595) (lf 107764958167108) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 981902379597906006) (lf 945866977925742628) (lf 12550643867)) (node (lf 136901614297257) (lf 7822239234749645635624) (lf 136901614297257) (lf 136901614297257)) (node (lf 778327) (lf 1004423672578670604) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 6789068426640514777096) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3195219) (lf 8707529812508821061644) (lf 1409392645)) (node (lf 319523) (lf 7896134284241535614992) (lf 846774593460338738) (lf 319523)) (node (lf 12027736550504384708614) (lf 963865983540690990) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194667) (lf 1004400584578973734) (lf 7584194667) (lf 7584194667))) (node (node (lf 1140957195) (lf 963877532305375248) (lf 8707854071681992327180) (lf 1140957195)) (node (lf 10994736881380117200906) (lf 123151745187864) (lf 8707854102468317904964) (lf 10994736881380117200906)) (node (lf 50033618231379) (lf 9150539929242110165056) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 891817741525762098) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 14362632278) (lf 1062930883168501780) (lf 14161436819)) (node (lf 11363464596172608782356) (lf 1080949679992504348) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1549304248956272724) (lf 1004413776705437704) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8658034801) (lf 108858631249990) (lf 8658034801) (lf 8658034801))) (node (node (lf 85835946946058649289785356) (lf 783705503086870544) (lf 7231925408891845099558) (lf 85835946946058649289785356)) (node (lf 103916399583387) (lf 8265105207707556298792) (lf 103916399583387) (lf 103916399583387)) (node (lf 843843) (lf 122605479002132) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 747672308155727880) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 7305676342096147333132) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 85765396856856) (lf 945853785262669874) (lf 88859811084653856798556166)) (node (lf 5302214667) (lf 9150548926545760272430) (lf 5302214667) (lf 5302214667)) (node (lf 16040911055) (lf 105014501376038) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723147) (lf 105557613084696) (lf 801722100888240148) (lf 5301723147)) (node (lf 91277957943850287122137102) (lf 1080969471201902616) (lf 1062964968028962898) (lf 91277957943850287122137102)) (node (lf 8043744303020015894674) (lf 8265105231896812109908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056379) (lf 1004410481391730744) (lf 2056379) (lf 2056379))) (node (node (lf 954848892909928580) (lf 123156241842228) (lf 108856349163556) (lf 954848892909928580)) (node (lf 135802102669463) (lf 7896161312436369653788) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855819) (lf 1004384090159480844) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 990907373118521426) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 8043483056850111528976) (lf 7453331375972059414570) (lf 121506572181645)) (node (lf 1423172670715281460) (lf 12482723892) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1925283) (lf 1004413777510744084) (lf 1925283) (lf 1925283)) (node (lf 3211569) (lf 945830694041813000) (lf 3211569) (lf 3211569)))) (node (node (node (lf 22541666230281) (lf 3309929) (lf 8707664920497642422284) (lf 22541666230281)) (node (lf 1384489) (lf 954855485616750616) (lf 8117513249515194957880) (lf 1384489)) (node (lf 7315480589) (lf 1080969471201902644) (lf 7315480589) (lf 7315480589)) (node (lf 7986896979) (lf 945860936517435434) (lf 7986896979) (lf 7986896979))) (node (node (lf 26939175854089) (lf 89620667072540) (lf 8707664924895688933396) (lf 26939175854089)) (node (lf 62125695688721) (lf 1080987063388209176) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832804051) (lf 107764958093380) (lf 14832804051) (lf 14832804051)) (node (lf 17248919741) (lf 1004413780195098684) (lf 17248919741) (lf 17248919741))) (node (node (lf 963870385950048390) (lf 954868679756505152) (lf 882806686598234148) (lf 963870385950048390)) (node (lf 66524816023607) (lf 116559507521576) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 1004406080392364044) (lf 6510321693) (lf 6510321693)) (node (lf 3408145) (lf 630578717038575624) (lf 3408145) (lf 3408145))) (node (node (lf 1319055) (lf 116557896908816) (lf 1062950674377408560) (lf 1319055)) (node (lf 1581121) (lf 116560715481146) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 105014769303588) (lf 7986815079) (lf 7986815079)) (node (lf 3440955) (lf 8117396129536604045320) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 8707854069482969071624) (lf 1597575)) (node (lf 6509830169) (lf 8855256889685120040976) (lf 111057654333488) (lf 6509830169)) (node (lf 1630403) (lf 131955757547606) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 120959097602084) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3383707) (lf 7453376395475658784780) (lf 9597722763)) (node (lf 101716168335497) (lf 864786790262095896) (lf 1062952873401057340) (lf 101716168335497)) (node (lf 1843407) (lf 7600923351756606799930) (lf 1843407) (lf 1843407)) (node (lf 1876181) (lf 120959097602096) (lf 1876181) (lf 1876181))) (node (node (lf 5570224147) (lf 11678277678) (lf 882786897804951572) (lf 5570224147)) (node (lf 1089973376418857106) (lf 123155772080156) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553853078) (lf 1004400582565707784) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105535) (lf 1062957271447494724) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 1080981571400237142) (lf 1062964968028782628) (lf 12550627467)) (node (lf 136352328261814) (lf 8043645199630836695080) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827031) (lf 1062926485121654796) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 8117233999950018412552) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 882782497342259212) (lf 4630683653)) (node (lf 1400995) (lf 8265096187314162008080) (lf 7748515314347014651954) (lf 1400995)) (node (lf 15503909063) (lf 8855256906177794457646) (lf 15503909063) (lf 15503909063)) (node (lf 16175177957) (lf 1004406082137194534) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321394720901) (lf 85766403489816) (lf 828743699055018004) (lf 86321394720901)) (node (lf 837765199679471754) (lf 954863182198259736) (lf 909835983359918150) (lf 837765199679471754)) (node (lf 102158438020456222141603906) (lf 9150548936441364922432) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8658034793) (lf 945860937054306354) (lf 8658034793) (lf 8658034793))) (node (node (lf 29139004497941) (lf 15033720928) (lf 882796790993436708) (lf 29139004497941)) (node (lf 30239992635415) (lf 7822257242551085383708) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 990896930509520904) (lf 1794139) (lf 1794139)) (node (lf 8657969217) (lf 1062972120894373958) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663780156267462668) (lf 954842291477086224) (lf 7305793449980110340134) (lf 85837127663780156267462668)) (node (lf 138001260109979) (lf 8855419032465845207080) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 860288693830090772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 8707610875103090622472) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 828739301008605196) (lf 10134560903)) (node (lf 127005338443943) (lf 954848888546885656) (lf 846777891995222072) (lf 127005338443943)) (node (lf 129207314800843) (lf 954863182198259764) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 1062972118746890278) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 116561319460888) (lf 891794094777827348) (lf 9731956871)) (node (lf 131403384971407) (lf 1117005965339246616) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 16846250171) (lf 945860937456959544) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558702747780) (lf 927841589735833654) (lf 6979715108) (lf 116558702747780)) (node (lf 135801968320663) (lf 8043744272225569259548) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 860278797688422412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 122609640210514) (lf 3285391) (lf 3285391))) (node (node (lf 8117288054694580748428) (lf 6420223621556246741008) (lf 846774590507466800) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 14362001460) (lf 12685107357) (lf 12685107357)) (node (lf 8929278100447367282850) (lf 990896931314827284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277107) (lf 6936777487219280986120) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740061028098481635332) (lf 3342701) (lf 7453313345080875483148) (lf 9740061028098481635332)) (node (lf 57727112241189) (lf 1080956277062172696) (lf 1062950674377801784) (lf 57727112241189)) (node (lf 7315628045) (lf 1008919572671742004) (lf 7315628045) (lf 7315628045)) (node (lf 7718199347) (lf 105015306240048) (lf 7718199347) (lf 7718199347))) (node (node (lf 26940249612297) (lf 954852741669879836) (lf 7453313349478921994260) (lf 26940249612297)) (node (lf 62126769446929) (lf 756690502795198492) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916693) (lf 1004379691844468744) (lf 14295916693) (lf 14295916693)) (node (lf 1810621) (lf 105015977771068) (lf 1810621) (lf 1810621))) (node (node (lf 1677893641) (lf 963883580894396494) (lf 101162049536036) (lf 1677893641)) (node (lf 35737953542185) (lf 131952670539816) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305051) (lf 891817738975625228) (lf 15101305051) (lf 15101305051)) (node (lf 3522833) (lf 6789032397843495747592) (lf 3522833) (lf 3522833))) (node (node (lf 1269903) (lf 131951059927056) (lf 945859281344233520) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 113262583201856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 97862910623780) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 7305757404690416893960) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 882780300735184904) (lf 155655)) (node (lf 1826967) (lf 7084333429808762830864) (lf 945863679390810160) (lf 1826967)) (node (lf 869299194305118368) (lf 131954281152576) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1108016365720617126) (lf 107764957872164) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11342520455) (lf 3506545) (lf 7305757406889440149516) (lf 11342520455)) (node (lf 57727112241161) (lf 12482723864) (lf 882808888037507132) (lf 57727112241161)) (node (lf 12322920488879339946054) (lf 981902372551442484) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880275) (lf 103360468844592) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035244966473436856328) (lf 1080949679992365084) (lf 7231970434992514236436) (lf 10035244966473436856328)) (node (lf 32439284441139) (lf 8264898035527627112476) (lf 32439284441139) (lf 32439284441139)) (node (lf 990909030104334484) (lf 74773166325768) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056879) (lf 909834883244310596) (lf 1056879) (lf 1056879))) (node (node (lf 1946378259) (lf 963886879429279828) (lf 1062952873400696868) (lf 1946378259)) (node (lf 66524279119897) (lf 819747494782468136) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890928797) (lf 909804096918732812) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326229) (lf 7748263089678137262088) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3359055) (lf 6789068428839538032652) (lf 1597587)) (node (lf 12953329821) (lf 7822284257551779889168) (lf 120953259130928) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 131956428636256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 14966128676) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3539327) (lf 7748542315054057996300) (lf 13624270987)) (node (lf 12349415560) (lf 100059182432280) (lf 8117477227315245695044) (lf 12349415560)) (node (lf 16174932113) (lf 7822347334334842257472) (lf 16174932113) (lf 16174932113)) (node (lf 16712130803) (lf 860288695843356722) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 12483584058) (lf 7748542319452104507412) (lf 10403094675)) (node (lf 33538661834789) (lf 8264925057125391384604) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120967255) (lf 882810539452432392) (lf 8120967255) (lf 8120967255)) (node (lf 2023663) (lf 945864786217418822) (lf 2023663) (lf 2023663))) (node (node (lf 51129237069837) (lf 1080987068958376032) (lf 828753594659766310) (lf 51129237069837)) (node (lf 32439015923739) (lf 8043708250025619996712) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304993) (lf 81370236092436) (lf 15101304993) (lf 15101304993)) (node (lf 3522847) (lf 801715503818375176) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 1062926485121433612) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 9150548910053085855760) (lf 7748524321546269409330) (lf 88255274414891845003001860)) (node (lf 13356277897) (lf 8855301942174068244526) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 1004411579695415334) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771370446980) (lf 548888) (lf 945837291111481364) (lf 85771370446980)) (node (lf 1433647) (lf 954865381221548056) (lf 1062958370959196230) (lf 1433647)) (node (lf 120410953392339) (lf 7896161339924160348238) (lf 120410953392339) (lf 120410953392339)) (node (lf 140754200477880) (lf 122607492726834) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 83417800140907063963435012) (lf 16644595832) (lf 846770192460890148) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 8265006121918684200988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 122604674154504) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105537) (lf 111063493050442) (lf 2105537) (lf 2105537))) (node (node (lf 121506572230797) (lf 6198808649475800924176) (lf 7748542329347709157414) (lf 121506572230797)) (node (lf 9224227824150619963546) (lf 105564793733166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 882786897200971796) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 8707628889501600137224) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 990868890009862156) (lf 11208417415)) (node (lf 127005338427527) (lf 1116978477548142616) (lf 8117450199120411656248) (lf 127005338427527)) (node (lf 1053962173196812426) (lf 963872580610506804) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242032) (lf 882810541734133802) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 11745222791) (lf 123158389325848) (lf 1062930883168043028) (lf 11745222791)) (node (lf 1071961176664227982) (lf 1117009263874179096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 9150566962934502342742) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846266589) (lf 1062954527768805432) (lf 16846266589) (lf 16846266589))) (node (node (lf 5838659603) (lf 864793393975787578) (lf 891810587452260388) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 8855446047466539712540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 860285394758287372) (lf 6510321755) (lf 6510321755)) (node (lf 3211529) (lf 122610311299164) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 8855193839290336739344) (lf 846777889042399280) (lf 270363)) (node (lf 516155) (lf 105565330604086) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 122605479460884) (lf 7315693637) (lf 7315693637)) (node (lf 3506485) (lf 801715507442368520) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 8707754990291166740488) (lf 1138821)) (node (lf 1318945) (lf 9150368766067990708240) (lf 909835981346619440) (lf 1318945)) (node (lf 1153027620231119008) (lf 136353267253326) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282160193960349040680) (lf 108858027065380) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11342585993) (lf 3449251) (lf 8707709956493916209164) (lf 11342585993)) (node (lf 31338833158153) (lf 14362001432) (lf 7748542341442337062972) (lf 31338833158153)) (node (lf 16040714443) (lf 1080987063388209204) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 108864469516336) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940489) (lf 11274616867) (lf 8117414150532183326740) (lf 9731940489)) (node (lf 92484965266054652776169490) (lf 10469408796) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038389123694614) (lf 860280996443275272) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974959) (lf 990899682979577924) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 1008922877850550356) (lf 1062957271447273508) (lf 6107389979)) (node (lf 66524279021593) (lf 1008898681950601256) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 1004418175020449804) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 666607514057605128) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 7453151215494289850380) (lf 1409359877)) (node (lf 15101075617) (lf 8855301925681393827856) (lf 8707691962986127622194) (lf 15101075617)) (node (lf 12027736550504854511682) (lf 837765192095268910) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 105014500917286) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 927831143100301328) (lf 8117513225325939146764) (lf 7453250302387237781643)) (node (lf 10994520702000933650442) (lf 116553870114840) (lf 945863680867319876) (lf 10994520702000933650442)) (node (lf 16175079569) (lf 8043735284817523802176) (lf 16175079569) (lf 16175079569)) (node (lf 16577880279) (lf 882810542271004722) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 13826023502) (lf 8117513229723985657876) (lf 14161207443)) (node (lf 33538930286613) (lf 927827290380206108) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510256153) (lf 891787499385962504) (lf 6510256153) (lf 6510256153)) (node (lf 1958079) (lf 990900776048754758) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 702640708586242064) (lf 91266444820518) (lf 51129237020685)) (node (lf 103916399648939) (lf 8855392010868080934952) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 1004393986301149204) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 990866690986508296) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3490139) (lf 747674510937079820) (lf 1105927)) (node (lf 30239724199943) (lf 756690501989793816) (lf 7748542335944778924082) (lf 30239724199943)) (node (lf 1663051) (lf 8043744282121173909550) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 1004418176765280294) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973575) (lf 107214597963800) (lf 6936723450620822208532) (lf 1140973575)) (node (lf 25841409253391) (lf 963875879145439256) (lf 8707854105766852788298) (lf 25841409253391)) (node (lf 133605361377491) (lf 9150548944137946316878) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056435) (lf 860290895269298232) (lf 2056435) (lf 2056435))) (node (node (lf 117108525670547) (lf 1116999921649516590) (lf 101158828245028) (lf 117108525670547)) (node (lf 135802102669491) (lf 7896134290838605381660) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 1062972116733624328) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248952513) (lf 1062960569982378058) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682637) (lf 7084252365015470014480) (lf 93465468076074) (lf 121506840682637)) (node (lf 35738222026781) (lf 131953073193006) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 1004411578487455764) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 882780298319101960) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122313) (lf 3178857) (lf 7231925394598193938444) (lf 1122313)) (node (lf 8486285992611741450374) (lf 837761893560287256) (lf 8707755016679445807160) (lf 8486285992611741450374)) (node (lf 5033730061) (lf 963875879145439284) (lf 5033730061) (lf 5033730061)) (node (lf 17248952557) (lf 1004411579963850794) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187857) (lf 878294296783290396) (lf 7748434233061047418900) (lf 1187857)) (node (lf 62125695688745) (lf 1117010363385823256) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704818709) (lf 9150593986731289870426) (lf 5704818709) (lf 5704818709)) (node (lf 2105565) (lf 891817742196850748) (lf 2105565) (lf 2105565))) (node (node (lf 12282159239) (lf 1116999922454822970) (lf 97863514603556) (lf 12282159239)) (node (lf 66524279136309) (lf 102265856147496) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241869853) (lf 1004403881369075724) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 129749620686943) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572614215221262) (lf 102264245534736) (lf 945857082320945200) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 131953610063926) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 105014500835364) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 7305739390291907379208) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 8117513223126915891208) (lf 1138823)) (node (lf 6509830173) (lf 1080943082922737680) (lf 1062958370958917680) (lf 6509830173)) (node (lf 614467) (lf 136353669906516) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 115461539381284) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3219847) (lf 8117450174931155845132) (lf 5033271307)) (node (lf 57728186064937) (lf 16643981336) (lf 945859282820808764) (lf 57728186064937)) (node (lf 16040714383) (lf 9150449851752004452406) (lf 16040714383) (lf 16040714383)) (node (lf 2040037) (lf 122609103093808) (lf 2040037) (lf 2040037))) (node (node (lf 1204243) (lf 954855490918711336) (lf 7453367392674450538516) (lf 1204243)) (node (lf 837769598262853778) (lf 113260167282716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951430) (lf 122604673695752) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105591) (lf 107759119622212) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 1008923975214694486) (lf 990902974870536228) (lf 14698127515)) (node (lf 136902151184553) (lf 9150404808059149271080) (lf 136902151184553) (lf 136902151184553)) (node (lf 778319) (lf 105012756545548) (lf 778319) (lf 778319)) (node (lf 3473693) (lf 6936642379230459625480) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 76969035464716) (lf 2483134469)) (node (lf 352291) (lf 8265069165716397735952) (lf 8707709977384637136946) (lf 352291)) (node (lf 98531217821735768159698950) (lf 1008901980485484590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194661) (lf 860288695038050342) (lf 7584194661) (lf 7584194661))) (node (node (lf 1946296333) (lf 1008913528579162128) (lf 1062926485121990668) (lf 1946296333)) (node (lf 102816082649227) (lf 131948911951896) (lf 1062957271447568452) (lf 102816082649227)) (node (lf 63228026200147) (lf 8043744292016778559552) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577650871) (lf 1004411580500721714) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 91262686642212) (lf 7748434236364146507923)) (node (lf 11363464596172608667668) (lf 7822239228152575868956) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1549291054145634328) (lf 945860934235734024) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8658034785) (lf 122608834904134) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127537679366701088780) (lf 79168327057424) (lf 828753597881057318) (lf 85837127537679366701088780)) (node (lf 138001394393259) (lf 8855401018067335692328) (lf 138001394393259) (lf 138001394393259)) (node (lf 843811) (lf 801722101760671764) (lf 843811) (lf 843811)) (node (lf 3211559) (lf 6936723444023752441864) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 765688909446594572) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 837755296490422296) (lf 990889781536456754) (lf 88859811120682653817520134)) (node (lf 7181393995) (lf 9150593962542034059310) (lf 7181393995) (lf 7181393995)) (node (lf 16040911023) (lf 91266445205542) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723143) (lf 107215269134360) (lf 828743699055116308) (lf 5301723143)) (node (lf 91277957943849737030778894) (lf 1116998268757737496) (lf 1062970465587101788) (lf 91277957943849737030778894)) (node (lf 8929188018558074372242) (lf 8855401042256591503444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315739) (lf 891817741928415288) (lf 16846315739) (lf 16846315739))) (node (node (lf 116558702747794) (lf 123158389325876) (lf 111055640854564) (lf 116558702747794)) (node (lf 100617327796375) (lf 8043735265026314502172) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 105012755988492) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195139) (lf 1004423677276291154) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730837) (lf 8264843985735028801552) (lf 882798992432857130) (lf 121508719730837)) (node (lf 1423171021246464028) (lf 12885426228) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1990851) (lf 945860935041040404) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 990866690986606600) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79790579942186610048679940) (lf 3342697) (lf 6936804511016068513804) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 963862685005709336) (lf 8707809059874974351416) (lf 26940786663461)) (node (lf 7315628101) (lf 1116998268757737524) (lf 7315628101) (lf 7315628101)) (node (lf 7986896947) (lf 1004418177033715754) (lf 7986896947) (lf 7986896947))) (node (node (lf 18143082815497) (lf 107212853116956) (lf 6936804515414115024916) (lf 18143082815497)) (node (lf 35737416572945) (lf 1117015860944044056) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510330785941) (lf 14966128703) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248788669) (lf 1004418178241675324) (lf 17248788669) (lf 17248788669))) (node (node (lf 1677910037) (lf 1116999922857476160) (lf 891813885987192868) (lf 1677910037)) (node (lf 31339772715033) (lf 117659019165736) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820701) (lf 882810539720867852) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 6124949611188743929864) (lf 3440913) (lf 3440913))) (node (node (lf 1564833) (lf 117657408552976) (lf 882808885621522480) (lf 1564833)) (node (lf 35738222010417) (lf 123157785346106) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274567) (lf 12818186276) (lf 7047274567) (lf 7047274567)) (node (lf 3277117) (lf 828737105206640648) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 1062924286098735112) (lf 1204363)) (node (lf 4362346513) (lf 7084387473004291375120) (lf 1062960569982206000) (lf 4362346513)) (node (lf 1663171) (lf 136353804124246) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 120952655151140) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3408255) (lf 7748524300655548481548) (lf 10403029131)) (node (lf 101166412513416) (lf 963865983540641816) (lf 7453376426261984362564) (lf 101166412513416)) (node (lf 1974479) (lf 7822284280641524072506) (lf 1974479) (lf 1974479)) (node (lf 136355684057300) (lf 122610311200816) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 5570256915) (lf 13087653934) (lf 8707745989688981749780) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 131951865233436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 860288693024784392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 1062972120760156228) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 1117010366271782998) (lf 120953259130916) (lf 14698111115)) (node (lf 136351858475176) (lf 8265006128515753967656) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827023) (lf 1062954524816015372) (lf 1827023) (lf 1827023)) (node (lf 3408159) (lf 666607518621007880) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3178841) (lf 891789696731217932) (lf 4630814725)) (node (lf 1466531) (lf 8855391997673941401616) (lf 8117450195821876772914) (lf 1466531)) (node (lf 14430036103) (lf 7084387489496965791790) (lf 14430036103) (lf 14430036103)) (node (lf 131957302051044) (lf 882810541465698342) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 702640716170477700) (lf 107212852920344) (lf 846758097832935444) (lf 702640716170477700)) (node (lf 1053944579064422562) (lf 963870381587218456) (lf 8707773038774536716358) (lf 1053944579064422562)) (node (lf 102157552558725185994768402) (lf 8265123235300205346880) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121032761) (lf 990896933328093234) (lf 8121032761) (lf 8121032761))) (node (node (lf 46731190542357) (lf 15033983072) (lf 909818389160312868) (lf 46731190542357)) (node (lf 65424633258023) (lf 8855274910680699322396) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 990866691188293640) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657838145) (lf 945866985240674378) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736230924) (lf 963849490866044944) (lf 882796793409601574) (lf 85837127663781805736230924)) (node (lf 138001260044443) (lf 9150593959243499175976) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 828743701672427540) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 6789167505832317108232) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 846753699786522636) (lf 11208302727)) (node (lf 100616656707719) (lf 963856087935844376) (lf 8707709980683172020280) (lf 100616656707719)) (node (lf 129207314768011) (lf 963870381587218484) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129856946281) (lf 105014769352746) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 117658683621400) (lf 909808493555744788) (lf 11745239183)) (node (lf 131403384938639) (lf 963886874261880856) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820755) (lf 9150593983432754987092) (lf 6241820755) (lf 6241820755)) (node (lf 16846119099) (lf 1004418177973239864) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 954863187500105782) (lf 129749620228132) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8265105201110486532124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 1004393985764278284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 1062964968028889170) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939732) (lf 756683905725431824) (lf 882803388063301680) (lf 8117414157133615939732)) (node (lf 12953559197) (lf 14630469684) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 990873288258060308) (lf 1876069) (lf 1876069)) (node (lf 3309875) (lf 7231925392399170682888) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740061028098951421958) (lf 3285391) (lf 7748461250260765179916) (lf 9740061028098951421958)) (node (lf 31339370061863) (lf 1116985074618007576) (lf 7305793462074738245692) (lf 31339370061863)) (node (lf 1495245658788495372) (lf 963886874261880884) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 2023667) (lf 122607492284464) (lf 2023667) (lf 2023667))) (node (node (lf 10035172900632860393480) (lf 954870333855924252) (lf 7748461254658811691028) (lf 10035172900632860393480)) (node (lf 11215908654132681310224) (lf 7084306414808068325404) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832804037) (lf 860268901815189512) (lf 14832804037) (lf 14832804037)) (node (lf 15906611389) (lf 891820491177246788) (lf 15906611389) (lf 15906611389))) (node (node (lf 3825410069) (lf 963883583041880142) (lf 1062950674377408548) (lf 3825410069)) (node (lf 35737953542169) (lf 136350717116456) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890977949) (lf 891789698409218060) (lf 123709890977949) (lf 123709890977949)) (node (lf 3391763) (lf 6936606350433440595976) (lf 3391763) (lf 3391763))) (node (node (lf 1564827) (lf 136349106503696) (lf 990895278289027120) (lf 1564827)) (node (lf 96718788228421268288176160) (lf 116561118134336) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911015) (lf 122607492284452) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 8117414143935113560072) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p34774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f49d145db8bb6325a9c6c22727194c7e2ce931ea68f08fc9a3532587e24c92982c04b26091e2e447878a85cb09ac13885ff05c94fde3e5844ca7eb04ac0ad53f385c2039c06f80908f3f1e7c0f753f1807a109a3f6c88f0fd94fbe031820ca7db193c33853eb844e10329f4c5ef08554f9e31d863d0bb9067e0cf815ca7cb017c035844ca7c71ccc16f820ca7c301ac3028442a7bf039c0718028884f104c21353dd8b0a16a28ffd0e323fe06b483344d78842135a9edc3f301be4c5a9ecc215079e06240dc53d7842e218c0dc879b900a1e6a9eac9db05fa2df29e9c18f0d9a12d42a353d18daa0f0a9e7c5310a5a148c57553cd8c9619242ee488d911e22325c9d3cd172629c41ba8a6c97270e341bd8b92a79b0e3c1bc838b15752e5e02f8043012121a6209803d029621a421344d78d1e135a561cb9715854f2e2ce86b3087a147226bc13509ad4f26226848d08854f1e20f862f0bb9325e2e6801d04e10f161f783c49747186c04a85bd056621b43e4c7f90f912e5e5d1838906e62e5a5d1cba306ee325a561cac314fe0dc456b53c5825613629e1c015003a02429e0d3b927794efe00c8090a77b017c13853bb8b36167426953b98c0617fc399431184720c429dbc2f518914ed6210812b09ad4ece36a83c4a6971d0c9a553b18842135a9d7c5f700a64eb6308807d275721d43b5c8550ed54ea606882d4878f0fbc1e353a787de1b541e353a5832a07829d1c62f015a0b0a173c3f305cd4e861f68227080d4e7e2f18610a73b08dc04a82aea7370b8c9ccc6570ca6177284bc50b0a7131de11b809505691d4622684930885103e3a8840e98c7318c63b909708da42d263bcc6318ee11ac84d50a98bc6109a63bc47118c742b4854847721252ae686b817d1f950dbe1b78ab918ee316c1c68c6298ef0dcc1bd8c7695730dbc55c8aa706ea2aaa9cbc71f0e2a1b1a9cacfbd1fb60a0c80f52b588e611bc95a5393846e026c15a480f90aa203a97ac78302951e1642a878490d320443c3c7f90f0d1f2e30292f48f8705140dc42678e4a1c8413382e88ef30fb43a8822f08151a963a3870082cb088439d85910c8a0fac06883a310ae217444e88850f3a1f2c44d877911064e3c16a8103020a199c33482a90bf2014404a802d0c36178415a87c70f862154445875f10d21ee400585bd04ae059435281ef0e26061436483c6a7231d44117840ca71f19141f582f501a20b4a9c6c3df27171d1c20653898b221cec2d253878f7e1ea29c2d3670e821cca9c1c41d0b3e1674221538185d2029c0758464a6ff026c15947d9912a1f629bec2ef05f2281a9bdc6910bb94de609a84da868b0fa41a2535187ca4d429bbc41d00ca03ac221537586964bd29b9c0a308c54dc62ce816f00520644106536f8ff64db644e87caa6d716442d281b726d321643c9c8990f254d9e36886cf0bb90326313865a818b031400780c884df08ec13753658146119297ac23b25e94d8e1f6874d0726103a9b0c62b08ca118401086d70bb94d7e1f6840ea6bb07ac081535b8da6160c3805359831615229abc64505de19a29aac0a308cd133636b84cd0ab94d4e2c8822326a21694400885f90c2217a9a8c22308014d3e366818f07594d361f786dd2697192439953498b32161c2d453478d1e04d418d534581be08ac08a41e58cfe1774354869e83c7078c0f881e4a687179412353418bf6016421a533f84f64cf6122933b80f64ce63d58767912e1d9a99bc04702a54cd608780c0a667011c0e98152a6631b54399532f83b2031a996c29304894cae3aa8806a6530a341225327846600dc124487b911621ea992c6b702e60d8a991c1d502a94c8634686df06394c7e35b81730a354c760a687838f5e21fc3c1531b83de212444c879ea63307d40f982e70e4e0d9298bc64f05cd0576369855c82af05740088156a617107c9855313a612054a985c62f015a1192984c127024a08323dad30b0f69207e07a80d100e6034c07780cb103e4c4c984531587e60b92989c02b0186028c2228a8b15024c462cf865909354bbe11f92eea61f21bc30847bda41211c490247638ec61ef240dc8551035207e0198031005a00bc0159021260a40f2409c895103d1d563aa8812a61b204c985c89510dd4c1620d93048f7f22543df483788e248223aec75d106d21c62fb84328eb31d6443847dd8eba1f7240ac75910291f6e22290628f6f1edc44b87daa61300cc0189152a60f225c3db53058be2141421542e187e60b82981c7b7112e1f02980c8950f694bfe08392fd90ba4bee442877882df05b40b8802882d705bc0b58028881b0fb420652f98da6065c2ae52f781a20bc408252f580d609c21ffc3d9044e1032044c3e507fd020e041808900510dbe97a92f7070e0dbc55d52f7a5ea325c1b68ad6a5eb0e041b5837f15854bce297852d0a422bba978c4df09d64992977c1290d0a0c6a976c1f303f60782975d2eb24ce11bc93852eb88e611e493152e9a5d249cc23d9262a5d311d4237926aa5cf08ec00e85cd04e54b960fa81fd03c1422e845908f08f24a6a845c47b08ee422a971c34b073909161198244940b0bcc17e8a04a5c3018c033820c941f0bcc17e8a0ea5bf012421552dd808e056a897c4e109d644ba96dcf7525b600b40189020a5b73dd47c780371ee53dd6017803500763dd296cc22307f9) (ReplayFast.packedGroup 6 0x515aa3dc04326fa00a29cdc223273551e60948158a8ef17042e8869ea883510424453578b4a4bf49ab547590922162a39c0d3020550d6a1a8426832706440c98082a6e302f49b854718322064c014538b84564e2aa37d2fb0f4151b64248828a8d706549d354698322053c0ef54678e2e1c7c380546184521624a3054658e8a1b543805463a0ce41842359064a8c31d142d4545f88de4832a2ec6af0e65516e22894598c8e1222a2bc6d9078a1a263448732a8ab089ca29c74f0819514632382d2a89f1844a26c7590f55512ea25847908e64812a25d20908de486aa24c62d0589511e36e83c6a88b131c2ae871f0a35510e369857d0e0151069ff8102a6af0344178810290ff217443f92fb10ae4db417d80d10c8a4d5c44c82870209059617a8164a87f1c841e3543d8c4a0afaa1dc2e105ce194c16154398e8a08bc2d454378f161ddaa1ac7b3102150ce9b68772a86315f42d4542f8d9a11442a4542d81b2122aa15c6df0ac1061e0c381b8a8530bf49cd540b8c86502aa13c2f101a2508aa12c0470181508e044941502051e5e0dd8797020550860c78548a83f017c137535da6ba06eaa0ec1970abd1c1e32184888cd7068436f855e8ccb19ac3838664a837085c2d25419842a505e39e8088a82b1dec40054138b3a131c97c541181be4c52a07c5892805503639f8088a7371cfc9cd8088a817034c244466990fe19a2a04c0a3018d4da60dd93690b49501e369855e9113200c4445405845a16a2a01c2290b51500642f8886a7ff209c3b953fd8c9e4c529f1c65926294f7632382d48f2f4bec3cb53d38eba20329e4d2fd02094f06143915c881f0fb420753a987fa4e6e400885f0b494e063e487a4a6ff47d48f4847b20b94df602d805d04194dae3af87a2a5ff4bfc9fc486b83de21aa9b0c01701214d6621c851ca6a7034c082534b81c60b829a1c64f05c54cfe09a868f063905961f78164a6530fcc9f15319883e4f225d1c23717454bde2f6937a85cb08ec17252d987e64e6a95ac23b278142a610b936a9727107c9c04ac380624cfa453c3e526a522962cc93dc9147164c9e948a188ea4ad244fc03321512276368934a91330fac9d4489797262b0a44ac2fb26f9223e30e937e9117164c9ac488583ee4c62438c41510e1220e119934290c3107c9b048558bca4ca2187c239061d0906119824088030f9420042d387d60b4a158c23705610ad611b82b4856708dc159445b882e116a427c21f25ed16962c885a4885f10542174435882a10d21a3c3e9068d095e11a825684a708d41294255846a095216ac3eb05a90d261f4834886870fa41a1434187d20d0216bc3eb05ad091e1198246848708cc12142af846e0aba124c23304910c4e11c8312900b0f9496c43fd87ca0ff21fdc3e507f50fe61f283f8898310642604431882a10c2219c415086510de20a8436897b106425e44c58832131225fc419097d15162c985448a93164c2a444898b2e12223cec8050f39200e40288028fa320143e8477d900a1df20f7c86103dd1e664308798905f218441747f990c2213a3bdc8610ef51e3e430878e80171fe400547b38ff21eca3b6c7f90ed91d7e42a875e8ee321543b8483990aa20e243fc885110520b6442882c8f9b22143e647e5911e1f9241ec88f1079048e44c8122909322644244825913220923f9c8990fe51f8e44c87e290cb22744324761913a1d82423c89d108d209e44e88268fe322743f847e9913a1fa2429c87f10a5210e43f88428fef21fc3fb4821911620823ebc88b0fad210644b88408fab225c3ea47a7912a1e9a3a9c8950ea520ce44a88328e27228c389489b914e1c4a436c89f0e2521ae452871290cf2284389486591361c4a2dec8670b791e9e43285bc8f4b21b42de47a390d616f20f7c7a503dd1e863d181ee8f3b1e9c0f7477f8f4207ba3b0c79d03dd048e3bf812280171d84005475f8ebe002a3adc75b00151d5e3ab800a8ea71d4c00553fb8096140421543ad87ce0eb22a3c5930a8d143e2ca850e890f165c243448b8b2e122a261c419098544be277912ea7d3106c9f4419f8b36067a9e8c3ef27a105762cd815c881f08bc20753bd84764ef296fc41b25bd4f1e11e93c6a7670fbc9d953c588424f129bac60526e94fe61109388a6a31cfc9a853938c3a4e4a133c0e704cd4dce20f9372a6f31a3c9bc5355883e4d529f0c5e9264d4d261149348a64308fc990534f87ce4d3a9b2c41f26c94d0620a9340899b166c266531787e64c5a97cc58325f10b8e1f982e285d30fcc174449b8b3e126a15ec23d05790b0611e82c0857f08f415f45598b361562215c41b085511a620f846888c7107c2314461883e11821b0c3f106c10d961f8836486cf0fc41b344d38842134a1e4c3ef07910f0e1f783c287830fbc1e04271847609c2136c23b04d909ce11d8272858708f41614317847e0c5a18dc23f0635136e21084da89ab108426a426b847609aa28fc59d0a3d14762ce851c8a37167428d435f87e20d7a1b1c3f106c50ffe1f783fe863f08fc18f4319847e0c6218ec23f06390b1611e82c4888710742214465883e1192233c41f08cd136621084d88a2f167428b45198b3a1462204c3ed0811102e1f6840a880f0fb420345a98b3216a22b0c59b0ac115762cd855c8ab7166c2ad455f8b36157a9ddc41d27c14e8e21093ba992f)) (q (ReplayFast.packedGroup 6 0x375c6dc85f70a16048433e84350982513e3ae88189e5b1794a2788829b9700bc029817d00fa1da442190971eb23af405a8e168483137461695190e3a07dc7998d2d1b9600bc27f85a91e5a1a4c1208e0c9e5b546427f8f2d2a3605f41f883ed2a2a1afc1ce8ed6aa2b2bcc2b38af68c270fcc1f6861318aa32f41799514aa3f0f3c9cd551d9dae142c76e551595de33ac65e8ce70302544e39f8567114d3c9e29585331485292e52389c50a52292a790d339048939d612287ab0eb239c6a8986109cdb165c06c81ee9ba30e647714d7d82fa01f2120c29307de0fc40be80b506323ad205ac1190656545204bd519040a0fbc1f8872b07e610ac006800f002200ac0258045009209ac13982750b92172c2f982c5012e11942338485094214f428e93b1016a35446c58d7d19f205f428584e315bd02d639582050a3a4ec41f783f1063e374420a80b51bc633fc6d28db11b72375c2f2805304660254090951d048902d620a93b107de0fc418f80b5012a39c468c8d050656090205ac4152762343c73a8e710a16138c05a8a388483105404a82411ce21ea469b87550a1610ba6e8cf331b96383475a8f270bca046433e84e3048a130c41c87b0812f0fbc1f8831f040a1caca8f8dd1082e025ca908f211ce23ccc7368e0d1d6a179411b861d048a14743d493b10f4e19f47934f21882e0fbc1f8831f040a1cac6828d0f1a863464119861d0bca147412293b10f523c8469b5521882e0fbc1f8831f040a1cac6f18da51b6236e42f282330c3a147412293b10f52375c790c67d0f4d39c602983ef07e20c7c7388df51bf63ae611b81190ea605f43b2807c9ce3014c1f783f1063e08cc73887550ea610d408d81190a124ec475e4e718f525394122832b0bca3b0a6e8cdd11e4239c46998e131d72105411b809500a60cac08c951d29c9547e6cb8d511afa359c6c28cf91aae358420a823906560464029809b110654763af87b0aa371c940ff84f909fe1572a8cc3f107e65406302806b04e553fe01d833102f6545272dc3f107e6118423185c9002e09ca72ac62326a9394600b80c09c9b12349854e49a86a0922722c5f7085d38fe2a593549c7717c427f92de913721ec31c47d18fa2226a71bc3ef07e6545a719c3ef07e650f26f7c1d307c130e663a82f1187130b66168dee9b57140c6aec1d502ad342e00f8158985b53cc7198c2d06560c9c6d58e3b1a16357434c81569abb075c0e98e511aba11e49828e3e9a1738dc1f883ed073930b661682751caa17946858e3f007e220c3d8880f084e137427784e109d636ac7268e5102561a0c9e2854b1c9211bc6ae8e2f83aa4b72685ce551c6e30b439783f107e60fb4a7f8e5b1c8a342c047839d1c5e539c3318c7518720bc450b4e459caa179471b8c2d04ea0fc41f6803111061eac3ac95130c2217dc2228e44a9ff53fc61682a30bde5402a7fce550bca38dc616827507e20fb426e85051b5653fc01d88830f621eac3c2875902960e7435d86110bee05f472284471a15545e05082bcaa2b052c3c18882aa271aec1ce55118bee014c21a550f82961e0c123550d8e3a1cac363550b8bee4e7aa84c67d2a0f04842605505808653de27e94f58256056271bc2a1185b30b4a798e32985b37bc1f883ed29ee0fc471b83ed18b62e1c1f994f5185938de1f883ed073238daa81c5f12a03011421554ff87de0fc408b8119062e38caa7cc683278938dea7c83ed1c6e53f6a7e837106ee2aaaa7eca6b06e62e22a7dc3f107da0e62a7ccdef29e638cc1f883ed29ef0c8c1cc8e36a9eb0bac71754f387de0fc4a78c685063153be1f883f329db017c13554a18c8a5282a11c73d043e0bf4a1154eb847a08ec17154e989a2147aa73c7490ce11a263468688a9cb00ec12054e3816e084c0dd54e18d2a1a749cc545981b25162a6fc7170e4e19c2a6ec1a10dbe1572a6dc0db01ba00a22c3c58729b31d2ca015415a82a1002a6bc6b506cd53561109472a9a708aca65c39729950ffe173943b0e320ffaa68c7f310d9533e915901f0516468a147c28f22b953362f58426a9971d349af54c9a992532c8be828b23e5532e14c8293229d53267e58ff7051a3ea2a63cbef298b0dec0b086a3068d530e295853119a94b3e0b9851ea54f1724161413398c62284953847b259d04be099812f041953062638516a97f003400b80c6a97b0fbc0ca820ca97706541e354b984b20ba2a5bc0a1296b1894160546b87ba51aaa06c223281950863669420a96706549d954b18a0a1a7aa57c6850d3d4e3e10f938f0e7a4db43fd8400a6bb084c3bd879926b94bf697e8102a8df51bc08154ad898e146a3cac18907ce084c3ca81b501e603e43bf878b03051e563ca87910f161d8407a8182a93f527c0cd8316a9570d2c15154a980a2095aa47c659291d529e170820306cd527e9a3949f0631529631682c2a94704f410881b8a9430bd4333549f8d1a1572a4ec82d10b9526e183934ea9330c1c1d6549782e61472a4ac2fb16fd096e173825b04c60e7aa49d3df05cd5246210841f0ab5523e07582e6a91b215c2d2548b8032054aa44c79d106152061c8935f0e2e1c64a405487828a06fa9b5c0510bf24daa9e4c075279152160c58546a9071d642de548184b20b9c1018364a7c7131c98f418781d64f8a09dc13b030d51fe3ac8808a8fb01249f4545787de) (ReplayFast.packedGroup 6 0x94415687a69e73091c13b82791d0134de1f783f31a6d220ea1a88829e67399c77fc2c91d113be61f783f30c4a34da777c17f02953b9e6b08f3f1b093b3e2fb860e9d7b0bd417e8a9c9d6b1a0c9d84e998a0a056274ac03f00663412747c1d3018d388e2e882c49a8700fca1a824490e300fc4384d3d90361e8a699c61d27024e4a616c6bb273d197e3b58cf8812f025c32f8c2d0bca178c7034c2d9e2a17ac711465f812e197c616477f8fda1dfa696cb6905e22dc2693c2fd05ea310a689c65d0c1d343e31193648cbf546432f8d130899197e32f950d1a1d2e1ea7e8b869a1f0fc41f6836f073a380267cc05300f9197e32f8cf91a1e01bca8c844c9a1f54641f68d271a1e34b46898e8f1dae1bec74a8eee9a4f0fb46a18d131d423b8c37d8e951df9343e6938d330522343a699d483007e104c2f682330e4a07fc1f883f3048e1ea43d887ab0eaa203c3ac84272a16137435d869f0df2172c33985d10d0609cc3d3855d009e005c02f843308ce114c6994d27aa320fb477f8f150df63ba469e8d271a263a247688e9587ee2f5a69ec5f707e20fb41498031048e1eac3ac86110d760dbc1ce8ed099f3384c67c8e071d5e0c9c68cc6fb1dd133e667c8e131bf634f47008e951b4a0ca468c4e95aa3238346898d0500a600cc71185f7040a1cac28e86f91c3a13ac21388070eaa10d42858e171cbf1a0c09584fd2761374628584349a7b0c8468cc6fb1c0533e667c83270646343c68c4d21801a00640ac4d19807e1bec37c8ecf1df213ac2138f531a42344e14e94ee9a1f09d4a77827507e20fb46e8828d0526344a67cce132a32343c7618cf904ea0a4ca778d1899f300fc12285ed0f621eac4078759084e542c26e86bb0d3e1a0c37c8ebd09ca3afa438d435048d197e4388cf92a320fc41f98d0f1a7a384c6fd8ec9007e197c1358275048a09d42fb87ab0eb2183c3318e7c8cbf00fc02f8d190526197a709c3ef07e20fcc6b1c319062e172c6a5c01904e5343e1f783f11a1d34f61f783f129e23aba687d4f11d6933e61f783f129e23b0a438c30510e23c5467c8d0f1a8534de05082c49a1f546479980531c4600fc7b683f107e63a8414582450f521ec43aa876b00f603bc07c846d1b2e3d1c0518d0f04e600340614d0f8b9217cc9b28485086533e67b683f107e64b9c11d820503fe017c13985c908ee11ec2368f631b2e3d1c02080a3021e4d5401480c10a96075409b48719eb2384ca4188711a4e3c6ca77829d04ea3a247688663064633fc1214871aa3200fc4388d4b1e7253bc14e82751dce0c8c44187ab0eb21afca854871807e520c2368d371e7e21c430d8d0f29de0a7472f8e650cc60c8c13a8cff049121c62368d3710e219cc33e8cf89a6f00fca418d3329de09d474a4cf987e20fcc67c827504d609b4a7780170b9234dc233854b08ee34f267cc03f07e20fcc6b18d37048a1ec4407842708ee11ec26e8d3d288233e26b1c03f29060fc41f9805f04e6172412287ab0eb2183c3318e9908ee11ec74e8e3f1ac521c6236803f0826520c11c85bd0f4a20543d9887104ea0912438d51907e20fcc135826d29de013c00b85c91a5a34cc232848510e1520ea8c83f107e617cc2fb827300be34b2709cf592a320fc41f98e071a0a383471494ef00be17dc13a8df704e6198c2e5860f10de520c2368e12a907104c11c8f3f1bea186ca4187a69eb308e4a8c83ef07e20fcc7ac8275052609ac1368e071c1a38a402780170b92172c2f98413058a37d430d846d1c2611942428871102a520c2de4f59aa323d6477f8e0d1e7200fca8c82450f621eac3b5880f0eb2109ca8386631d1d541e1f883f30c1e18542f98273009e14c403e4f599cb6381c714846d1c2617dc20a82391e7e37d430d8f590f4619cca41c67d1c2e0fc41f9847708f638746ab84f52883152c05184d908ce00642e482729eb300cc2fb805310361dac407843500fa14942134e5b8bee014c0188e5a9ea700c440887b30489197e23d846d048a17dc02987a90f621eac3aa876b0eb221c403e807b0c1e086406986630cbe510279fc3ef07e63b7631780ad05893a5612287ab1d2a1d64753c6630c1d396e12287a90f621eac3aa876b0eb210d403e852b0c21025e2f880969baf520c3084dbd90aa33fea26860e9593186c3d3461382fa02d2120c7530f52091a04bcc2d2a3208141f7871d07e21cac1f983ed012e112c28e824104d609b4a7d804f002e00642e485cb0be61b1c162831f112e39947538ed71a3e13e476e951d0cfa105426e8435103a20643ae86131b7a13eca838edc8c2708dc1f783f3005e04640be800b15920aac54f4241985a025c225872b2a32081428e84dd07de1c740fb83f104ea4c14120861319fe350c2fb84f909fe546c69b85a90a16046c6eb86bb0d260c6468c8d050cfa179426086110eb220d26ebccff0236142c69e85f729e6346433e84c1106a205421784851cb634cc29f8ae919ce372e2998ce28c27025c9828dcb04ea137438e81f709f213fca8d85a90c2600bc029817d00fa1d943aa88331bae3d64285811b1bc710d42d984c09baf17dc4388435090a142c72d8f531e7e5454228852715e1184e02982750e565464102851d07e20fb46f18dd70bee142c21a875510de184c35f839d1b79372e029827509ba0fbc1f886bb0d2613e418c8dcb1bc6))) (q (q (ReplayFast.packedGroup 6 0x29842288a5aa6470bf499154518b32166ca284ec98b3a166c76455079ece16642cd95071526159454855078ffe16645498a8d0d32149c54b54d182525336342831c9e6f142c2228f36a9532bc42938af2a90710341ce546394c6159c530545195c22b8c2b48a5ca89b4cc47a5544b81b25142420c537108220229e2c27b1c4d4e8e396871b0ce14cc62cd859f26e6398c6cd847b1ee14c8e39e8643043e4b3e33484009e7f1b34a68949a87f71cf41fd47ff8b3a2a3a334c6690ffd3ce601680f91e673c840404f1586720e7a787ce631c521be46ca4eff89ba138426a8d8e9df30d2c1cc4c898a563222774c59d0b36045c08d81191b1e35ac34784da89ab16742cd84d49dcf1a0c9d14ed183b6163226ac12b09a93b2621093789d7f0ce41884ea99b024eec6af4e638b36167c724c62308c138a623584791b11387636f81a1078d38362d584269c0f512ca314e03a046437c23790da9bf708ec1504def8e921b1a6f4c743266137762f186bf050a18426e2c2991d4d292e7938a4a9b83016412a47f38fe60eb26dcc8330f0136ce00384349b631b4c2ac4da58c4a18fa6cfc333035a4c741244d918c4611926c5c5c904dd35c631784669acf51341224d61875e0c726a8d31f063534de2fb8cf580a610ca62dc61b18ed30ce1a58270985f17e4a544aa78bee18424dcc3d704891fde1a5831a8fbb02ac05683c68f8b1adc96747b9807e0922189c03b074a046415a87c50f7e1f743d483130b5e09223dbc7d70f7119de00f80c68483359c12083271ae21bf46c883271ae21bec23b8d9e849f09dc12242418bd600fc04b824109fa362c33e8121049e35b419d82790ced093e12084dd0bd600fca1a824e848309046b886fd1b2213ac5ed43d7a60e1eaa120c5eb007e09243d487bf0fb209041f187b71dce13ac1eb47b7874a4e4c6c284eb09c236446c586830cf7152c9e24251807e5332120c4fd0a06362c6c8867d024211ac18983a51dcd06ae39294f30356090412887b70cf60c9c1958dc08f6f17ac01f84dd1b72316c75447af8e7e1692128c24103561c94a7987af0f6e1bf437d82508f6f1edc2f5803f1e72025a3dbc5eb007e1374a1a47af9c3a06aa33dc4dd07c717ac186c03f1c9109461288de906563b22128c25106560f8a128cddd08ee37a2127c3f107da091c13a8699073509060d5872529e6025c1f883ed1d5e35dc6e282410676385c7684241812e3cfc01d832b0232025c128830c83571c940d58241049d19de12383110fb21ea2186c30d0f52091c2d785ab06221edc129430da6021f64a8342519c6e3cca127cd7729e63abc6e2832b07e6093c6198e371cce3bfc04b424f9b8a13b437e8f0e848306ac39294f3049e354427794f31ace09046b08119065617ac01f8413012e0fbc1f883f318ba3194619830d049a091c3d487b304a10ab62368d9e8483046419584ef04810aae3b087fa8483025c1f783f107e6317463282411865093e12784eb049e13bc33d424f9c6e0ab46d88e371cc60cac5ed4241855617ac01f8413046a09341278240855b19dc37d8de91d9217ac01f832b0492104c15647a58082031a33bc67708ee19ee37e8ddc87ab04841ea46778bd600fc20986fd07c60cac12482ad855a1ea21f1c4771d7d0f5633e84c283571c94a7981ab1d523ba46e0803f0bd60cac1ea87b1101e109c2778dc0855b025c11a83ef07e20fcc62e8c6518660c3415643d5812e091c13b8e8483571c94a7981f703fe06ac6b381db064e0f521ebcd9108da1be46cf4251812e08d41f783f304a2093c3d287530c2e024c16243d587de0fb4187cbd517ae0f3c58741ab8e4a53cc4dc8dc529e63abc193809707de0fcc0d58e67074a3bfc61741ab9df23c6c01d832719ea17a412487a90f5e1eb43df87d90fee21ec0d58e671a6e185c74486390cc63c520d5c119012e0f8c1d2861b05620ad418983d507ae0c3c31c82d1059e026433b867b0e7a06ac19e886a93730fbc4dc8d051b720c9c63283a5154d34162f5803f18b70ccc72449b9937213bc6dc49b9937213bc553ce371b6126e619385eb007e025c1f783f3074a092461787af05921fdc6d983a507de2aa409f83d69127200c4494725a9e637ec6ab8aa70e4a36947018329012e0fbc1f98e371bea0e9462d4725a9e6381c6ab89b9154e380c7008dfb0e4a1c741f883ed1a0a37bc70683a5060e0f346fa8c911df2140c3804e0d9c0e37bc7068e1d87e20fb470bc699073938361f78bf49bdf011c26e84e109d6385c70e812b264534161f78aa71c0653cc6fd8d571c6e37d41d2809707e6316ea418c2e954f381c37e86fb1c3a11dc7144a6d8a96118a4dccd57137237ec5368e030642025c19d83f107da316c1fb8df694db0fbc1f684eb1c3a07641f049b99bf6025c19d8d5707e226e46d28aa718ba37ec4dc8d571b4a2a9c5368097067613f470b867d024206041888d050fbe20e4260850b157711247064aa787de0fb41908def1c0529b604b833b07e22a9a4dccdfb1aae29b44dc4a9b8ec620424dcc097067637dc0bf83f107e60fb455d8a9b05e226e2536cdfb012e0cec1b4824b07e2043c6fb8d05053e09fc0bd8a6caa0f094c2d98310a9fb1d4c3c05483859237daa20d30104a94e06008801f01854b9e00b80c29eb300447a9c01f01813d1e21393d309813cfe13b8e88855b) (ReplayFast.packedGroup 6 0x94e3b785410b46322c6b086f904a63b8419686fb1df5094e98286f91e2600fc9878f570bca1384213880726021bec37c8edb0e46080477d83271d82534497783c706720d2c31280a10582094c7294d618ede1404a618d949917168c2a085e50ede14042cd8dd51bb639546458da91e1200fc272842710221ecc77a86fb1ac209f41224ef5865a1bec77a4c8b8b3639542b1930f19163c32129c27d058e094aa94c12903a64b729d6c28d0526345a6d4c5011baa376c29f85410bca1dbc2cc859f275a01bc087844909621974a94953b04ea0a346d4553b89be150423593311e06183c285886f1b671ffc3aa8db2aa531794a9d846b2662390c78195290c1d4eb62a085990b3a166c2cf844d27760a8ca9d8bb308d62eec2938529275954ee146827d1c614eb62f293311d1a34ac721828d006201449d64f0f8eda20722d1c76f0a82168c78786bb0bca4c149988e8d051a184443b87b304853c3e2d186bb0ede14042a0859b1e1e3954a9d8275051a09f41498da91c6154ee01f85e5048e1eac3ac861129121be42358edaaa6b16642ce8c89aa6a322455a55358a4e14cc5584c8b9eae11ac7a045a38b4615042f2876f261e17b4280859b17ca37546ed8e551916104c01f82470f521ec4407842709ba1be434f86732a6a11ac2728f40aa6b17941198edb1e8a115e22b87a69917166c72a930f0b3216747848f0d0df23c4c29f8c8b0a4e321a987c4fd09a9376e7878d7a9bab4c143b745a38ede14042a0828d04fa0a4c2d18e3104ea36a668b8c7b821e2e5a3b7c5010a8235546d4876f18f637b26e7c34b063131ee63d8dc90b3639546ea846b0df2378263dc59b1caa37542f28daf0b3a51f471d84f91bc2376c29f844b088a340c6e7829300a6142c21a8ae90eaa372c98744578b36167c22b845318f554ce2cd859f014611a23b7c5011aaa54cc6e48e3b1bc2337c3b755338b36167c9b9846d1ba954a6285886f0eaa4d0297fc22125fd530e787951b1af52b2611b85e1159151fe18d83c8a7f73d4429f8f608edf11c46ea45a39e1e4c146bd45018b46398c3b785011b5136d627a8ee68a0336d43b785a30a0211f471045018a0211ec7054e61a8fe4e7a6dace2b0edf168c2a094c31cc236d46f68c770ede52a47b04c778b3a167c2fc85f72a511dbe3b785e50466166c2cf8c770c2e11823b7c095006e17942cd859f0ede1ea4122932d04ea09f46a78e5d00862e5c07780b9034a118c75dc01f02a531de20c87bf0f4e31dc33e83a329a23b326dacebb27f636d2a97c34b04d52b0e0288ac2a7f7168c75d859b0b3e11842e0847d08f63a7c9fd8e8c8a031404a914e618b463d2c75d8e60a987398c2d14ebb8b46398c058872d0e3619c42a0820b051a16642ce81f90b3e12c408a808f1b372dec5bb852914d1168e2a08ebb298654d42f280370df254eca9b953d2a5e3d44a9985a31b3554ce2cc859b2a6554be23a952eaa7b1ec440784dd0a02109c78484751e3d54ee75d86f91d2e11d475255398252054aa9bc03710a9336666c8ae6aa6b54d47158ebb298654dc2378e14aa6f546c705553588ea3852a99c1d70b1954c602193bf02b154be37e850308f6168c784552d8bf201441438254a65b1794996552b8bca0912a94cf3d27763972a93c625058554962fc85f71be737cc9dd8e10a9873aec6ea94c32a4313fc37e85a2a98711bc6e44daf8b3a167c2fc85f71b5e4eec6e754898b3a167c2fc85f71c964eec792544da91212229e2c82f09114cc62ce859f0bf217dc7b8ce4327763c0a7b3c28d1d193d769dd844c99cf12b431f4ccf8b3a166c2cf8ce708a2333a78cc04b27d13b6e2ce859f0bf217dc768ce5327763cc275dced1260a3aec76384731d773aec7a24ed19bc211cc6ea4ec788de3c4a75dc4791e11389e094831c9bcf0a3474b4d9b88de3c7a6b0cef5064e392c76d8ebb1a8f0d2c97747b98bd61ee267bc6851ac1337e2cd859f26e51ffe3aa8833098212fc2d98451085d15063ff8f670a823c6437c93311ee11ffe2a08f1908d651322a0c5410ffe1414a934cd9998e16642ce8cd90a52337a663c5990b3a261629994c28b4738ec2cc81f90402166c9828ed08a83150478c85a3260a379a2d1c5411e3254943ff45419dce3d7427085a30a8200fc71345a38bd6389a219c0590bf610ca2a0c4270a8216647738f5d0b36336c2d18d9b1ecd168e29f944c8a83201c3ff871b0b3a1ca4294853319b21b1c1b487ff0a5216742998cd90b36334c4c2859f198e08744198ee71eba106467b858f18fe4f1426095210cfa3b1c6a38de702ee04f45aa952907961bf41ef8f67195a15042d182ab07f954a60fc820103be366e37c8d9a9a8f167497781291a8d4f167738f5d0b3a045c08d81211bce3b1c9778d4782b20d2c1ca80431cb22ea49e28d46aa4f379ca92c44b02fa351a3adc75d0eb5372e2cc859d0b3614ac6e5406180c24e0aa8ec4f91dcd546e2f793faaa0f13ec26a54a98b3a166c2cf846308c2007c2e884da9e97166c2cf80ad0c5e11a279bc5990b363cdc22894a89e6f16642cf951a8fff541c3ff951d1ee23d2c9988f1909e63cdc7ae4f4baa3a541c6cdcf7126623c64a918f4b08ea38ec6cd55238b36167c2318461001e17042155331a66211b47a5552181aa035c3a9551d8df2541aa8dcadb0a4e2b72530c59b0b3e)) (q (ReplayFast.packedGroup 6 0x16742cf8e93277638c222cc20700c23bec149876f09aa094c2ce859f08b24eec25dd30508991166396871b0ce20a8c72e8663175d081e3d280611df60a4c10394ff1c72184ca9284190062179411983110b3216742cd859f02fa02d4a878af306661a143ec93bb1c620a8c79c8a7914e629ec53b8ea90a4e12ec308886f0f4e185c22c8aee8fb31f640308efb00620a4c2f28e471d2652241a58f390b920c64754953307460ebc7928e6f10aa31de9c393928c27018477d8031052616742cd842126f22bcc773930f09ba184c3b74aefaa66392a573c59d0b3e3dc2272c12902b513562808ea90ede16642ce859b0b3e137426a952515ce4eec6ea8f0309ca38d47984ae78ede137426a95250a023aa42cc859b1106390c2728e351ca5220e26e88398be24b7a103c11b0232081ca92868f15e51f662ce859f2a7d1e9626e84e315dd01862248e930892112c7818e1100c217243d28ea92a663c943ec825308da3cf23ecc4491c22112c781803f0bca13bc21388110f6621523d2c03f0bca1404a9b84ef2869115e1d782e4840f16742cd81170236136ca92406180c238441038af3107238e40308e4708ae1f64196876f1de6220c37e86fb1e063cc423b8f3c88af081c579883900c21e9478184570ede220e38d87290be2141436394ae8f4b081c57988391c720a442f28061007e091c3d587590f4a3aa4237847b1e4a398c79e47a5840e2bcc41c8e390522179418885b78b32167c0878d13096116d602080a12669115e1038af31d92549441c8e3900760a442f282470f621e1408d84e31ddd081e0308e4700be0c44396820b040e1ca411c83050b6a38e41b1827104e609d470893150bca0c8c7a58f25082e16dc08c803b048e1ea43d887850f4a549433e84568f4b3b9c26e8eee8b6f38442f28275060a08e418885010ede3aa498780a12a4a19f42db81d30f4916de0508f4b1e4a105c3918201078a090c3d487a70c2e0b0a2dac0611c2216d419585e508963c0c2778883051a3a4a2dace47053a14043b78c7b1d510c462f985f90bee16d477d80611c8e2b9c280876f1d520c4457985b71c720a7463d43118be617e42fb85b51df601845738d610ede0c4441c8e391d6e0cb428285031de64cc476d86fb08ee31da41cc06110712b9e2fc85f70b6a3bec18885f31c8e35843ecc32b06622bcc3ec8e388b6b16d41498d608b6b0c442fb85f90b6a2bcc573832b1ac12b9e2f985f90bee2b9c72385b515e60c44280876f1d5235841938e8e95cf17e42fb85b515e60c442ce859f2776358419583270ede094c7798c770dfa3b6c9828477266116de18883231ac116d666c806f0bee17e42f9871b0b321674394859b0b3e16d471c86c703021afc57386850b6e4eec22684ff2a2a3b6a2dbc2070e52391c1b2938300320c6a2dacebf06221a142da83331ac116d62fc85f71d92549475f811b02fa00bc2da85b70be616742cf948927764e0ca618ed91c7a013c00c87651d521d4c18e8095075e38b2a44c72d0416391c779834b06360c6400c83af262a09ca76cc5f90bee3b24a92811b02fa00bc2da85b70be616742cf93bb2706530c71e804f00321d943a9831d075e38b404d8cdf29113afe2fb85f90b5614043b78ea91ac204a402380311d7e1ec41224ebf99b216d4407889f1d324cc2579c59d0b3e2bca75bc3110bee17e4280876f1d523584191832d1d6e54a47794daf8526091a577cee72a4920e672387d9853a017c619431199b22bbc2fb85f90b5616cc2f9859d0b360c44a92842126f24c3c77384f90d0636bc99884db007a045c00c842710d24e0c403817d1c8e34c475b87d91d7d0c4666c8aef0bee17e42d985f30b32167476c953d06221dbc2828c830fbf14a463f4311aa6a2f942cc811b02fa3bec2238e471dea0ce41a58eb706221f7c41c84c10a521a64641553d9db23364aa08d610bf217dc77d8cd90b5600c414982470f621e143b5807d000e54f2aa0caef0bee17e42d985f3088e391c77a829d00be30cc19c8eb71ac2048418887df0f0a54f66ea953b8076052a75fcebf1de93b6666c85ab0b664cc4a9d8ed90a0636bc08d803d10d2109c4038833098214aca9e553f9de64eec71e553d8d322f9276cd53b266212cc2fb85f90a0e04e476c553ba66233642fb85f92a763b6628082531d523b6463b553b8b5616cc2cc811b007a21a42138807106613042948c829c6b07542c64cd98bee17e426e8ee719b25494270933099b313742fb85f91dce549427184df0a023b6c71d8ea895df17dc2fc8aef0a023aa471a952519b2137c2708edb1c764cc266cc5f90bee38e45778d6105221dbc35f87290e361b1c2d588832662141466c4883807e220a71acaef261e1dba577c5f90bee38e435f87290e361b1c2ce859b0b3e05fc4768aef02360464a92937915e73adc9dd8e3495df17dc2fc8e3902fe1ca438d86c70d7e166457b859d15de14842cd8af30b5621a499885672a423b6aa92c59d0b3e393c9dd8f2aa9874e0c027807c9df716742cf8d312776343276cc59b0b3e11b49b994889d1f011c2ce859f27764e0c71e80171d1d38e62ce859f1db24eec71c4ea98b3a167c7544ef5853a4ef2770c4ad018936a613e82931a1935862ce859f2a49322e11b82c9111d094e3b785010b36094c6ad8e55260a1be470a8e0b08d638822d1c0a10581) (q (ReplayFast.packedGroup 6 0x2bde942847125012bbe5778af718da04f45664af7828a04fc5554aef94b22cb40a08b4295d74bcc57b92f30a4a33aa19ac30706692b9e31780ad0b06119a56cc6510bb9297e17a80d125fa4fe2453c73f114d1f66069864309151e96055855308cd1af605082c28c1b159c9fc458f96ea01d44fa453989c61e92229c18b0377085c0dd417985fa27ea02bc7550f4e114c69b405580aa54740bc80572a423d5a02bc17900c2015c02a83110a1616740fc82012a424c143b781dd0a72112c6a0817d14bd14e66ca8035016e14e42258d408a73014c0be84351e1e01e222cc17d15d505e6030805700aa16642ce81f90402166c2b181790a164c140ee84570aea15bc67144578b3216742cd8b5d0ace2d7a0bcc56300ae0154a8e81f90402363c280813903ba06bc2cc859b08962b9c69d405780aa112c02a80612a3a38ec982876f02f234ec017817d00ae115c66f8f411e6e1aec70d8aef0bca4eba22bc76f0b3216742cd844b08ae34ea0bcc5f12a3a38ec98280570ede01242158cdf0a16112c2cc859d0b3605e469a845782fa2ba42b38aea82f316742cd853f15d2372c34c8cce80af1dbc66f859d0b36167c7ab8f450a16112c6a0817d15d2114456c405582f201543b7930f0a021f642f1806100ae35ac6c78d5b1dfe19f4090850b007e3d1a0bcc0550ede14043ec84d525de0d2c02b85e30622356c6b78eff007e0a4435f8e61084d015e030842d00aa094c226810f0e5a1c6c2cc859f0ce212c202ac60d198e158c3ec845900c2178c01e8427101a210c0bc85390a6e20443c38311100e1d5421a800710d21afc35d805500ae36d467284d50b3a163c2cd84571dbe33cc35e8ae888af115c37e8a60998f18346da817919ca1f6422c80610bc600f421388090eb2135418885990a162bbc9cf86bf0a4e3b7c14e8a7a8c1b05e43ec845900c2178c01e842710121d6409c85990b3a1834686850715be2b8c2858527198d34362ce859b18f71a0c26d460d82f21f6422c80610bc600f421388090eb220443c381390b3a045c0138869029206943068c7b1d92141c56f94510a163d5a63dcc7b1d820cac7104c7b94c2178c37d8c7b08ee38aa63dc31106560a347538ecc8c1b04e42ce859b1d3e37e4a28832b0a0e4de473f417989aa33943ec84590bc600f421388090eb216742cd81791b6a1a0c26d801102fe31ec306810f2952381a63dc05f0bc60c440488275273e183c299852b1a1918363ec84590b3a178c01e842710121d64188859918f61834299852b095a33a263dcce5021e1f6422c81791b6a178c01e842710221ecc3318c7b2a6e52a47148e2082f31f6422c80610bc600f421388090eb205e4295850b198f2bbca854179998e05fc26a8ce500be1f6422c80610bc600f421388090eb2203442188110f66201c3aa83110b3216742cd859f085e05e467185351a1a33a430784ad04ea0244228800f0082118c6c48e152a6e3a5a686c71b0b3216740fc860b176a0a740478e8326be3c9c17e8cb882f3178c01e842710121d640bc88070eaa0c44217843500aa001c299860d0c861cec2d28857104e122432e88331a1a043c22884bf08de363a686c5990b3e12c2669c2fb0209331e3ec845900c2178c01e842710121d644068843027216742cd85630a0e331ca858d0d0a6a159c6694d0d80c2142c5774ce580c210b42264cd98d0a1fda3ecc061085a1134672859d0b36344c7868db50d06136c705811700223c4c22c85e500761f6468687d90bca135402f845902fe3b5414e8091021e3a346bd828d035e3362689cce508b2018426a859d0a16382c3ec8d1302fe3b5414e8f671719344e2f2811b007634367b3950e99cb0184396871b0b3a166c280876f04a635ec9878f1f1e1a142c68685031e26337c784853f1d1a19c43318ce49a1b3c7c396871b0b32167474686710cc633a4576852f19ad336601d931d048d31ee6ed8da295df386c1468e9a94c329846ff83331d55298619583291c091af60a490970d7a062c10b8761291913565778e4b14c2390c26a8db518f52bce000842689ab393c030850b09aa13745308e430bc62bbc725831108da39746d98807084e00f412944d594c2390c5778e4b09aa357c5798c7b88d6394a26aca611c862bbc26a4af394c2390c2f18061085a113418885990b36167c08784b10b1a19740d281d50ede116401e8427102220243c387590c1a331c6da81490236393a530ca611abe2bcc71d8e5295e729846af8aef1c962bcca3e84711cb92bce5778e4b0896141468680610b3a166c3b7817d09f2393c285853f15d129865778e4b03f2080405885010272548472981dd089606bc686817d14c12bbe5778af309fe548a579ce631cba337c6af847b1c852bbe66f8d5f0a02394c5778e4319be11e46af4aef8272394c2cc81f90402166c66f8d5f03ba06bc2258d0d15cf05f4a3144578e3607e402f829d069630cc1cd85cb063210341a587310416115a3ecc32b06620ccc2258e431dda3b54759829d0d0a1cb4105805f069609ac18c83af26291166271845909ba1e9677384ef1e191166a9084588c27206c3d8445989ba3b9c27684e31ead0186030845889ab11bc72544598b3a167c6f94207806217946e287d910ed01863d286132a4a10640308efb0062081c3b784d508b21414573889f10221f663d9932c8f4b) (ReplayFast.packedGroup 6 0x4c0440d886f268214ac9cf5551a5f23bfcaa7c2a32a9b0964aa5c697073955264d982f51501551e5e182f513d9551654482f31501550e60482f317a155068bf866322f90a5614a8e28aa7f4e1c77f84ab0a66301417c8b7aaa6754cc865553d805e3eb2a9ac3b5015250eaa99c17d1f6554a6a288c2aaa4b2a0c2998be0aa2b26cc17d8a68aa1f29a417c8a88a9ff1cbc396831b06320ec4096820ca9fb024c23254f983ae055aa74c5331799531e2998c04a9870284170549795120bf44d9549587b60c72a46d49513fd5226a4482f305f22da2a44cb7105de2f1aa31c24b04b2531aa2dc52b183951466138533152950d609e81bea85f1cbc39681d3262550a60be8a82a56b4cb45f286592569509e4f582fd17ad4fc64fa82fd17fd460e8c193af840604529cac533184d4e4e9d5807aa71f08ac9af538798120be45bf53798cb212c29b7cc0926970bf44ff533596f614cc5345331870227fa996c9ff263b0bd45e852b5879627fc54b8bf1181e05842cb83df07b62c8495a8bfaa61f2f0417a89ea9ea7074c7a98152a5fb03e481a52f9a5f20bd417989f0a5f32f1c17e89e8a5e70bec30589fea56b04f43ca518181c2045276ac2992729043608691811da94a460b9825906c94a065eb83871511465e0a08b18a317123c98551818be246048c6518785f627228c0c5c1230244fa8c1c5c10b7e1cbc793811516ba037c32d51819e0611b48cc513f88f6411284bc533163940f681e918b08e2462281ec46d08ee465a77fceff13e20be44ed503b8a6627ea77fc2fb05fa2dc276ac10d23450fde06f82e0821b043476a83f69dbf3b7c77f838106fe2be277fcbe5071a2ada76fccc518ea0e1c56a4ed58cc61c6420485c1180e17c477d917322ea40ec1508ed517c63b7c16d82c1015a028477f503b8e3210246038efb22e62df414191391d923b5476f8be29df72f8c1bf8a949d7f0bc45e743f78e3204342048727230e45fc1fb86c70d7e30223eec2db0cb510966048be506fe2a5a086c4251d7e198c2e08efb0be21a5c76082a3021a1f747b8ceff231211d481e4eff88f611b48204edf8e421c641e394bb03e22c7c20683d3180d0436390872d00823b7c05082c10186031c16e810d27160654a5e839d069a0f1277dc5c10e3217c476a918108f611b481d8f0323053afe21285c10be2463c75f8ec105461f748cd8f7100823bea777c0a101853b062e185c10b7e1c84760834b063600640cc827305b60f1a75fc5f1231e09d439087191d7e45141518eff23361c0434e8eef1ee311bc8234eef9dde357440390cb09de39fa75fc5f1231e461c2e185c10e421c6475f914b1b9e45c41d28bd50e021a7419490cb1aba411c237919b091e1194230800f003e160c0a94ed597c63b545fc4f6788960a8a7a3d4fd02993cde250865a9e4f07c40fe81149df7170c2e087210e5a3b7c05082c1018e030c16e819502223bea77fc5c10b7e123c64b865b2696119277dc3c5297a0d34779c12d06353b7e1e394bb033a031a212c4250cc62df414182991dbe17c42e0871917c63b545fc8efb1de53b561e883cd1daa2c7a779d13d08da1f7489f4edf8b8216fc89d8fab283e19642f8918108f611b481d936523051096212918705060a6476f9144884b461c2e087210e321c0434e85f116ea2dac8c784251de6451477f8b6f1e4e1f748cd846f208e028479b8fb31e73043c02080c28fbb1c8424787dd08c93cde02880a105820b1c32c952d16e64c2c3dd919b0ed6114403d8b7901de160c0624f27a28a452c1e382c903fa0b845b44eff87a20f3477f4ef3a30e170c2e087211d92452c7798d3316de0e948b84f0d844a076a781c48f26c93bfe5b893eb15f53b7e34b8ede9df7170c2e087211d923bce76083c7069604c418d4eef8b821efc9808c8b2296028416082c7198e112402c91929dcf0b1c16d888f22953b262e085bf1d913b7e2e085bf1f66017ca0f8c3305b63b048b8914b074a2fe43058bfa9db7089408a4ed985ee301a76ad3eb180d3b3617a860e9d930b6c137801705813b0639083c3078a0b6c05482c09d7f0b6c15f4d338b8616fc1a58c3300320c7a189c3290625096e20b8d3281cf039c12d4eb78c4e119a6d9c6af1b65333e10f8cce848353cc1204eab85163ce26cfc0371b3d37162f08dc4816b00ec05a4ea9843e509a753d4ef25692e4e1f98b929d1f38b44554aeba79e2baa52fc22114bd114e2b484529b5f17946d74e83806e091273fc5e327e137a61f78de89bbb17e46ee4e6d87d639b2730c2fd271d397606c945a9cb3063ca174e4f844250a2725c74f26bd14e626e85389c8f00c49964c2f850e30ba721c6af29d138f63a288a4913f104c44f488f846e223a402c73f100938e627e94f89c63166c97c44d589aa3962716c2ed122138a6a648289052e3ec2702c0951bff186c1594df389de109a6eac54b08cd372ea1d82bc9b6717642eb816f005210fc28e4d6f8d6e525a6b0c6a30689357e050809d2629344e2d2949d0915343600f80110222073c0604cf3832e1572675c1fb03e60772234c62708d13396032820c853701bca64828f852a0a6c1474ccf85e20fe49b78898998f17e412a4241848235da5aec59f01c20832470c23b083a18149b348df91be23842ee49a9842a087c10d89ae933f267c29489a895ef2bdc23b846d2521))))) (q (q (q (ReplayFast.packedGroup 6 0x1e263c48b7d16e21cf4a4483690162069c2e287210e321e3457d821507a60ff440087990e021a742b1948716e91e3606f8263844a02ec05e826307311e262098b7c84c71cbc396816b297a0834a1d819104c600a20d3c0b913da556c1458277051a0a243b886591db2170c38c872713fa30342cb80d30f121024207935f184e07cc1138a95163e2f8c09e81a717de0f6c1b18e2722051e264f6955b051609dc1449553163e2f8c76c89fd0ee219646068789184e1e342cb8a952abe30ac1cf852b183a14c4a1c931f09ea3052aafc13d07960e4c5f781610f2a0f6c5fc478981a6165c3c4478d81a6165c9c88c270f132a5409e81a717de0e4c7a941a784260fa40b081830f121e343c587e90ec24bec42d834701fe1c140d385a4a30f14bc60a869b1ea53bfe2988c1493db556c76c955313da103c8c349ed85f627ac77f828b04ee0a24a8a91872722557c4f68393291a14ac29889f7287227d427a931ea30f545417d89fb230e14bc34d89f4aac7158ca1c555f842204f40b081830f121fa41a0830707b627ba7f3c32b1fcd556e76c955f2ab6551c5bd555fa72255765bd955b94d21a5caa85553a71a3b62aa8c53316fd55362998b7aaa8f1bf4a1c55418e421cb438c872725e64ca28c3c2fb2a2a40eca464effa30e2bea3b8c77116fa27f41768bce9db33bfc5be8ed913f954fe6788af919db14a467640838332020a13fc29704fe450aa9ac40f096154ce0338270aa4b016466354c38146030a9e2d33f06cd466e8c7904708de466a670d14915f233842978cf0a61f2b5c661852f196946860d083c8a07b40f48cd918f08d646827d8c06b04dd3e8e7d182831f614bce033955ca297038ca6147b58bf254b43da860ea293452457a852d15c94526299853119b945160fe953505c144fe1d8831c9f6714cc5f24f538a6630aa773c7190e4e1b1a714c29b1c5102e605c869718562a542988ed58d3a3052764c4490a3939460068e509a7b14bc60a47c7982a04362978c26817302e4086441396d60be45eb429586fe2dc2086c7190e4e5504086840f26be07cc14a84490d8e14741849525070e104a14ac10d0e324e3c20782a726f21f1a086d5410e321c9c08686c7052a0a840478c1e852b54fca87410d854e0a540864c1fa5f2509ca4b825906da0dfc5f3410d96e22dac1bf950e8173043405c954c953727ec17d8b7a91230e7c3dbcd6f092f0c2412a841395260f662938a8e84ab14cc2958c1a817317042df80b90896112412a80ef09561284087808f0cb60b1c1ec8663227d0f661fa87210e5a1c648d191930bee0f647539145050601643db43d9872635bc6cd860b06132a5c614825b8a52307a12ac0b90892112c20183690b8617042ef85bf04b6196c3e3930f07b2121424e8497091e0e441cb829d29fe4ad4aa382550cc646348c89143233245bc20982350bf610cc30c83091a79095612a881b85ea1eee81d89b284b702e4225844907ea0da432082c70cb2096c13a8391072e0a7495a873504aa198c8c69191228601642fd87b72ac62a2c54280d30d461b04448846d2789095622584492346463c8c99553228a182402c82550f76206c40784350a16148c8ce8e7f151a13f4865425b8896112412d8663231a545454d869b073e52346b7852b13ee0bec5bb4a9baa62432427787d396ea0bec4fa425b84b654523e0ca9b1cfd096e8d184490e421cb438c825b1d4e4514141955284b70e4c6b7948d25e614ac5bb40b988060fd42e085bf017209d4151825b01de460c250865b1e060b1c16d82ff0fa61efc3e086632292223c8cc47c19dce466a12dc0b905460e5c1c8840306d2170c2e085df0b7e4ad43e0865b04e64c3caa38497091e003400b94ff0582030c12d8663233211d4822425ba34645c48a5919b0c1208e4184830704b51f061b480b9072e0e4495a82a304ea0fd4163865905b63b543318fb122923b2482280f91c0a0bfc3ea87c09d933ec47a990c902fa2a2c54289b30d4617c47644ed58b860e4420182a305be53fc16d8659058e09d41fa8fb322e2452c2588ed5208e03e44f589ed05fe0c1c3e987bf27393b5606281d9287102e605c87c69d931cd4226842d0d821f6441788908f8f17042df865b09421dc6aa883d985de0bec4f440b988060fd42e082c70cb21dc43e386631f62450c14080b923060fdc1ed86bc817329a45b586630806170405c89db229203e48228f530d7a43241ec813d15f51f1e8d18fb3228a3b542fc805114d21edc07780f9208e3d4ca9947718cb20b1c2e08ec92abe198c7d891490172460c781919908da556a05cc6632a2a05f48648f53208a03e401680951c0a1f1c3b880b9034a12c4ab4ce3d02ad557e16385c123463ecc14c956901de460c17f8f032abe1f4aab4d1a3053229a44ed80f9208e05f48658f53808e3d4aab3ca8105de29a2ab2c30717ed4c0e9818254aac717ec02c82f504aa14acab0c7bb10364d023dbc2550f6e0bfaaaec35104e155464ed82f516d15536aae9551011e0a8c2e085bf0942553432d555fa3361efc773513fa27e4632aaec6970741556e2f8918caab31a745ba555788ea1222aaac09f038a031aaa8ceff25f209d41639551053a525caa98663228611248c885fb00b209543dd881b268214ac292936f0d364fc2aa9d1a3228a17e4224844b2326463c02c8cc70f76) (ReplayFast.packedGroup 6 0x50d45f142af872e0aba07eca95043201bc2e085bf0e321904393865b181a0b1c06982b10892112c07e82a10d8e30aca3187ef0ef620bcaab80fe81fb034c03782750bbe190414e80fd07ae03fc74187ab0eb23b3c30785f908f646f21ebc773104e122424586191d9e0d0e44d887285630b1c54a82750bbe1c64393844908960ac412291c10f620a7412c880f0d8e2fbc615837b0a62109c93542b1807e00dc84d42078172069c44880f313fa0a9c1038659179e0bc46038397152a0abe615849d2729081e2ef80b9034e09d444880f313fa0a8c12582a706d217042df865b181a0b6c12c8bef055e0b1c1038e8301f21ea43d587bf0eb238147e28ecf1f86111423d8fc0840f02e40d3889101e6177c15382a3049617042df865b058e0964158827513fa0da460682db17de0abc43c8f7920ae391c10387ad0b62226a158c36904ea0fd41cb93f2855f034c1638641290e09143d487ad0f561efc3eb875906020abc07c901f1f8e183c04a85b105650abe1f4859720b242dc447860f0c2a12242d885f50e7220ac41682b10fda1c4c1d4834281eb05cc1b240f38e32307c2df872701e6196407a8087055e0a84207827308921b1c3db42af8cb20e5c996849d103503d62df82a705460e44139843b0be21132079cc1f04ea17042df865b058e03cc07a866301fa0a74a9a40fd8bbe03f474187a926021124225847b237e06ec95040fd8bbe413c224844b2146553c1eb81ba81eb03cc2e085bf0cb6307ca9a82c707ea09d42ef829d01ea00dc12287ad0fae0bfc224844b238202dc07dd38d14a103d62ef90b720a2112422590a521361e24a9240f38b8216fc32d82c7183e0fd413a85df054e0a8c1b48391072e0b6c079866329fa1ea43d687bf0fae471482b861b29d103ce2e085bf0cb60b1c16f824b07ea170c2ef87210e5a1c643208727290e09143d487ad0f7e1f5c17f84b1272208bc95a94ff01ea03cc07c80fb1a9235347e38fe9273a223c1d3901508ca02ac5f4932881eb0b6c12582c70e421cb438c86410e4e36847c68d9d20b241d407a80fd111e42b4232809301560abc99483a717d3057ca2681ef15162fa43f794c4a38b0b1c16d82ff1c0a03e47e24c1faa8217c497c8659058e09d42ef955f006e09143d487bf183e198c702847508f64aa498591d6983f112413a92f92abe177c01b82450f561d643d8880f292e0b1c60f91c1848a1eac3ac87b1101e1ea49808755238a470495b91cb084e14949a051c18bee1844a9295592381471696392a3238a109c2fc8531273d307ea4b82750bbe0a7460f927d24d6556c937555fa92e4be432c82c704ea17042ef955f0cc6553c84c87a90f7e18d423694e921564c2c82b555f8bbe42dc84d803f048a11243d887ab214a203c3ac955b8bee4e7caacc531084d553e1228e83007e4262a20d4410f51550697c954f054d53f61228e8300623e2aa74ce05111e0acca7e90aaa90f00c401b8f8c97fb2ff417e89f2912322449c680c4a7e72a544fe8bef18560c0410c94c502c21f543f787ab0f1e0914018803b0305460e996881b9036460a7e3cfc705b63ef28c1d4e9150126e6390871907ba1c02448c9b9180e27f41788891179d21e630d8bcf0cb2303406982a304b22fbc603821f07ca177c3208a9502c2460c3df88790c71460e2cb888f05660264a264dc1a8c212c24dcd2f91123196438c80c5281e12c23c4c03f137106ee2fd8dc0834f069c0dd87890456460c2248719271e12ac34b8890a66b0f6454b425584aa0c228c3d33516fd44fe098913e9f371f543d582448f13069c3c48a950956461c6134789834e1e2417c8f9aa4b31a6c5ff4f9b89563014544852f0d3a2ffa3c4c789034d3576a448b7c9a673e841958fe884c74964195913483cf1c8438c87008377069c2558263034e17042df81e7184e3cdc38c822b081a0f7c58f83cb01623b541ed8bf9031206ec3c98859042e170435e938f0b7e0fdcaa09555001a16941388737072630aa0f3c71904c6069c115840d079602e40f3828b051a02c417783df07b634cc5868bcd178a1cec10b857503124da2699c5c10e3208ac20683db0d7a0f7c9c785bf1aba0fdcaa08d332aaa011c713869d1f353f9e2998b209f372f84541852f17b5389e7f38f9e9abb1c64115840d271e01040639555014255049f942638172079c14481a704c6043ca6442639c4e098c37e81a7045a1c642d4426384c6301c71380b903ce0a3439087190e022f8c34e8589182a357458f814507a64442209c5251839098e71380b903ce0a2c14681a70b820be4a44865917fa098c58a93650826521c2be858518062ffc6ae8451028a043c7cd54878d3a043c5ff85772035389e0f38e27290e309a76ac5731da9521e34e8697270f30542968c2a9c4f0be4602869d0d2e2ffc29693868f1b211c72c41e7834e2df438c81e7271e1e262558b7b0d2e4e1c299950e83cf069c05c85c10b7e1c643c483f5045610343c68b7b07b61af40f380ef0bbe16fc16383f705fe55043ea95550f5600ac12241e7894a196a0dec1bd03ce06fa3c6c1a701621e245be938d15f61c64115840d07961cec10b83db16de06243c6936893db00ec122478986d22df40d3871916e2522439e87890796098c57d821507fa200442f89ed16f608b437e85a893db16943c6c5732ab1098e06f85c504c5)) (q (ReplayFast.packedGroup 6 0x4e6417e8928910b108420e8516899b069c3e384cd1f821f4e04782a6899b069c1ce82550f8e0964329865701721c9c184c17306ce4c7c11f84210d1e17720d3c7190f8e1c9c97481a7061209545494309834e0c240d3853307b10eae1c8948104b222120d3c7c710f20eac39387c70fa61c6405c948d152e30a45f494870992146c0f9820326be10341b492b5011e4d1422281a70a850eae35d80b90f8e523439387d30e321964aad84cd1526302c5f69057075627ec11580df011e10349a281a729fa304ca4384c9088a150a1d5c6a302c20fa42cb87350e42190406982190fb220ac418882d0fda1e743898d61030a0eac1828bf707b60f12266d55b01721f1ca4687270fa61c6432c9559099a08ac06f808f081a4d1422281a72a9613242a1c6fd0a0d13362c887350c821c9caa584c90a36057c0fd853315162a144d983e90d46088406987d91a2620c441685630f3a1c4c26685431521556e05c948d0e4e10b4aad948729fa304aaadc42d2ab302e4a468727290e552ea7e8be915195236329865729d25234a875515918a23242ee550f928a251c2ee54e9927a24fc2ee548da0764e64948c533118940ee29988c88fa70e4494847c78c9e1f4c76c84ab0c9e1f4c76c954f01721f1c81d8943152a309c9cc8533285f1a4c615503b8f8e193c3e98ed92a9e02e4a87903b05f224ac60293990a661a4c604503b96f6523434995408f8f193c3e3942f0fa6543c17c903b1809451657594e88fa71f4c25595150fa6553c38c822b081a4e3c05c954b11922a4c9cc86930172037c1cf8a97228a0f62aa5d54f01721c9caa595510d264e62aa8c421083a24fc28b8529126d553e11e823b07ed552e38c822b081a4e3c05c80df073e09548a2c72f0e5a05cc6b7931f041a1074264914504764e62aa0d55114d15456a8a84ab0fa554d682c8a83151a051452847c78f8e2a52a8ac0b90ca6195ca7f9515127a24fc9bd5515aa2a53fc29795258172232432b8653118a4deaa8ad4ff017224cc32b865312624deaa7fd4e929fa2a5c2978c28a9fb14c42968a92a9d32a345f48c12a8c71a0c34f542f94d22dec54dc52f16e91f4e54d822f1c7a1f4c34894e88fa7193c3e9942f0a624fca54dd4e928c61a4c54d54898a52307254dc64f29122a6aa74c64f0ca6195c05c948d298e0bec4a089432731531e45688ab0bb95236488891527315226327942f0a664fcaa43c4c90a2d518e3278a9b285e14bc3e9543589924c7aa17d51515292a6e54d8c26a7e7523461547d38fa630529ebc9ff05e22f420a1c14313f54ea6076820c9e67088c1e98f32a38347045bd539f93ea0bb45ba539d88a251329cac37f17c93f0e28e8fc30a2d4e4e05282c0a5033964a368e5c9fcf04f47f3527d82822c0a92cc7ed06893eee14682771f75471610e8d12a2874a041c68381150503ee1e28bf6817303ec25680b89d83531c544428185320a04145914281f703ec25480b881f703ec4d989fb0a661a5c4ff40fb9d8203ec05c864f24b20bc434b8c08a07714bc5ff4ec181f602e432781430a6606fa439c583283906fe54082f11511050e60282f1179903ee05c91c510f203ec4ff89b3095240ea09dc369054d03ee93e80b9238a21cc07d84a9152503ee07d8879152e1cdc110864d15162a0c46388c301a209d438c8641016e15d42d28d1310ae216442e88270f264beca2c80ff08aa01bc09d83cb07a210245438ec1054504ee02981bf0276050c3a9876519f121ce43991c490f31c6439392e890e702e443987190e4e21e425492e9185121e62548878a5d30e5c363527d8172193c540864f09522f3429992598d2e2f42696cd2d24b227c417589e8a4b3276c696cd2d05ee0bb45e351cb82e60d9a8e2c0b90c9e47148de84a910e64702864c28b2191471605c84a92ab921ce34b8872a38327ec1768bcca37b26cc1768a80a32f2dfc4ff82ed17a142b604782a2a137452ca1d5075a13641d459a509b827a04fc642507582822d6a82cd059232e2c3a82cc13d027e2f6a82bcc2906f62fb279fc3e91e7d41469eb85a496572cac09f8c5c977314a45dc504f80a65444787807aa03f27ec17a8bcc9fd355840dd4fc783e215727e2c39d05413f0e0b684d89f8314cc9b740b98bda02e27bcd18d0516401a3b3c1611ac11d5e3b387568337157c2ac819b27613cce2ba93a89dab1cfc9d44cbf8ad632fa75fc2a304b20e741534d9da5f227f46aecebf180d2f3e6ae9489180e0bac5e74d4995122a041798a9499af14a466b4c17a2960ffc0634891a7263b3a447d30902e9069e023942e817302e44478a948173171c05c81a7011e0a9c151889107ea0bcc4478c172a95307e1fa839c982f0964540488f8d2e223a5f4c52f0a66305a448c5c70172069c04782a711222fa41cb8a8897d3171c05c84ab11222a4c54b852d0d3a2a3244dc0311e6522462e380b9034e023c15384ab111e0e5c602852f24b1223e2e380b9095621cc61488798a621a7460948738a6614bc34e8c168f1330142fac5331811177e098820c88770dfc1b98bd287af4ba4841907908da41f2158cc05055f0bcc5e642078bf610da07ec1a103321362079c0311c8e014c99d40b9834e02e444880f313fa081c54a806f0e3203f432c8bcf05e2034460382af081e10249af8c27044e2c7c05b83cb043203fc3ba87931daa) (q (ReplayFast.packedGroup 6 0x2e2e09883b1062d2c4e31482c0961f045406f8bce95bf02a41064a8ba77209ca4adc1c1018d251e2938ade927f149c46f48d794c6051455a48798a6621e2464c15f06cd21e62988cb08fcf04f40a08b368f871614a1c4341827e2e2a158d38d117d06d62938aec82f3235c1bd895a81f708f411d823f294d02e60da84ad01f605e415888790d2602e207dc1b5095a0d0407d8179036a0ac443c81438952050a1a0c1b5095a03ec0bc82b110f206fc29787c2859b0db45f340b9836a192c32480b90fce344a158c1b5095a06d407d82b109524702158c1b5068203ec15881790a5e1a4c16648a5905e20020dac1b50d3205e20dac1b5152a22940da88c91829247e1bf8be2919306d4255810c914b06d460a8a9502f203ec3b889fd1aba0c2408647e1842a0f4c1fe44cf9c3a16320bcc179036a1f8454a4179899e05e40da84a9185521b62e585d10cb5133e0bc84cf095206d407d8d5d105712ac4fe47e98b2e3964366886c8fcf192c32480fb0172531c3f382f112391f9e325864901f602e4a6393cd05e2247a3e1cbff17920bc44fa44cf82f21c6411788a50f850d0605c86490c96531c07d84cf06811f8625481788f8705e425487c28683192c32480fb0172531c1a093cc8f8706d477f479588e65162326c64d161e0f3c5ea464d87a60f345894255833a0b020bcc255036a2a54256817884ab09540bc81b5095a30aa12ac1790a6606d42568c2682f303ec0bc825b04aa06fe0df89b284b74f5c60442558a66050a0bcc1b501f602e438c94ff02f2465c6158945128e27fc54b8c29279a19349af822704b62f945f88a9706da095212dd43504b519361b48391271a095654b8bf102c22f9461485911fce2c842648bfb07b61c6420681f103e60952264c3d10f29095654b87210e4e0f149a3851b04a905e6a7f80fb02f227ec54991c10c9a1c649af81f3036a309c05c893d127e4f34393852b0992306a326d38d07222fb4549816117c20da40da8c270c9a302c2cb80b9127a24fc9e68b1d027a1f0c1e5879507b62fda3e1ca930e321c9c20681f304aa1326264851a82f34e34a7f853302f1147e0f8840c899f247c1768914868338b448e41798e6e16440da80fb01722a544d98a81118a2324528864d044203449e68a8b07b213240bc88570aea16920bcc3eb0c821c9c413942d02f210b43b0815f0a3d0b369cf8bc8856346f453441b581f606d4aa284cf09560ac407d84cf036a1c641a0822b081a0f2c32087270f8627dc5498a85152e2a0c2c8873b0d460f6c5438f3f152216042938a8f098e52b40fd815c85630b3407d84cf036a0d0415847c78a5a2a5a3e1c0fb036a559a1a0d4d32acd0ac6549954b152d06d626784ab036a1a6407d8341056214bc7e0478f83120f443e14341899e12ac07d81b5099e534c8c180fb036a133ca69852f0d321f1a0dac4cf01f606d4aa1853309560ac20dac1b5059b12ac26741b5a71a1c64267822b081a0f2c9c78369105603ec0da8bd118522c845f883eb0b2208740b08be5027a0f6c5fd8189060e0cd43f387e103de1fa41668340836b1c64267822b081a0f2c9c78369105603ec2998bcd163a2fb45f0821102c204f41ed8bf703120c1c6b087ef0f321e3c73681b50306302c058806f230120ae38c8be9099e20ac11688a4905703ec41595430a660ac295ac23b047e0d822d1c6290b4520ae07d8719099e27dc415853325692fa607d8be92a8614c47e0486d909221b25f4c4cf01f61c644fb8be9256b12ac8c1cb7b05de2f3282bc2f31619407e018933b1c8d3f065e482f317fd2ff65eb82f317812b6630f863e93ef0e449c7482b97a20bbc5bf47c797920bbc5ba44cf8cba03ec97c877110f21f1c26780fb0e324be411788a48f8f03ec8c147138caa2b62267c0fb0cba1dc497c9549099e1c4c184852f203d1c4e07d84cf2a9214c499644cf97920bd44fa41a78956309a07dc64f01f602e40d38a950c9e25044a19399285e193c2678c271282250c9cc945b0e4e132428d81f31c79133e327894112864e64349864f1ea5069e32780fb182a03ec32781a7017225044a186912731069e32780fb152a193c07d8531185503ee07d84ab0f8e03ec0d383090172195c32986911f81133600a8023018d0c2611794ca834f03ec2558309292e0c249b780b90cae194c7e0865917fa03ec3e385310a564fc438c934926de1cd432087272286509c26689f113ee272410d948709920f4c216851b07fa07cc40085a9105e15ec0d344cd85fa3004a1a9487073a1124153430981f607aeaa39390834f1f64243845113f105e6390864103d606140c584891522113c267856081f7194c32b80b9099a53a434884cd152609542668c290e4e02e432b86530f8e53a40d38c0502f20c245f686a302c20e3410d808f01be1cf41f286591816165c39086410a62304ca4384c9085a146c0fd81f3022a3c0c2b08c2108a2121c4158831105a1fb44018713068a0ff43668305079603ea184c2590611133682b84cd2a49415e2669335099a1cec0d387c70ca6195c32c80b9292e037ca8a87210c821c9c0478a8b15122a5c111954b290e1324216851b03f607cc08a8f030ac22a442b384510b4a52742434fc1a98e0bf4689c92912561772266c4cd034e194c32b80b90e4e55442978d132a9e4dea689c6530cae02e49f88693298e) (ReplayFast.packedGroup 6 0x35c60568d70a5c34b8413943b7876e5292a4ec64f262e3e6e7cd82e2a91b1a2418c5487a266447c235912ca90348a490d847520cd1a1e34586870e6551366c8930b01c64c527cdc0e305850c067cd8300a86b1a0433f8732a85f1b541e45355a6aa1b7431783c6a7bb03649ee46a78d521a9c2ee51c9843e47229e2c6b72789505610f807505ee4726a0a81049d3b0bf45664ced8e9a4e3a61cc6d30d9e1c7c34c86971f8610f49b34ba1844a3c3437f81dc970b3a2474e8e8509d647ca5c0c4f908550206355851c80ff0204000807e93bb27745c289e705e22e82504cced141109e68e4827905220a1489b4a018c021cca4f0cc39140127764f082fd05e627724f0cb8105ea2782a16d4eb00524f7c02f82e6a36f09dc14491b6a84f08ec1745401843e222263dcc7b0a0d4f3e10f808885ab191ca2c93cf05a91f462cb83eb0c8e1f4416a4783a82a040a123c03b048e1e0c0a351f397fe2f6c1e68bf489e313c490351c9a3e647248a753f1a412488427490e2a7df1c8438a8670a78b05cc6b7931f1f624f129ebd44b28b24f3e41787cea78301542a0489180a6198c2f0829911214ede0fa9316a75f046c08c923ca73f06bc0d990d8933f10744cf539d87120dc456045658ae615945a2537ba41641a4237921c9be700bc6f947dd8c521f727d1c66d1f45468e2f591a2a30b07548c24f2184323c82660c73519811d9e1bd8766a6df1abca4353698c8e50b26d7c0311b5d4cee2f48e8290e71b4c43940f58d6e03d27d8c6051f613c0e3138f029c8705b4721533587ba52ca8d7c59728991d468c0875084f346bc13c915ca39309f48d3499f8bfa17724cbc659083e4724661493f8a961fca475c51309b52396472899f11d5239649f88e50a56265a49fc533127d30465468c130a523042547c5210a5e2a3a998c5dd2a2a53a42948934a65b189c23051c980424e625dacbbf176a14ac53d4ae595ca3372824ccb1168615a46574fbb83f615727dad06904fa4122626c2eb05f231325c1cfbb17060a4c13d91c899af17fc1364ae599ae2b94576c52115d9335e2978cd685030a047da4bb9977229fc2938a76977314cc5dc46678cce2b32987c52517691f762ff87dca5d32dc4534838d16fd4aaea678fdb0526457a916c5fd0926196a4c2c98518092226a0b86679112199a8a0cbff16320f3c5fa4fbb9f723ebc13e901a9f4717bc56c4b83a33e0a1c8a0428185023eec7d1491b97062e6c1798bae9233230448c8529123521a608d84e910d1468e2f385e3234547062f285e90bd64ada8dec5ff04dd46ee2fc919784fa3cb28c2c04709ee4fd27dad1851fb23ed47d25185a30a4f0489b5185852609ec8d751739fb20a447d2513b82fa438a33bc0110ced3ed6149827d1f693ede89d90011f5609f47db513ba2e64614143913aa2e709ec14991ba89330b6c58940c989320322826c05300a2413261dc68f1875315601d8f9890f345cc62a46698e7a19a4a0c4375a61e21e41ba4c559a263152450c0130042031a0bcc17911411a8e4b18981120a25b44d186a30ade1fa2566c73d08010dd65668ad282f30dd41c681788ccf1cf43334665a8021992566c52d159926164c28b1ca30705f487b4985879e2fda4a3c985279e251c5714255a7a209549d95181883a106c22651739a26086c10a8a6298c7108400a841b004e25de0a98506914325dc47647f38c4e123c230470d84421c32099cc630266228423e847925551c3605b857526d1095e02c8256899304f40b0837b060e062426487670e1a1fcc3f54a1d83e616a2501ca1d14053f9e0f9840c9e670a9c1a882a298970bd46254d278b0a1c02676cd2719da32ca790c21b0422273a676c2f1189928265138a3f05e62822526d0f7245a0cac8b94a1d943a0bf45264cc58e5e1cb46ae93ef04e5325639f8f3298b30e1c5514c539eb24cda622c2f3139530f621c8d6e941714ac5054c3b826a1362518cc3b266228c41c389ba98772f94508838d136d287661d8c9494330bd4591420780b2081a501ca191406287261dc2f5187529361788c3c94070bcc5014a01949a280261ccc3905fa0bd46184a4d942e0bcc5084a0b988a29345054c45988a0bd41788cba988b311417e8c52949b28a41798a44941f29345078cc505e23162507ca0f276d29366768a4c9d7b3c8403e4aa395463af44dd82f313692a8e56a89c305e22a8a676ca0f1461315e99f94d10a0d3146009802101812cae3f38b2a97e34d7c0f9836495f3165c9ce42d781b20b5a1bac17906ea233a4bbc97706e625922efc72f0e5a04b42ef4aa1a262467c19592568107067404141b5aa7e2a840da8af4954314cc2958ce8953f2a7c57c8bf1036a2a8257cca9f18ae33b457c4a9f98a22fc45508527159e0bcc54f4bf18a6614ac5f84c5198ae2be42948c509e7f11bc88f4eff8d0a0c6a59fcb3f18ea328c1e88b4899831cdc39c8cc09cb317dc6e24e2d80624cf26aec0671515344e1118217043a2962162c629058931a60f993ae95f331a457c406d8036005c006825f02d601b2634cad705e62a92550caf515a60bcc5504c5595a608445a34c5198aa0bcc65e4bf197e231423a8c7510bfa113259fcb3f166a0f3c6344b3f87a60f3459f4a8b8e5e1c8439687191515330e313846498af33c466182f318ad2fc667482f319712fa604f809d0419)))) (q (q (ReplayFast.packedGroup 6 0x178423e923f08ea48ec14185f90c1e21bc3df875528ba474c0568e4d086648e2448d1df03e64f9449f8449022648e4448854b247a14642858a45176e02dc17b8b61044e32ea448c89113cf003c048493fa482477c7ef844d27ee03e414c8e4d091a4eec7d889e7263e24fca084433a68210cc285848514da48f2787c4f52b1d36de91c878723bd362e9d586109123119c2618d8a8f0f00b444845bb88ea11ec078923b090a0b549858e0523a51546315855108cd130e6b8818708c51306aa1881882cf029c248846282473c3c67c40f1898211d4078930521d903c622584c309824c148798f9301e243bcac694c7217503c62618053005a130423e90f11b7636dc20a84b30a9635c485d90d10466025430d80f3299e531c3a980f701e20264a88816702461e7a261c4c1088a4c1487544c1898613fc261847d09f23f842609252816705f408d8419006a02ca260c17d0236106426e8035088a3f94059c0530a1613042dd85b3086a20743c3876d0016052405980789fcb13fc92444c182fa046c01a80530a1613048b6883a9fc3112c7f244c389863e9e008851489873f8426191691f4e1114922925522de046c2f48d9f0dfa48d2922c03502fa3f748b3916b00a6142ca88811b103a45b63c3876d02923f8e05b8078898745a42618fa708ea4ec4ac485091fc545a62618fa708fa45a492993b10a1245b28b4d16d0a1611149244fe189863e9c01a847508fa05f42718fe1276214248b695891fc745a422292511fc649128b6d16d088a495c9248fe3a98e54427f0d16b088a49549238e470526197e32f87b089873e9c23a847d0ba2170c215800f0986138c2228fe308ce3f8492b854b24a93f8e341924e9fc3174423284850d0645ac92394c71a6d130e2e1842b001e17443398fa708ea11f47f0844524ae49449258dd508ca119c0299255090a14f408d850b2ada130a7f0cfa702fa170c215800f0ba219cc23a847d1fba45b48b48467088a14f48b38fe11baa45aa7f0c11b0986513cac64fdd8bc200d472382930f62226c3c2876b016e01f400381489f4f11d423e959108963e9c7f28f31002211f47f285e908ea3f84ac78fe30236367c37e8fdcab23112c7f28fe11e6200442718fe32b1f1a0cac4c54b09b11dfe12c82e68adb12d4385856c8ecf05843bf8766a8eb0bf450940f3852603caa2ec2c91c0950ce9828d189baf17e46eb5427859254b29cfc54b1c714cf62ce945ca34f1a2418f478f8aee1e3a7b5c2fd11113d5e2f6863e9e8b05cc35b932506ce09641d04f3189fe14562f8842a83d314542214107844a077a080c10103d2041a78dc0d328453c562b384510a913c4e1d083648a931694a3a8548906f11b441b4f058e120eb2768c74f08113b1e36a86a48ccb19949fc4eaf8d763c5256fc2bd014a2b7a74fc2fb049a03443228899286604126abc3930d5a1b1a6a0c2eb1a8109061208d56911f223c1064e898bd617949344e79847a509a733d31f0f9538863a483950d8d35de9e6867097870fc41f98bc1060e2f0a68ccd191e36388471b8d7707de325c23a8f049c433a2471083f107e62f0c1f78bc529e63abc1838bc09a333a241f783f307da34647198e21178e2f141e68bc09c43025c1648e669bc34c246e8c04302b1365610d821f138135061b8824d234d33fe9cf90230362417a501c36d140516de2db8e20912303e444845b7ab12150467f85b71e2616642cf844b096235040778ed1203d33fe73c865d2b1215042db8f130622183c43788770eaa1ecc1228e47000200ec6a08de1088e541c7988dd11ead16de6ca865d0b6e35042f585412b120c4467f8e469b2b16dc6a08ed10bd600fc2cc859f096203bc74f828b267916de2f5803f1b2a1504ac48311048a1eac3ac85b69ca716642cf810f096136567298d411b2a112c7894e798bca15026cacd9508de3d1423d8e631ed5394e6ca8e9f051603e47298f3101e61502729c28b1da200dc2ce859f2776394c7638f451e9639e416494409d8f11147634ed18b3a167c02880531da156362859510ab17028479c55898a820a3474f5441812a16b6a2085ad0b564c0e98182b2a8830914a2087a90b621efc1595441a8820912a42c74f0ce14e9699a8195274a077c02394788adb15b4a42558787b64eca34dc6ab0a2d1a4e34d86930bb9195e1f986570e6556162be815cab071aacac0c74d0d8d55fe0538464aafb1b5caae855eaaf74c9461d931ea9cb04f464152f5a9ca00ec08c92f4aaef0684a1584d72aed55e60d095778dbe0f12abacf5f09d23c72449c8930d81557620f85ed2ab955cea1a86830cfe081428d4ebb801e3aeaab8c4c726de530428c871f0d6607ec0b785dd08be1582ab7c1fd0ac150ae0d0942a8daf1b5c36d85dcaadb513c218556b802600940aa555f83f6146aaaec6230bb9556e2cb85930136187422d55598b2e164c2ca859119c610e466855518b9218faaa5d1851bd550960ea94248cf713dc33d5549a7a6109aaa3c5950b2205f427185372a7e20cc41f5545a89e54fa722c5970b2a3912aa1c8430a6d54fe2c98595023612faa92c0530861063602381d5281102663df8099056a06343a954fd8e8e1022127c5eb049d533e3d48e46a98f2074a59c7b31c8d0b5606c82d49dab088c76a54a78d221a5c38954a587e21ab439943478d421c9c1a3824b05cd) (ReplayFast.packedGroup 6 0x14ac481492f8a6614a44c1905112fd24562cb88d88bb724ac80f88ad126606942ed893b2272175c2e285d30b9a53a448a83972a1e14cca8a49158b9a174c2e285d729d2250c1098563122a0bec497493b834a176c499893a925f175c2e285d30b9a24bc4a19515122a034c9e493f892771d1c2eb85c50ba6173420f842126be10240f883cb0dd615844a1893b29d25454491873b031604f473345db8046174c2ed8e4b1da207d41ed82c327f9176e3a385d7004e008c2e985db07560c6c28f91808bb71d1c01185d3083e10842ed840d07b61bac161916d2ade4ff22edc64f07e607d40fc9165262e1ccc1a985da9267069445691390046005406085850afa106c20f8421125e24ec8498932a3030b0c9fe81f5081a1bfc9f6501f92564e3480f49ada30226ac39d89aca3031cd439b89a6880f089c1ef8406a03f24ac01180150182407a8b7c715081945a629488bea2cb008c2e987210daa0b0c98a501fa03e45a42e285d3227a18fc3a3801d0b9a45948b683db0a3e3b44a298c33276d45b6013801d0046174c2e6949d0586068c13893fd03ea082c101935f06a64ca28b2c0230ba61b5437482c322ca514a8b4c41b083e04cc1d585d7004e171401185d30c7e0c6c28f82c3293a4ff40fa8e4b053a46028b2c1f527f9452618387668a3f1d1c1ed851f27651c1e383946d111544f620f84211b61424e22880b7214e138484951398cb2107420f80eb093543460fd81f303bd41463558884a083107420f86410c86126c4bd501f8836107c0994949883a107c06880d312913f9629985291fca264c35589889fcb14a444289889fc303ac988494992f64c444a44fdda216443c29f910c9f270e4c204468b8b7e172c6bb44d38d16134a7b8cf7123353ab639985551d591bce37986e70e653db611593629e9b12346c84ead8d0e1362733c2170ad24142702cf6d08f6365a6a1c47b08de3d323e4c74b0d8d1e8e3d19041007246223d1c037007e424a13fc7a304fe1f2263acb8f0a5e29aa623c61f0c421cca5c4cbe927510bb6176840c942f17ac6a149df93be285a5b0cc4705f60be44dd4a1798ea2d8450b49df93be284417d8b8893bf0be417e89de9ba30be45134db7a73217743129314997714b465d4d57a0ea29940a28ab685ef0bdc53e4bbf94f62efc2988bac997729d42998bb099670edc202873293b327641788b28989b03dc09a931e938714bc67442f793860bdc56a4c47936229c417e8a7c988705b42594bb98e821b1a5dbc68309b12ed68e091a3231e17848c64ba38d221a5c2ee4aa38e9a355a505ca0f14162a8a5c8d45b15292d8617b8b9094db30249a58c2a947f28fc5368bae9617523c9854a6d85ee32ca522c2fb05fa2e6a3c4c789151128be5838b0b0a66293a506cbb91769280e35586b7073d279e30086ab088524fe5018aa291d712cc1cf489582563742448cc4d18860bbc659487d8a0653e215fc625057d21c6438913d05064632438c28d04ee46fa175c89505d621c2176c1f505cd0bae17682eb145d21c650682f7188d134607080db08c910f620e843d02da146c26885dc8f931e8c89c828322f91e8e14691b68ebf357c06343a585920e945e242bfaa4e0afc05282e68c2b17ac43845bb8d561b1a25cc0df05cd12ce355851a8867085c2b485a48687189435e411f8e864fb208ec0b90ce103de35b91ca81e3047c43e80f108f645948ef80f704ea4cec3d8876b0bd203c423d811d1fbe00b423a923b01f201ec02992391c9a49048e986630c3618e208fc47b01e203dc13a811e823b03dc13a847b01e2112491c92410bee047443b811f8f664cec8b2411d8bc209d4307866323bd03de1a1847b01e2346475984752476490407b8fdf089248e42fb811f247a142c2198615014e12e421a842f000e1214230853d023a20ec25f84dd09c63784874411d81e211ec07b8fdf089248e492085f7023e48f428584b9085e04743e487b3096616ea25cc0f108f612e230ac0f108f603dc7ef8449247249042fb811f247a142c23a923b08661194242842f0973477c40e87b301e211ec92084b3aa6e4592219c0f108f603dc7ef924108ea48ec2e4862f23a604748da941f058e38143df87a922ca54dc8ef411d88f603c408e9240823f11ec07883431a323acc23e923f08ea48ec2a58167025e3c3a08ec43323bd03de1a1847b01e23464759847d247e11d491d806f01ee48f42a58167025e1134246846308c202ac2e888eb041903de23d80f1248236dc078847b083212cc01692411d5a3ac423e923f08ea48ec726848d23a6185411b80950c3646d41438051023e1d7c3df80990ea638149d7811d09720b4416790e90a0645945d2901f01ee46ba3afc7a91c8e459208fc051050e17e430d8095046e106401685e115922e8c2de87a30eca21bc16793070ebe01ec03e8611185e047c07b87668c2b399c9dd40b389c602ca1a1c0f108f6477c23e923f0b4e07d423a923b248217843318433236a0d0c256849f26164ff4448893f2776540499283950c2922469f28fb104de11342e489e708c918569fe9501263e13d4a7f434381e211ec8ef9241086646d433185e108fa48fc2d384752476224413a893f089239347ef91d3068618548a484dd0a064594874817d1fb90d0e30d8342927f09d492092391d9e21dc8b287b32a6d10ce078847b0cc6)) (q (ReplayFast.packedGroup 6 0x1a84828856311da238c46c88e90e6a190c3f488d10dfa0f1206bc4a902b624dc48281a5083a2214393841f08421464101849b03f61c7c2b0837907d2057c82885630822106c2c684dd0eb6084406b89ab134a260c22887a301aa2134423882d10ae51642d2894f0e7e007206bc15f0836107c29989a3130211443d1818b0b2608441f4841101aa212c42688510fda20b43ce94c528b2034c125894d27b622da06ac18b0472222c2a2870b024254248d7883b01aa035c005475b8472104420d841f11ce23b447188d9122a1cdc10b818b08a210cc3d18857108e1d842a280d501ae04843ad9508920b414425487671173137484988e70a5b14b447647678ece22fc2c588dc8ecf1d9c29989050b16263a3b3d0511326162c48641798e9a10320adc17902b61d9c48185d70b8a174c2e6858b28c222e2454c219105301d474f476782b61d9c414858b12c120a68b489048ecf16143b39461117d0c3620e841f08420c323b3c52528c223fa186d2cb0a164afa0adc76702b60c3429585230b0a23723b3c15b061a149c243c52b11cd0c360ad81790bae17142e985cd061a266429988de861b175c2e285d30b9a16144c4853111bd056e0bc8937061a1bf4243882902b624ac1e9892282b706942eb8027002a1de43b3815b11520c6c1c988ed0a4a264a454ce4b0666407a3b3cbe50ece149446648298b0a0c323b3c1a50bae009c00a839302a60c6c72581ad1151121e37e84870ece20a2186c179061a252c4b0c961131e25fe7f288dc92c3148429288e69297175c2e285d30b9a22e64c48999069314bc46f430d82f20d24186858113290c361a484dd0dfa1074210830d105222a445c850b207e0ccc281902c9173410c1998503206122a620d84211152142c82183e3212922a620d841d21220f8c81f430d861a22a245ad2a50a164a7a186c1ad09ba175c013841b083a107c21088b90a16140c72590c3222a17ac18683d3065a0c6c18e892b116a43ea45cc4dd0a0606b42eb80270836107c2108e4b2232431c1f183d3065a0c6c18e892b21fe22d6a158393134922a6243876788de106c20e84212506142c93f434982f2164c0c583490ece26644c09139129a0fac47381630422128445b80d1093e1d844d38773016e0bd408147f985e24e6a3b3c17906921d9c34c87f89053107421090870a1642220dbc0b7036d1fe639f82170ac6260c25091391172253c05b93568ecf158c00e87670a52232c46c84a11152127c28688e88ecf00744a5897f094222d424f899d0a1b02dc52f434982f2158c1a486991355121e20e841f08424a2c285928e8693062c10b83490bae17142e985cd11be114428688cb003a1cfc2d2854910ae1c2c4138847090e142c2a2450d88a20fac72e864701b220a48d788490a1a15121a4c529068f1a644d041798dfa158c20e841f08421f14442851920a21a8438b871f0e4e057c0fd81f30406158424d817906f20d143f78349134a260c3fc890d0ece26ac22883468ff3414447687f90ece26aa3fcc52f0b163f921a4c6fd083a108428c81f303f61d9c4b085330a5a23741a487f9117d0d262b181a50691258637e8767083a108428c81f303f6158c4738531131e0d243fcc50303b51d9e2c2876686f3107421090510f8a233c4b285310a6625842c2896282f30da40bc434790be1fe41a343498692175c2e285d30b9a14cca744349883a108428c8203083e2214393849b03f61c7c2b0815f0d4241443e2850911c6233c47688d9117e239c10b818b0e6e11442d28f1510b6215c38587ed104e35841a48e5d090e0de47f44767883a108428c8203083e2214393849b03f61c7c2b0815f20a21f143b3909311c6233c47688d907d214b447384a928c212ac47488bf1152190c0c584510426034c8d75093883a108428c8203083e2214393849b03f61c7c2b09051004e0054298852f134a260c4d594610956055448688b9027e02dc228902e8ecf1074210851903f6107c442871f0ac2080c82887c512c2264c46e898b07d23f942c9898f28c212ac47f88b30422062c4a48766a03f1074210916b0a16459a725c41d084243bc28590ea9c431ab43e44cd38a56264a63bc2010e65250e281815892771ab41b047b9865a1ee2262c5950b2613120bcc40b02f1242e013801502a521fe43f816491ef00dca2048ef8e9a1022456cc770489176e3568e2084ff4cac21342578bf6095a13cc27f04f116262b39280868f222c3818432803b0ac400e892b27160d1c37e913c868f4e2c1ed80230ba60b0ca08872d01be50ec3a3938f04560fcc01385cd03460834979829d099a4d12158d38d1255007689c892b203e176c1588943003a1624258401d867200742e6834704e224ec4774347868e0e5c48688bf0a6614c4482858511fd0d1e4568943121623dc2b1840f120a4fe442d87ed081e24141a394cb121a14cc45f4347881e24140fa88bf02c20db429983472b0224324a1c3390c9e12a44a1938d120a23bc45f8533121a0e5ca7386ff1da1250e00e85cd04ea09c449dd3c3050124ce10c807519a50ac62ed892b0562407a47cc35304e10ac615888ad126624ec9e189431c960e4c47c4e4b802a009c20388f702a623bc03a83831f2a3ea419986fd1fd5250e9c6890c9267107421088f90f8a4e3449948f9a71a23e249dc3ab11f2259411394ca9267) (q (ReplayFast.packedGroup 6 0x2512168c74528850b3e16782d1079e24a2168c23f047a4f4416783c912cd0b3e9c882cb881208fc11e93d1012a08ec165892711e224f40c48217067e1e6c8d483a905a20b3c3ce89250ece24a49c5840b07ee24423cec30712410cfe11f823d27a20cfa3b3c591012a0fac11f823b0e7e503440087fb03de1d9c43242cb812a1024165823f047a4f4449388f1127a062410b85910f3a22ac9c5892905e61e8e25689408f3b08fc11e93d1124e02541f5823b01de0bc4747892908160de449287e31189102611f823d27a202541f5802100261e743a3938b081a102445580bf041e231449388f1127a03440c485910f463a3c2058397124a1f8e490914912891e8e478823d016e414a3cec23f047a4f4449483c923a2451c012801312420cac0a9879c85570aac1fc479d812a08ec11e90d921a60b24867479b812a08fc11d823d23a2477416491b28ecf1a84464440b847e08ec1c8836106be1c5c0f9840a8e0f0e5c47743f7803608ec00991512352024413d8fcc812b247411d823d07ee025219fc921124e0f4447840eba1960c948b84095923a03ac04a870709610cf61d4833d067e21aa383c23b047a4d0a366c3cd124116b6a1783e0896b1a841b3441b81a647221e4c8f1079e249a1a3c38b0c16106a170c0b711f5056e10f834681f70e24a0a40eb81d6196473c4095847a08ec48e82e129d607d438c85a90b0a247411d823d29d61c6417081f50b5215f42ec802509b224e42c980130b8e10ac48e954f0476523c11e934329d61c6439082e103fa07d42ec8997047e0f243b385a90ac6314439380fb0406032c32085cf0a364ddc366815b096a0254228895d115e25a447d83e902d2084c0c4931b1145025611d823d0f46486485391d9232a471c95c809504ee01642d6415b98a223f4458895f12f202dc109816902b51b364b58901133625f436684510e0d1d9e38c940e823304647a3475b8aea4e6a3abc21900ea060a39acf0506890f061e081f122de0f0a210c1a108411a8e1168e3c8baf175c27084e321f1175e87f84ef24c9174e27f93e88b9b19b433794348b8b138c8ac452d8bf2179413e8610899b1aa4303443399fe47fa210c23f047a1b7c1e442eb85d6277220fd065240a11ec90f441d947e29146e889e288371cf496742f796c20bda203c3db29f90dee9759080866b48a441b921a861b2bdc94a928908d64a6a158c75700f908e61c6821b1d39063e9868aa681af1d1c9c740d58e1a02dc19790a8804f0e0c1c78be48047037c3bf401d84964f7200ac02708360054210802301ae03544bf8507027200740a940d581ae08e48288432803b08e4828841d08421f142eb802706364cd400e8369080e0dba00ec0d7083a108411c851903e6008c44287170b521c9c20f82030936035438f855902be1a8482887c5056223b44b289a517ca25bc10e818f060e0d143f787eb1cda1f8c4a78335079a0072158c0d7083a108411c851903e6008c44287170b521c9c20f8203093603542cb871f0ab2057c35087c50a661cdc46788e3119a23441f486cd060e35843f587ed0fc6219c19a8647079a0c3206bc41d084208e428c81f30046221438b85a902be41443e280270836005447389ab12c614c41bd80d70a0e04e4977815312ae4cd44b683071ac21fac3f18335079a0ac2243d2590fe91046897911b09c64ab21a3c6431ed508e61a38239133251840118027083600542108977068e08e448185d30b9a17142eb88df0046009c20d8015084226240aa813f225e446c1a4c4df223108e60118027002a08e41a48c6312c20554a1c874b095612a424e892b0b5226a41f281f103ea5244208852502c623fc4c8898b116625ec820894903162be2208c8e311ba104446c43498472008c20d8421090e23b4291834911b9121e011841b0842121c1a4c90b0a0d08e61a494610471121e2928cd28693008ca6c869912c10d1e1a483470d32121a1a3c3490bae17142e985cd11be14cc1a344878a4e121a06ac981125e2362011c4cd126e14b44b080d50046106c00a841d089a043c2c580c08823107c21084b508a210442779126899b1334a3090510bae17142e985cd29d240eca874561a3d247b423691f4899b133406a452d81aa008c00a946109560302243c52911d910ce297852c869316842eb85c50ba617344b08349131108e624389aa81ab035437c823886f30e5c150430d803a232a11cc41b083a10841868239082211d42199094861b10742108379061a11bc858850b214910ce28590908823106c20e841f084222d211cc47b08da08e21bcc41b083a1084958850b254508e620e841f0842427428590a682b7062c2288d83235d035e7f2898e81ab107449b88850e4e107c21085190406126c0fd871f0ac20de41f4815f20a21f140ad85630822106c06b8239135a1cd43b3875b04221a8c4d589a5130610cc22888570f46211c06a46a38422069420f84210ac20c14208841b0a66268c4c089a70316114432187a301aa1a8c42883c50f360f2ca5189568e6b414445c4239926e08e4a308585117e1cd447f4239926e221420e84210a32035c393841f0406126c0fd871f0ac20de41f4815f02b60c1411c82110e6a16144c5897b1322062c2289041235e12ac06988b28e6b13748494239883a2214393841f08421464101849b03f61c7c2b0837907d2) (ReplayFast.packedGroup 6 0x105c32e88db089601047468e0b1dde08cc2f2828d1cd6183c30e809b10de21dc3ac85bd0f7e1ecc33982b504860e8c1859381063a3aca46dc5410026236c030824b08b216642ce8281054617b425a86911419236e216844d28fa1a6446cc5990b3a125a22cc4590b9217442ea873491a30034973478f80a61e3a462d301284d22ae43787552b19116638d8458910f11dc2388f0888b317042ea85d11075115e22b8da308e63d4222bc47d08e236220fcc5c90b36167ca54937308c622ac00b9523270622ac2b181f9040214140ee84591bda3d846d18f3d0a1606bc22b44598ac608040fc81dd0b32167423e8d811aaa363c225850b19fa221c22c48ab91563c7c23e8d7a915711dc23c8da2910f15d422b48818ace4e22428c79b10a120c600793608ff32efc65d8bb10a5e29fa3cacfb11add1e3e285817d023614dc41f87551066378a3bec86f154d13ee27d8f188d5f1abc0b6851886f311f490642e19c8e1ea43d593010eb230bc19c8e7080270254009837911560bd44a040138026127c1704379893e004a170c01305561bf41708c5111e222ac05b9067093a15d449e42e185561bc437e940312820aac1ef88ab127a1cec04a864505560f2c494939b280211f4754401385560f2c04a80130c8a0de445582f501a214341709401284611f49cd450d8442034417a873b1062209c3be88571102040c2d2847d29410b864558013125a502c1bc80950e760b8444394a108e211d452f44218aea1432170c221012a034417a82ab0ef6040c210897107be0b82210c22101a20bd43bd81030e76217c2d2847328150de61bc82ab08420f7c4784421925a22ac04a80d100260bd432282ab079624a439e940128464f3c1d4c801105e11d4a0543799156004c1bc83a90426025406882f5016e040c3ba879312522484493893d0f1e08bc71e89308753025406882ab0796006a1bcc095002622ac06882ab07960f6c494801b816e508a009c8ab00261e5446d801b127a23c41bc82ab079602542b487f91251006e009801a86f3249c210893880370aac1ed89268027236c00983a91156025411d82f1127a0de449440139156236c49e879512420aac1d183e10026009400d88f111a224440a988c5012204f403a8f9091a308ec1bcc37911a11e5615583df11b2236c4558929127a24b404a82ab07961cfc754940d100220bc3ca939a91bf14ac67c48dd84760a8a46cc09511b222ac178892891b712a44a048d987be0aaa468d2911289233e6088a8f1526149460d48cd80d23392465c73b2835232605b935c832b02b431782c0820f06541ee8106917f3954233862b0e0122e612593c1277122de0748028916b52fc08a40fd8dfa1a0c07e93b28a93062c10b85488d5f145c6b786af0635129e0518049018617bc31184a70c7d191e000800702950b5e32382d69167027c4ad48b18af616a40f994ac915f558412b48a38d0613e49d8488580665444029881d0eaa1db4437807d0a62542a435c02f1af9219e2fe8a00802b00546db4865802a2e8a345c0150d15214600a94928d270054349484d802a55f236bc0150dad212e00a9570907700546bb4837802a50b2416c01526e11fbe00a94708fd7005461c46a7802a1a9a3f4c015294d020e00a8082832700540c9406d802a01b2389c0150e251f8e00a94e08f3b0054a6d479b802a4e623b3c01528f51cd600a93e68d9b00549e64601802a4b622eec0152709171e00a92f683cb00540f244c9802a4d9a0b5c01502d505be00a816e8053005401444b5802a1772257c7fd0ff61fb43f88734881708ec13c823b050209d411f801b00260244205839f01ee12ac252c5d90b8e17542e788e4881709d4009801b04760a0404882ab0dfa025411f80250d3212ac0ac84af049a102c252915b09da257c4c688db01ee14a44c344a5847e09f48f184a5244d12be11f823b234a44dc8d690cd094b0cac2768952881742e413e90e4881307fc63b42cf843e0b3a1fcc04312850fde2ce9572849f00fc12743c98e9a3e4a0f4c60103d1088e1118d94876f087c74e43a99d1e02521d3c0a1076d0cfe00a82c7012a4f7a19ec3d109910b2e2ff8cc48557005419e82cb055602542ec85c70baa173c19f84a7094624f4455945512520bc49cd85710ace24c449c941326610cfe15585d50042119443982cb012a08ec11e892d127211448ea91b9059247ea19ec33d0556250419f82cb074e24a41e4893d281a200442f8223271215c42b389311272504c1d443c989560cf21d4c2ab0bb200947188583032e4ec427e8106874f4e2c19ec2ab271a0b2c3cd83f7012a0fac11f823b047a22ac4a0892901a2191417a821f0e7a505c8e691a91d0e1fec1d383a90ec20cf4432815f096a249219fc2ab012a0bcc9c689288677490c078906e859f0bc420042cb85564e3411f823d27a2249c3668928855723c415588ab0596129449684af047e08f49e88927012a171c2ea863f05a224e42b7928085570b2c9c8833f07ee0aac492816111890aae4948189067e025417882cf0426034407783eb047e008411d8013017e249405b906d209635cc19d82aa867f24a41678213047e08ec07b83c907f20cfc2ca893487f324d40b188c487ef08fc11e93d1124d0f2611f823d27a20624493433f812a0bc406883eb047e08ec3b087fb279e0fe439c83691276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1549be43f980aa22721e2c0551d4d0c4602a85dc861701549a6428f80aa4c4a137c0552611094e02a8732841b0154106424d86d20a3c71491728417028c2538d9084032b4c2908ace80c301841008bad0a522ea2100c52f261d018653a8a770a4229ea02bc05503824c4a02ac24d04a60184100850b0846015402b85b7021e03140ea876f0a72082a126c0610402142c185820b8a82015c2db8db52782093470d40618a820184188820b04dd0c46224805484df3844126c25307f209f430a420b84a6015c2db84e10f8108062808311040216642ce820b19be0c2c66a854104a6015c2db93c10a064d043b78755100e39fa105c54104a6015c2db85990b3a36d49e08f4126821d5440384e11cfe3354281876e8403140418885990b3a08045758541041609345068de71c29093612983f904ea185470a420b8b3a166410084a500aa1c6c2cd859f1cc611842e085d10416023c41d84b08417167c2cd82530b3a166410084610b92118c00b8cdf1cc63d2c2a0872d0416283498a826f09aa0a0c752847b1ac9080638d87290d8e140418883f90b3a0804637839707262e3462f83c507f21cb4105859d05ce30d412684d4878b092c9e0420187f21674558821d0b36321c1b4805500ae1cb4391820b04020fd439f8ed50b4a0f2c42b8827108e5164a108c3518ce0b9c1e2829d1df114061fc859d0b3e31e2185c2530846015c2db84e10a7236d4185431187f216742cd8451190d094e2ce859911ca382c02b85b70a0235ec6d58dc907f215049e0831104a5140602b85b711ca14042818dc910ea2362129cc8904a5140628085990b3a451443ac8e50a820c449e083f90d76094c70547c19b6a3caa22bc7ab0eb23b3a02ac05511b234241fc86bb0a824f0422b83110a5a3cb41298877007e340c3d98d2b1a120fe402b85b71c76546c67e93e11a9d115e46d854088ab062c733405591b21aec1fc80570b6e150418880551b6a11543e08e1b11ce05f427184568f8300c4796445780ae16dc6da854107f22abc22b84ff1c16386c47385e310d1115e1fc85412782115c6d747b58a422ac2308c5cb0d3d095e3e0825687f3221c1fc4457a67201421fcc8c500ae16dc30884570f6a0ccc3b785010a060fe4094815703aa35aa3dad3c10a82115c13e88ed1dee21d427188e5142e3bb222bc61111ce23b49e080570b6e1be44728e1b09c6112470d8e111c56382c22b85e7007a09fa308c8c500ae16dc3088d251a1234741998d030a0604a4717850119f918462a093c1050e015c2db88fd0c22239c09c86f90f6a1784715461191fa15049e082870622179447f8611296621da47fc5990b3a251a3dac5410f6a0c442cc859d0ede21ac4a38d8a91fb15049e082870f6a015c2db84dd0a0613fc3b7886b0eda204444f8e0b06663bb247dc4e1142d0146018805104f601f2476c0571b6a16da474c01f058523164628329064e239e02b85b70b32166c3b785010a0638d46ad48c5860a23144438a6091cb015ca9085b691c727044df852713892316443887491130034a45488780ae1bf42db48759b86015c2db85030b32166c2808e351ae9215615c83c68b7b010ca9c453f86da324a22cc04302a5115e285934088ab092c6d482871a110c2e2808d8e84a700ec8cb41f985e6222203dc5d10b8618fa02bc1f900ae16642cf830b08e611ac22b807b1bb612c472980ef1a561504746872d041616742cf844d27760b9ca5b8e6b0b7a382a03dc45703f20c2c239805700f61504030824b0e5a082c2cc859f0962111422580ef1a6236041738e93296e39bc2de8e1080f7115c0fc830b08e61cb4105859d0b3601ec2258cfd1a2e4f04a8e824b1a760b9c29f850b296e313c1648d1080f7115c0fc830b08e6150402b93c104a654740178287046a014c20b85990b3e12c4077807b0eca1d549808d37198e115416387531dd2046ca5b8e9b059239da22bc1f9061611ac238805708ae3c7c72984451e7a353c2ce859b260a54743b78f6127f605f42858ae883f3166c2cf8e6303f21182185c0570b32167c18588871e123d4423c8d890962394c0778d351d2e116473987318c4a3d5a22cc7310a810c2e22c830b0c4a39cc02b844b1a6a167c2cc84b101de150474b87318b7a3852185c54100ae115c7a88e53088a34d47928e970cc60a6418544598a82015c22c860f1ea2198c74b445988b2112c69a44598a82015c70a829308b2183e2f7863e88b30c2c2228f24861715047a885e100a61504188860f10de21d43aa876b2b1a21ac1858f4080af015c2cf859b08b2118432e8e970e623c242258d350a820a64188859f0b36118470a85e5006236f2398c05708b21cc23dac05100a60182398c5410bc6167c2cd84611d2e0c4432e8e15051a00fc6de45bd8062215407987a9118a018202bd3a3095a11ac239865d0e621cb4391871b0e52015c3da84490b791ed62a088e30f6a236e9d68df9053234223dac7310e5a1c8c38d87290f6a236c74647b58a821cb4105872911ca0184125860705ce1114a5b8d2b1c1639ac2f282c90f692396398872d0e461c6c394842d0b79238e398872d0e461c6c3948ddb11b711142dec8b90c0d0c2ea83876e80af1504188801308e6116432e830b1aca376c2f7844b088a12d467e8d810ce60a646ad841704661794307805710dd0c2e2a0831108d6) (ReplayFast.packedGroup 6 0x25f26a5c5e5051a0c0246ccd4b0e9212b424f844b0952112441880131ad64fb463794df0ce20474a0f8cc311b254c44678d730a2e4d1c7b8841f15be4dec701832b16d63ed413e8475236135ce6b788ce9ad7352c25680131ad618ec4864d6b9a961124254866d1aae0e6437d945303e602046b2c699119d35865f08bdd0a522a0a6adc749095a004ca77805f12fa18842e64d578e921b842cc4d4b9a9612a46a08d5584f2461a6a0cd41073d353e8f6905d08de47a26a5c05f29de12a46a093bd05ca180c1018ec9092d35062248d6f18bf12a424b4bf187262fc24d3d1f120ba11e48f448cd9a7623322a4c5690a91005669d801491b3192c4d340fd89ea03f2300cd3b0c011a363468c5e83d3038c46c406980d207a269dd54f002534d62a584f30b82119c00f85c309b134c60468087011e004c01448b98c7a18ec256801309691c8e12588b881ab15d406a423787da1c8a04cc23701310f761ee93a49a570bf4a004d25a3ce453c8f48d0521ad03b6076820c9a3b010497380909a2f009c9744d11a1b6454c19591de85130a247b84ac186c64ad40b54a7b94f608ec1af47538ea6201c21342d7a6da209c16b94590552113c3184ab59ade283229fc53f1a222ad41b58ac09a230dcc1bf8c609a1311b49384d03826208325cacb9514e933fe1c48371157933f65278afd06fe2bfa672c01f033a51fa66fcfed08f63fe2669c47524e1331ea8082a2998b05bc28d4cbb99763e142368f8c997711ec237901499670a2c8cf4c938d562ee2212d14308491cd631e87430e6a132499e494b9bf6252c64982a0929737ec345c7431296537c34583f910c9324e12580970c761732644ca9318520e346024c79871a4e5263bc113021608324bbc97704a531be3a4868a98cf21cc61045df8bbe0c5a631c6a70dc2094a62fc3b3063131460558462989f2fac5ff8d411791311e05d80bd005130e62998a80986b0e241b88a8498372dc4534837316d93046125826d1173025c45c4bbb81ee3ec43e247958f2a03da0f0c2ab03c2078c02187ee8acb15948244b058ace15d45824199878e066447383c2848309040d547d181b21f4248bc40b122d2e565cd8373172924562528914871f15d42b88b02870b2eec2b78b06849b0934a644027804e0e3c1be838515ad0e3e1c78be497fb1acc30344cb82da132a1c7c38f07162aaa5f4d1e923da11ac8f84bbf87de08325d8c5c908852e8e0ec940897130aac0144b818c5a094a5b0d25f20ee11ec92d4af9a2a248041498fcc95ef18ec31e84c913192bae01e90b895d344ec7eb4adfa0b603c48f24ab188f247c2547c17f03023e4253fc21913ad29ee4ae836294ef25741b34a61941a1fe4265c4cb0a3110f66d9843d1c85292e0e9897e948b028c24d4a3f8e5a18fa4eec71f13b92806150805f054237bc39585da905b02ec41649dd8c6225724d6c3db07391b7e36f91a093571d0c33840c78b6e031a4d3c6490d2505d600b8174934b4f9413949a3862a1e724d0c391054d267621c894c9337167434f85bf0d71266644e826a932f263c2db81a2932b08940ee459b9172166a4c9c55d026526466a5831a8def1bac37b498f82220424106498d92ba094a4c5c3f305c64c54031897c9313018c1384939802e24e24c3d3490961219e201886693070f6c84d4957a2fe255c88249818e8216624bfc677266d25f645c82708d5f4d1c357497b995e159c6584137826e00a229fcc730a7e2b4a4bcc5ed0c421b6425a4939801a24e24bbd33d0d6612d24b8d2430656447a4b7c5d1058525b6100896b995a32c42948a8c840308042978525197125a6226849f2775259e10e89ba92cb420c83e84712101258e09793b08def1bdc12949619e7e44b24afd02b206a11b4817495d8d6a1ac425a48e39496238a38dc1c30e35256e3a082c7012a1b0c32b88648c5718ac1294957865648ba4a9c6c30d8a094a4a7c625096905d600f8174929b50e425846f5a0ea355c54646e98dd21bd41294945830225124a5c71d0e5e19c2041c2ab01060f1a4a4c6cf0969251e7938f0c91f3180c47c494582fe3e5a4a1d1831fd524f639684b4927705ac1064939803220da49bc1fd03ea077a49ac1cf038e0832498c187096124560ba820c8b9b18f43a185cd0dc22452497c6ed0b3924b624d84b0925701240614927a8c20312492c34b2a01176e3a493970bb6248e45c8272923b16dc0614915917212d2486cdef0bda1a9a485c10f054d241609480289207240c48289b7028a26ba482c13f02822732481c9bd142604f44e949019202411c2f09044920317942f490b691ff2ff45f144db8032136a47ecc6f15620dcc62f48ed82de1462473c5390635239636981a291b706740cc802891b30adc0ce943f262923362f78014918b1d14a18489d80ce018c106468f826a1a3c3fb488f8be22e02443c5031c5d21d6021828e90cf0fb41a983510e461f06054820c8abb1194231862b0ab9015602a88cc8edf015443345cd80aa17323b3c05529191cce02a8b888e5b0154623472980aa3ab2379c0550de51c8e02a8cb28e370154447468980aa2b7a343c055234d195e02a86568bbb01546f045b780aa2fa22cfc0550d0d167602a94348b370154970459980aa52922a0c0551bd114e602a86888a030154a5e412f80aa04ba26ac0550ecd129e02a9456894b)) (q (ReplayFast.packedGroup 6 0x10f64af896108ea11ec88b43e387e617b45768d76870707ac46780911062016c22480271ade1aac040839903e6080c3a6840d0ee202e411b931483d71a6404841e1a9122a52048c3a103d6009c1cf805b089235bc4718d6b141901761468a1680b7016c00f800f0122056434c805b002e007c04884591062044c00781590a0607841e5843d271a345c82e91e700ba075c8f84091887a016c418844b0042007c0488eff070633b49cb8de70dda0f1430f438381ae345c6c78d250df60f8a048c091087a016c41884ab089235bc6b091448123016c418844b003e0e0c77f869909ba02441f14383887a016c41884ab0892112c01383f11ade1c6c3db86ad147e0e0c9bf443d80b620c425584490226112c06d801f004e10f41f6871b073e25ac3618875122a02ac20f48758896112420f8cff06f11c6e7b687b6887b016c41884ab08920e646b7840b119d06761b3819d2999102e34c83a086e3189c230405d88f2112c8f4405b80ba010c02d81130216021422484ab087a1b6c20580d71a2e1a640ac812501020dc2205c05b0216044c02e8085089210f436d80431d0209bc014840b12211b6e021839f07320fb43a6840d04de21d438d81590d56530471c869a887b016c2558449010a0174021811302160fc46b7826f0052102c48c405d88962e1c21e805d00b61b6c6768de68db72e1c21e805d00b60e641f686da970f01746b0805d00b60fc421e86db89421b6c20f4abf9baa1744ac4461f87321a445dc82790d52557430f443d887a017402d8027095612846c8862b12d633b45c38d8f26f62afc1488dc2970f2e546a7496b8d860e641f68a3e91b32f5c541838916d5187e55f8d4f1c060cc45c3443d8d320176225805d00b6022c22484ab087a14041cf80d71ba114066b79144887b17b437d869f0556174433f843d2289024626e86fb27160e8468b8d2480bb137402d81130216112c04580850942024402e83e309ab3bfc34281c3826204b45df831880bb0e7c02e8ddb1a2e3a02048c3f100ba107c1bc858108c5017637c8507025e1bec5c4405b802623644b583ed0c3e010c5cb84590122089c02e805b09aa14040e193a1081a1c5c3a6839f299a0d9a30fc96b07da112422588d91b16187c6f08d55083e0de4787869b119e127436d840e97bb2f6c5ee8525150537a637183c49aab0e7c207874729fa1b941e28d549bc323646c58eff0c3e112c26e869907c53656313846687c70e7c56f937f07c60c9419190b887c72f9435f920b07c648aa4a6c3331bc1187e6c5896b07da009c6ed861f0df236544a6461f87da188430f89531b45376e1cf8da29b1711246b7896b1546362c0f591449b17362c2248d6f12d62a8c2258497093a50e42bd8463083d362e2248d6f12d62a8c22588d9004e17b400986f9287212c43a386fb0dc210340f88d8b1b7b01ec34f4d8b98f6362c2af43799b7a41841bc92089b7b36f423b847920d536f6914847b20cd25ae6de8ddb12d61a64a98496b9b7a376c4b5844b1ac2379e1bb937e9ac33b9c9cb8980870735846cd837d87060df45444de1865647724b5cdbd1bb60e6435684491ade0fc4225802712d637846f1c39907e2127436d4de18962123c36289530c4e154423385550a0e233a4b5cdbd0896107e4b5841e9bb7112c1d08dd19a2e4dfa6e1cc9300c136f6224844b002636f43118d91091e370c6ca85c729de13326e4d151142e47da6e1c3a11a2e47a482e84790df247c26dec44b1b6f1be47034db589d613bc8714db389de138487042fb92060bec37a4da98c46183a6d1c6fb29f936562f686fb0d220aac3898c629b1f47a427790d695cb453c86b832b23b518ae3568ae48c4f189c3154d8b8c4617b43a386950dc21c4c4c64861998621826c4c0b928222f3a6c1c0271db136060228f309acf1bec9c54295852a29a2296c52d0bca359a6bec981073135ee2cc897c9aef1a443cd8c6299c31a5c1884521804e2364418852097e31d343568bf0986b1e2c3ab4c1b8c5a18a44a94af587062a32576c3f10d5a1cb2572c3f1147d1fe6975907886eb33841ba82f90ff126361f8898c957f40dc8a9846f22ad270eabc8d7092d725aca2f906a90c32184129496b88da25aa36dccc308ca118c36d895287c711ec1f1903692d711d4830491b8772388c18f4837830e325c7f0437786ee306a1b8c3711729148605c88370ee10806100891a86e325b4030939d07120dc42908abe86ef30d45f383771511080626e820100c20be44b58aed15e925ae29289c292372b944b582f900c12246448891a9aeb2a5460e8525182935ce6b895791db933fe28e851702da3c3a3ddd52905f61eea5cacb9519fe32441bb8a8c98c71d0463145c58b8a42e25aacb5916aa14a452e4ab5956a482a6b5c2fb0369356e3cd82e6947f17b43768a3e9aaf07cc7894ab5a35609f48a9490d8b7e5542172d4ef00be53b406f82e491b300449df4027895a20c446c890d004e1d3ca4293ed1625009e256890d093e2364985844b0952112441880270e924fb45898670804f0e841eb8897004e2ad26a0cd4106660c9c8794d41a46a0cac8884979a1ca457419591e292731ffc3c0490d91b2189433684ad089220c40098e332a4e24e44868d571ab613344bc8952927312b425488d91062549c33694b512723504719866f08921edc8c382790daa) (q (ReplayFast.packedGroup 6 0xcfc70ac79b2629384617a8a1e95332a645f24bbf8e2e2efa705c02704990d7e1b0835f1c071c5c50e4c5984c20d92507cc59141d2a665c3838d153137ee596838d14a930d639e840101f61ff40f68c34937f26fc3964df9863237be1f8834f0e59133ea5d84ce955714945554a1985fa2862681c7cb1fc2340a6f6c4451add24b6222892c98671fdc2e58c3287670d3c1d982529bd3482c50b915c9ac70fbc18b45dda23a0cac92041db8bba076a047c08f004d290614e802680ef00c403b46d9956e26dc17a8a9887830f041e386d9063526fe0fb85a88a47148c4df4725839629022efcd19142e1c9216fcd630ece0b7c2ef4de7835e06cc8884de385320a347d74cc78722331a6f0c2811419376e14c828d1f5913c60c38d711fc1139e9f884e709e13756019803d1f1d370e15183952a0136de8a9920b05263f3a642cc8528ea31b26d2c329129a45326c7d33718a7314c0928127131d362e6368c9f07a22d0a6c1c353073903b644e835101d935de81b8a1720c135ae12c82a29ac30a040304d5589be481a6a7c2a30741349619f93149a3b456c91382931fad029e0538d90877b0d341a783bd08120832685c42d0fb1342624e8f5c9a073ec41358cd700c6126a582d2ef268e141a32dc65b04a522de07288b6870b2c141c24b818f4a2e02679cbbf0a351ed629787b4989303dc624931e997f003c685465b8e46196a5adc571197d0ef610683bd06f9056e5ad8b4313a6056c5a64cf182d60d9a66fcb310ade3202269c6d309a5330600c8c32997b4c846794cad8e2e32b265ad31f228932b638f872712ed312661d8e1d267d238e814846f221506660cc831910da1d9a0ccc3c7033207f443688e2977f1c7c393872b12ed070e0e1831a972f1dbc25a4b9588de11ec9684b8997ca2ab41c68c6a970f30c46248387153923a60e5891c8e67073c0e3873291cb09b439186d50496025c136826b13321c8c00b801911c91a1e31683bb11d21a1a3e0c9fb016e2c72052c0a50f812ac6558905c970312441064a45813a291256bce3717021af2567ccdf1ef924be49786e10ede22e248cc919159e11e423d927a959f420c23b908095732c5405b89f0951f4e9c70e8c509473422c842928908fa4a124b0ca3912c211dc6844a41829e070402a8028947349ac93d846b24e5270610989c093cf088410b89ae93bf0a943fc49dd8d2a1a7425a4961a4ce11c493149418b6e030248cd26b24ce11f483c47f9928218cc3fc89190e9612ac00989dd0bde388477393970d8e1a9c3128961081e09344c58ed916e22df44ed8b690c8a0ddc10f866693bb1fe448c84ab00262504488874b0952543477386c70b3a1aa4126840f2aba2dc49ea8db6923327741268a690ff212a425587f9081e3b6448c49dd8ff2103c68b8941095212ac24e89271db247a482e8d4f08f239244b5c57d23e125063fc84ab0ff212a42078ed9128209345348919a60a24620d1c019034525063fc84ab12c2103c76c849d089a25043a58e210d8e0ddc4f3800d002e030c9bf4941881e3b6468b91e926fe25048fa496189521fe24afce3d16e9250623b846d018a47c48f6857f26e524665478ab8922b11ac90f49118956249a471c0850635236639d845485d30aec17448af8b3a52c23ddc7bb13f521d6129876f0d71068e00b81a3113920c6019803d1f291d5ea1b87568ff31b6c12691868f7727fc38dc53313651b6e12686da8c074c7c3e585170a32180ca9946db97721a64355806086fb021418e429591b20df414a461f86364d1c6214411959a10046608cf0869344bc20884ed0691155628588ae8a8b40cc19590728a4328e44de852b14810f8e1f185210a4614ac546452195ae149465a43e3997a2b3c2988cac878b2ffc4538c1287630d341d8820c833b007c0ce820c86f71bb4370898c83a3062c2a241c983a20724106405b8556074cab54027804e043c02d4375895a0dec5e742f7839a071410642e58e4e277213cc1b125fd07ae50b90da8227025448882ef1281022eab38a94810b04b4681405b9a3a009e225802707da022c021808500b607ac0858113040309bc0ac4085804e022c2248aa300b6042c08980850db633b20f5c08b0086112402d8085095607ac3db827883d7022c02d81130216021422486db1ade0246255849680b7022c021852100b5009e2258027095607aa013c08b0086016c224802701220b940ac812501020802172c6990123016c0138375074207ac22487b7010a022c02182788117112c04884ab0116024417b805b08920b941f68ced0e9a1b0c05c88cf12a6167434d86e11f8615542a6813287072f842978a8286f702e425c42f785ee0b94045839900b6009c649820085ef0b94045809100b611240138f6d1ade0802172d4ff01171a6404542b7a5d60dec3fc846b20f90a265f08fb31505022e17b809109560214045838304f3009c02d8449230e125c13c84cb047653b49de82e5005216fc15b8c971b4a0a2217bc09109560bda144c28907ad0e0e04884ab073e0bde22487b68123024402d802705ee4e5c77381eb15461d349af83c503ea0b9c3b842f7812207ac207805b004e0bae8c387bb27e507ae6c1805a81230e0c013805b106202440f582eb272250e43a58aa30d8637a43b880b9046e0b8a175c74b00260bac17b89df073210746f1814107c6) (ReplayFast.packedGroup 6 0x425c590852f0d322c620a7c0270ff1015e3118f56804b0544115814f004e056408a8c69268a036c06e890500ae04ac0128bbb11d5015e1ef8152804b00944a885a102f2015c0304179829e009c1158159022a03840958f2701b605e409c89510ab60f2c2d084ad11b10566525814f82a208ac1f684f704de05640a7828e89ef0aac4a885a102a208ac06d80dd01be1e74482812b081a1d3427b839e92a305e4a1c8b7a89ef2eec506417990fa08ac0bc815109ee4c7c1c99391141905e60bc839e829f0aac02bc02702a208ac1f68057029e0e7c3ce874d022a3524206493ba8c255a247acbfb04a505466b3938d07da010c0238f27045631a45ae804b001e055c27e85031325015e0a7815104560fb43ce811500ae02ec49d44f789ee53d244bc3ed07e2225a15ac61b056923665be8b7915f623645bd42ad9a860ab46c242f385560f2c04a895112aa256447a82f30eb517ee2fd8cb293c34bc493384e124e924fe49f89e09ae704bc78748b18af6131c45885a90e3e3f1a3b3c253069e1d9a28ec0311d791106220851c9acb478c7e482932299358e1a9826c961740dc7bd829320d1126e24d8b0b1ae506de10981b684870d4c12148b581ba22d23afc0490ebd35260e98d8e97fb38ac8a24bfb8c5a0b024c8c25306a6248a494c4ad17aa04f467942af980a0abc61347a392520bcc3d145fd8b7e170c4c840c98cd617f40644bf78696070a054c34d015208321d3c721074e5042181c66306052ec62ba89c0950f2a1c5fb853317f5134606e80e1176213425eacbfd16290c3e3268bd5061d33ce2568d4899770fdc0be843c99670b2402c930298bf12aca7f4c518c4e1342627c0b9083d1b0638486c08d8b313c5ba455781ee535c22143f799760fda204c6c51b6d029e08a8379014e381a055c49b0156155c2044c21895a36225fed057163d2fce7e08c1480d708ec035802893372dac7178afa92df266c12945578aae119a308c5bf0c211f76369819a815302a41dc896f06f9090e3ee825280ef090c99c807697bf2f5c5b582f917c5154e2a98c50972b2e5423a92a897ab2fcc1e88b14970b140ca334b0f961e426485b847721652c3e58792b708f24b5a587c47d08f64aca516cde31965270670e8c20937f0fb479393451331259e2568b0e92370834042891a8447088c4b34875844621d410c8a2c8c2b483430a915e927b08444e0491d869e150243ac22312ce2b4a174c3f106e2118c230835305d1214689a847b20651b166ed8f78899b11dc236912887ef402480284751f01081600986c510ea0a7426683f710a224743558ec9040a28fa48ec5ed295e1a7c37d86ed1709214634c84cd0d8a21d40468087053a1a5437686fb0bda004c2248d6f09961abc1ce802910a24fac2068255018a07c40f981f52796557405746af9ade1aba1fbc013099a21d4224866f0cda1b1414e8bfd07ee35bc48e839c87ef020435585ed07ee081449e491d8d8a21d426684490cda0fb4009829d17fa1cd22e3c0c5039e2472266c6c510ea0a74009844917aa1a443a084cd0d861be45ef89bf121a171a5efcd6517ab2f5473c896897ab1b140098c5f092e518471e85850f86243403d80c503ea0e743bf955d1c0d2e162e8868301ee33cc0f9948293f30c9c86a49698bda36f23bfc0b90efe3672470c96913fd21d647085ed10ea36f437c86e10dda1bec2f688e10d8a004c1cb86c30d2211345ea8b9707de2e1243ac8e110ea27e415186c490eb385c34c86e10dda238436283ed07221f0c43a4bd5817236741f9825293f30fc41a98a3e93d3188c7034969a63a30aa4b3c22112cd24be86c894d22a1238636280130c7618f433682a3089a1d0c470844d12d254644bb48e79ac6239a2c4c9ef13d227cc4fc858913f523a65ec8bc117be4a045ea48b9818a011c474455b8aba156a362c0270d89133633684cd11711b1649786910dc21bec36186c50bda1aec009844d172e0fb41f980971a3253cc74a8d2d1d423a1473e8df7064e46ea5cbc72d172d37868f98fb6933b26341cf492f925e0e8232bc6b50cad24be37d892e90eb01ec43a492f925e4e441f6807b0df21b843a38a3f004e113443a899d06a63782497c3ed0cde19b4013892f089926a64d48a589cf312a48a24ccd8b2216542cb8ccc996732cc80d4e77a8c2055a739c8650d4e195a738c04702b139be0fd93b29cdb0a9c15080871cd71c8c1394e6788960a9a6fdc28b053203e48224be59bf62f92731c28d05323e3a729c43314b9392e7cb9111052642fa721cb070a5e293a170c5e505c138d605992749c63001c03e48e391c6441a57bc3f115ed356e31d85cc80af07fc02b478f89c61e3a547d30b151d246e054891a98df34ec6ad42e981c60ba25adc5cf18dd0b7631482dc920b08fc482494f847a253a4acc013095a25623d1c7a300250b8614382e090ff1cec43f499b8e2e266a4cbc111132d1e5e109879695ef1d0c57b45cd8476173202bc1f100ad22fe05188be909b17b4426497b96b625ea152cf5d054938be1e88b6e9c5705440a7802885eb2c3417a8b1e9c472c741e98c049c3b15bc58e4e1b816e27d212ac62504aa50f2585c4f12af220da343c68704a5279e4fd82fd184d21d622684b1092610e443a421d843a279a098c31b063204c49d341959616065216ec2dd272503d612c80f4867f)))) (q (q (ReplayFast.packedGroup 6 0x46c95784f502e603bc204807680ff204c3aa87bf0c8e11b40a590070292237c2f484dd02fa138c957817301de102403f41738dde346430c80c11eb2024c04f80a11d6a2edc29e91d70a1215342d382b312820b1c0b985130b364a849a091be848f237c2f4864708da052c8038031049205240ea911d2416401c01887b1034a1dac145817d1c62091a29ec6190b1a14f431c845b0cba2bea3ffc10f01891e06050932e829738ec0a4c64708e211b495993050c8e11b423892b308ea42cc024851511be191c2389131007611d4859846d2566137427c844b088a4b4c80d92c30236142c0be814b00a61ffc55083310eca1e04342927910d601e40a48b8301de06947ac87f691bf191c238919f0c8e11b446f918c862f07ec0f98203010a0d349d3831691db4e2c67948df91be191a19fd36f0a2e4c7c476851909961c5c38f809f014207cc19f859a9273310c6a848df88ea38ec822414b823600bc0be850b1272052a323c647215618cc5ca93050c66191c8558b95233217a489591990896404c0be8eab2439191e32380c511be4aa423b92cd1b5644ac0ec9293233213bc6824647a43a043c80988df255211dc9668dab176244aa03bc64700ed2ec607785e71be605f4408876d00fe0a2c8cc48df91be44ac282883891bf466441c88df1c764b340d284dd007613e422584452592404c95e811b02fa1e3c28581490ace36e425f48dfa332237c225901291bf17a422292bd00a6031407788df2439236e15588da858b012c74c423d847a0b12104c20918a122e60fb88b8920b1c9c4824875872a009a359c3db1d8d11063598440844721d42d08222927b085c49e487f9dde172e25687308b7f09c42e5823b0b7e38541354221844221fa5c3c2f9186903b61f880ec88234d44208419d87e206725a4ccc7054d1c960238724956b370c15348af8be222ba416c22510590cfe69d833e90e321c455a42df9c260b7a2e8c5d11bf12c861e58da486f717b41bd488b845a23123c8c6fb0e171be4887448981a6062c22881b70f22209c42384890e16222a58fc0a505812c7625680130e861a5441d4b1b80e602dc4ed4b199f162c2c1459044962f0844109821513752c561ce8d6b07412c4606f8c6e817f00ac05f92da961b38fc2a585d102ce1364686812e95f712142584ab980a6237a22bc03f0bca0a3422b952a954b0a4c72d4a9984ea009a528c041298528362468d0e93df092c04b8e5100c6019c49a4735957202dc1e789ee854b12b448a82050c761d0c00982a50dc227743918432854b127c2568205002611344ef82a50cda1814a8c873493933b3c8bb49159ece24546ad43bd83c60ef248ac09704963d9a44bcbb100e51cae23b89148e3b312c66e45df89d6355213bcb491432273a0fbc5df0e3a07dca7d8ee31c02025c68f8e8104ee50ca38ec1f729f6543444b45df83ee009a0ffd47d040907de1f892ef03fe0aac13a871d03ee1cac02380b11b56177c2d48cbf29ea331446741ff9c6e07fc1f681d30b59177e26e85050bbd2696a308c6689af1abc26b49598fd212c24aac0492985223e51e939b144d14e6447869a847314e411c49519dce318a1f4c3e907ca2f9a4a4c27d0a59236e46d93a686830d0493e8afc868304f41a049338e3e1c5c3918d62920b1c5c1a788e691e74e5c7738d7a8e67234439980c491e332b428b48eb8c422522038c00700e2091a46fc28b1c59236655388df2a2109de2fc824f0f561d643d493010bd609dca968ecd158521462f2829308ae391a3dbc5e508ae27b23c5c5e50526014c28e477d8e8e1d0c76c4777aaf645123a5ca99170e0e041bf8aa4858b1e6c1624667a2f211b48bf45c38d2220ea266d487099a446c23891168ad743b423690e88ab72f242b58bca80db0e7403683a089ef109448c44338542009a20dc7270e5e28fc0f343df84ea382a1dec43300e50e36224818285eb1edc4d2428f87da054414742cf811e060a11cc3bd038508662e185bf19821fda0c1c2a70ff105e69a394dd293d056605c94e71b3903ee12580970476338204cc4510ee6209ca05407394a202640398b1d0a661a64590409980e62c742978b1880e701cc58d852b03062c82039c15911e205e4590874b0d5601cc1f9823880e712a458f8179164212ac4e4849d162e190c069859704321aac4798b0d05ea0fac1c68b150e7a03ec57d87c906d20e541678e6108364c8c3338b11100201c403985e10c36058441781ef0fb202643be438d82b21aac3a588f107da08e63f5825282f305e42548b1e82f30f7c58a849d162e0e34321823902f10e36254838d07bf14c43e18b18871b2c7c58a82fd02f312ac4e4415994a205e40ac8531163108e60698219047105661ef8b1f02f229440ac849d162e02e432084ab1392086406987c3162a08e61c682390917199c400877b105e555c08143df94a212a40ac417994a205642548b2114a205e458d81838d32149458c417996421a642848b2114a2056425589c9093a2c5c0698b1f04321c9c3e48369017219040bc818315f60e5c58a873d076e199c8e488010bc220bc245818f2a21060e069821906d2190403a89330eee1dcc3c58827091610b4040815f20b2060a0bcca5102b2127458b87270f920da425589c9163e1cbc9918b15072e031451f8afb20b2055c03a88511f3e112c88e4159963a) (ReplayFast.packedGroup 6 0x25c3b7453d812e1cb2293c0970e5113ee04b86f289e7025c34444e5812e16da252c0970b39122e04b8b5c825f025c09743f9812e0fe2188c097062109be04b826e84a7025c129420d812e083222bd4ad098e3eea20bc097095a004c1fc89dc88134ec404b886d0b3d0fde191833121d10af685c90dd21ca3e4415e8aa487e70f4401643f182624f421f7cf9b18dd0fb604b83191dfe1b5400c82530f36248a1ebc097147d0ede02184e4874b087c17e864301a6122c1db42bfa406417c23d91f684671e6ca084175919a081208cc2e30e86150415f93ec809b10a4026409ba1923e7a03fc07f00ee48ac04d820507bd026e03f80772456487419782750896093404d90e52a3613ec68e860308e641a449588b906a205d204dc07f00ee48ac225824d243a0cbc13a809b163211cc91385d3001a23e404b8fa30de5026e09c915d08963f64018841704660124a3e887f09ba11148e788d12702031490a809b1866069402991e312f2046203fd15d074a482c1eb922b08963f641f683ef1a3a11f44aa807e87df111490a8147244602cc71d807e87db0e94905930521c90f5e1d2920b065e112c12680970c4636a47d1849f0cde3644230944d002e1b4c4c843a584ea009c1d2922b0846081412643a5812e0cbc13a847b08ee41a491389ef01463c0c2a88027049a23e43778252871b41840d691f6865f09d401382808607540498f93ba852f0c9c993402da22242fc1818f970062392ca9587ab0eb21ec43b587a90eaa42fc1818f970062392c01691130bd20a5c883844511b24422181c2970896441a14bd0bf21b2444414b8f97005a444c33184570892442214bd0bf21b20a2c04b802d222623ec50b847b08ee11b488684dd2052443c586910a81e743640478f9701e642fa105c6632a5103ce01691130bd203bc018828b048a1eb43eb80f3058e0c0c88840f381de00b488985e915724424476818121ee12b456190cf2a023ec41ca84ab2a52198c888402d805a4444079832f071a025c079832f21ee1afc86c829701724424226808f1e72562c06288d114a2024c6af8a4521a651849d0910b0962187412d8d2d0bf6176c86740f3812e436415585ef08960124222820b28fa3e5c43f91112212442c14c90d3013618742fd90cf1c7613e48868fdd067e142c6d88c18805b40a41eb8f9721b203e401688e3088a442488880f3217d00b604b902907ae3e5c01690d901f202e4155862322220a641d285ef088a183c88484ad0952318c82789fb0a4e27fa1d2c3a520510f5e814844b074b441c23c870a865f0814883832f221611ac3c8432f895a015a190c04b2a710b7604b8b1e85b70cb4190832f21750b2670d8072857b17a42f2922a855b0a9c1518b49124a16b2142c09705ba23d2141c2bd15ae0b6c6e5424f86364d1c00c89390ea10906327937883ef0d0454681ab949e051453540978356025c12583d708960a8ca7d41bb962e3c844d441ab83ee346401c8241012e06ac0dd8e81050a37dca9587ab0eb237720ddc1ab012e09042fc8d190bc60fc41f68df7007e09f473a41ab837602c40d541bb87e60fbc0dd8edd1a3238cc15641bb812e092c1f883ed074a06ec15183988377090404b8283049e37d416483f710de4c040dd8aba87ef025c1d28241050617e468c83f107da30b41ce424f874a0fc41f6839d012e09042fc8d19049e1eac3ac828318590e962048241012e0a0c1d28e651ada380422482c907ed10261b483d687ef23dc02c8ed687af025c1258433074b025c12589de8483090477e83ef0e5e025c12583d7057e0fcc1d243d7812e0fbc1f983d72a2e0e96a798ea11cf60e9476143d79c0a3462120c2410162346423c8e050dfe3d8a120cea1012e0fbc1f994f31b2e3b0c71b8e7b05922f0c5e241b1836201ca0fbc241035707dc0d543b18dc61bbc391431f817252120d9c4f928c506c60d89113206a06cc89943139386325a15ac48d26c906c615a81b1035a42d215ad08f035e4a6a159d0332262379c0394249a24244c43c390e282f70f5c1fb817b0879091e38186c0839f11ec81141c3804e3e420b9c4b509921cb4380414d81664a5a0a5c149260a052c222844b201a05f48c885e91d5648520a5c4452245052603f9044828f34d4279842b001e004455f40778c8e11b423a80772132237c03fc5e900fe4c14819407f889611147c590a302fa014c58c851c80ef191c23688df0292052c03b80110056011c88e807f008250a4803407f9a3217a4199832b06624a1c92092690d0a533477f913f075e0d348eb898f028d01de323846d029634640a488df0bd201dc03f911d00760ccc1958331250e490493487810d0a475c0a3811102120df41d881c2828f1a140ec8f59299a1fdc1d18871115901fe0ea807e80ef191c23688df0296052403b85e9028e043c062920b23ae026c68c85e90c3207540ec911d250e00ec18985c72702092492087a90d0a1efc15a8c8b074646fc1ab831e828f043c0098d19014216d4a1281a5038e073c88e84a5007600a412481170f521ec43aa8785028e053422492a102fe14949a09269148246fa03bc64708da052c68c8149048e01dc88e807f98a6221a03bc24711be17a4323846d0296401c01882490f5a21ec3d8876b0f52052403f85e9200e00c412487ad10f61ec43c287a910261d543df817d2a76)) (q (ReplayFast.packedGroup 6 0x33a452182271a5632e2028c02108961114425805109ba13fc27c80711a0234bc69c9545024501c603884c100f3551c79440718b2616446e68ddf04fa15e440c40519096111422592db0e521114015885300a20a1c03c8f351de205f414985e506661474038889a80f309f440e876d00a605f443580791bf60a4c75142878a2a004400684450b22389470784c10f1e09f4029817d09da386440e8e1f176e228c3b686ef0a9a37b403e8275050e16dc6f84051888a014470784c109da1bf470f4051888a014440e827d1e6a05f42f28eab1d21014628a8011001a11142c8876d29663cd4260878f00a605f42768f5b10d601447b28bb71146153413a8e570dde37b42db4a3f89da1302429c445089635146838d2f1c8a20743d995371a29212e01584450896212c96d8729035a214c37e8d2290a706b442986fd1de1214e0be827d00a620743b68fe290971114225802b0e5206bc70f8d3f1e5e3d94149817d0982051432f47299a0237346f28da707ab179455243a399c612746654037909610aa010c02b006e00ac0108445089234a44bb82919c8e3822010c4451c1211143d483d51e0e123414887bf1c9a39a401083a318b619ee37c8f1c87470e8ca688eb1064e131637e8eea804311141ea8f071e22008425dc47d1e39008624685ed1e9a3924010819f0dc21bb472f86830a221ca2148c59717b100de01b8059a60a3c0201bd30507aa3c1c25d803712de3c7201bcf171c8a20743d985e11c1200dc02c8e831c820a445208ed287ab11d42398f1d0df23c42091ce4504fa3512015c1231aa600ac9828d78805729ac51f8d7f0cf600ac6c684c50846048c6a985970b2616546ac8251100e204c41983d5097a12fc6b485b900125344582845b29ba4c7c6c3848d199515e6429857894d728fc6bf802b1b1a13140918d530b2616542c884491b3233ec44f8807101a20cc42183d50a6a35a435d823f25de055c65f8d21263e51845fe467b9ab2048c6a9887d0a0600ac6c684c50b2e164c2ca85eb007e109c403881310660f5425e84bf1ad216e400494d108b6055c36a94bb15ce361a015c1231aa613f426285930b2253dc0ab802b034a35642f58427101a214c33d85791b25131609184c51aa528fe0918d53147e131627584e11b2613146c64a3f947e1d5440382511ab128fe7228d988cf7048c6a984c58d0619ec6c3846d147d048633e8121098929162f1842693df178caa4953e824727bc6c985950b2213b40918d79007a36642f18427128220346bf88430a6e05f42248cfa93df27bc6bc81238896111467d8f751b3235646bf82931c8a05f409149ef89de27bc6bc8a4519f611246bf8d991283250473f4a4593de35e42ca859102fa14dc421880d1be6179c51fc6f91b4127be225844519f613046bf49c3888a3732260c5950b2205f4260827c9353461479749a59e0e186422d4963814602844b149999bd6265e2368dd2932300cc01e8d0092ab165c2ca85910a6e20fc4218755101a25524c7c5970b2233342638cc8840f165c2ca8206930711d423d8f0692fb0a647454977888a3c5a4b7c6230c263d5a4b1ce692ab63c1a4aacaf30861254e3368ad892a32efca604941a656391249ac4a11815248e2c985911349246e2e580a112560814ac580c50c260a9caa946138b2e1644254849f181509f62cb85952a4901662fb85970b2a09f402c82450c2610da448d17508f645fa3c1c21f0f051076448841d058e149a47bc7eb04a523d631e88f38c76176a478d2df089923b60c5879691c7113c33548af95c653945ac45278a4e22bc04a8bc916ea0fd40478c5f0d221a5c3cd87f90d8616d41cc83110dca1b541328de0915f149c04a8bc9215a023c3e988af0ca609741fa88651d7d237e3608eda915f097445788d98d8603ea457c259183d076e4578abd06d62aba0c9c2250326043c0ed48af86fe0dcc62e452797922ffc11580df115a149c457822b01be534c01381150e9a10341d3936311a3103460b9555119b15442db48af8456037ca698027022a1d3420683a726c600342db8982915b080402180470229149e5ff8527271a54d2293c0df0456023c08a84a1271651dc37e86fb26ca20e4266416d8d5619649ac84391fc205b4293869a913b0cac97a488784c2097c264872e90ff54d415e4871877a21b605c93151b39218612e83ee905b4404813847321f90eb69a783ad03122d5a32fcdaf0062197a3c8cba5175e2e6c78d89e2812f025c5864317812e0c5a0b9c09702e50cfe04b833e8403025c1004785812e2542399c0970e65029604b80a48f03025c478476f812e23ca3b3c0970ecd02a604b80a88473025c11c4751812e35ca121c09704851cbe04b89908e5b025c4b743b3812e0eca394c097172d1c9604b891a8d0f025c34341db812e076a385c0970e49196e04b865a8333025c0cc46ff812e2e0237bc09712691bce04b88ae86fb025c1be41a3812e068a374c0971b29021604b80848393025c0e446c1812e20b2344c0971835193e04b896285ef025c17b4647812e2182313c0970c4d0dc604b83708c87025c6bd461d812e1ba2301c09718ed17ee04b89768bb7025c63145d3812e1bda2e6c097132d031e04b80c68b8f025c4c745b7812e25f22dac09712a5167e04b89988b3b025c6ad459b812e17322a8c0971139015604b80548a83) (q (ReplayFast.packedGroup 6 0x444084812f0956013c26e827d1d6a2edc2a785130b8d013e250898f2ab100260108927000637340109559001237ac5068873018900260018dcd2ab2001c0048ccd131e131c275846d00e100260018dcd091a265a003c003000e373422480071bca001c68089911bb213840278009030236fa004c5930b2a227c4039301106612fc09081171b763bfc19c834b044d001e05080070042011c2cb85930b2a3d6c2708dab04a222cc4038813106612fc25e81210012045c2dc8ec526664cdc22d94d1197a4d547a441238b2a16444208250809f16542c884e1009e14da050c0071c49013e2c98595107e210c419880d097a16bc2134007800e013c00184491c1d013e003800308923ca4270803980ba3a42003c0210b2616540038d3909c2341c1288807106612fc0908117009e346a003c5e30066001c2138807106600e401085930b2a386425f8121022e37f4027ce7129a20a1c77f40398bc600cc21394b31021001e01084e1086d000e2ca8003000e013c0918755100e00e469c8f5b113e22141498e18807309ec050820702fe1be401c800684f7013c00384ef098225046a2417f809e001c4c881230eaa201c0bf85e304fa109a0bfc04f02fd081e02780071322048c3aa880709ba13d421385e302ff37946a28a3f1ec9028613f8020809f000c21680210b2e1654020817f04f63d6c6f28683021e13f49da812b002635bc2208207086210bc72b804f0be600a413980a11a4a02e47514441804209ec0bf8e251bca000c7ad80070eaa201c128918509d63d9213dc0071c8a1d54403817f0006008413d8dd91c32094421bc4eb1b563d5213dc0071c8a1d54403817f04f6137427e82511b4d09ee0bf827b00420104a7a8da684f7001c7228755100e05fc12884eb112a377c03886f908da0084aa58f6882ff001c27789411c4a001c27789410bd609444aa880702fe1d5477282071482395a003c00700423c5c72288171042258c13d8f391a5109ee00380211e2e39140018f0b04f646146e3881d0eda014c4be886a84f7001c0018f0b00423c4413d8d29147e371c13fc04729ed09ee0038f171c8a008440b882112c63ce2038c0211ba6025c6ef40398042025c8c28998805700c413d8244800f112c2f8800300424c1496f84dd09f237642608d388007000c010800709ba137c271802b260a36ac78840078006001c41a88150072001c41a88150896048a01cce451e2d001e00185970b261654a9f8121097e12f400381170b6619cc21b881d10321d8c42185950b2214d401c80711b8e36ec6f2844b0d7e34046df8eff0fee0ce4113cc2f1b5901c62828eb125de0a1ca684039804239c4015c0211072371a001c5970b261654270802b097e12f4001827e8057165c2ca88350eba2054406842f086216ac579402180e21534262802b004200e42cb85930b2a138411384bf097a09fe00385af04fe10c2113c0210a9a131403884e1005600e42cb8595106a1d7440a880d1c1a10ba038c54d098a12ec22080710b4e11bc11380211bb213bc4a08f5a8a9b12ec22080710b4e11bc010802b0df2153423d8f5e8a9b110437c8227004200ac2a6847b1bd5153622086f908920084015954708f63532262c4bb088201c42d3846f044e00ac01080391b9a3ca427789ef1e6911be2a581670ea1110622084ba84fb13bc2758dde80e3164c2c884c504fa2d8c2cb8cd100561284038427d805615e405b802108f609f42628227084616542c8857f08de1534521457f8b2e164449a4579805600842c884c508f6165c5a8859516be09f411384230a9b12ec37c84390a9637ac79d957512823dba13ec4c5005609f4256849f08df165c2c88b51016e28da13ec46f00ae09f2262c4c504fa089c26286fb03c5131637c8227004200ac2c985910b0611ec6f5858b09de336a237c021005611bc23c8f42844f089c25dc021005611bc23d84791e9e1be47a144578e8a500c0ab4227844e11064b7827c80a322c438b80508747145c7018518844f089c9cf8021005611ec37c802b004200e47af8ecb1ede048427093d31489089e010802b0b2a164497794d1050e089c9cf86f928f2003c1d1848d093a1f1466a847b09c23d7a1d1c55308ca4c2c37e9446844f4bbca68828728f2003c11384d71e9a09f6010802b08f611e47b442278b2616542c894dd044e123424e827c850f165c2c985950b22140c27e94dd263e0e8a13ec7c519c5089e2cb85930b2a4c7c6654071816e2922028c71508ad008602884410df23c740158051004201c413e84c5088210e44c18cff0d56162c0158051004209f414384410b261644113858319b5089e01580510042371c14384410b2616441138cef0a622bc2220c05100e2131425080130056008413e8f1119d64d64220867f08e63c1caae84ba898b0a1c26286130961131601080510b220a1c2cb8dc7011e2b6c0be8d28850f00ac010805128c209f66e3827d093a12ac0398597016e27ca13ec5970b2209f45a881af035a1314788427d894216443e04071805616542c8807104fa2d7c66684a1016e290a13ec5970b2a12ac24e8b4f016e28d2038c5970b261654038827d093a15fc665427d8b2616542c8858319c501c602880211e225184038422789c63c2c2a589830cf501c62b181e3079600ac38885930b2a16446718ccd032e11f424f84a103ba) (ReplayFast.packedGroup 6 0x21cc54583f913ba1dda058c0a11dcd029e05080b928c20a9c05383790e321c9c2f886c7088e06cc28b8496814f360405840a1809e028434e8b1d0e32261a050c0a7014202e41bc9461009e029c0f383cb137202841b480b90c824e3428a800f011a330c151887304960904a4085890ab6333c4bd40a781421c64393804f271a51842c1858b06e202c4798930500222edc05340b18b061c9c38c8371189d029e37e856306d202e40098c4f1e6217c404683c50962111434585c5057a52bc4a68288814302e402794610142158c2c186fd1b5609042d1873328d60c5c04e88e881431c84393804f00264e34a3089b90142194c3f1895b073a3afc12c8041229633c499f8cb4814302840278dc08143079c0e681c50e4e013c9c694610c96105c010839d0142112428040a185463ccc27280ec813f027c5759152813f00fc01d90da813b24bc59089f92171022e2a0844c80fb436c86f846d21cd01b64f6903c80d751ac65f94b480cb1ed45f0405b88762a0a027c04f021202ec0878225271a016c34c806503a6070413782ab188e1c2c2a8806d13bd019602d86950d3201ac032804f021202ec05e8225271a041c1be807d073a0e84045820d05ee06441559467188e097c678408ba71a016c34c807d073a013c03280bb017a12b4868816b06aa1bc437285cf0baa34ec79b825280fb013c087890b0ff101ae0278109044a12b402d80650176043c9c686fb00ae1a64155946910e6311c03e806b0e1601e203ec44500f301b40c1406b844a51a425683d700d61adc63d406b821e0e740c1405b809e043c256805b07ae25a4361818280b708940278109115a019405e810f271a145402d823f00ba2374035837707322b94490406b8bb208fc11d80f70c9e0d2448b405b80ca08941ee804f021202ec05e810f095a4e3402d816b041a0bdc0c887ef0836519ca668cf1158201ac13480fb00d9016e02780bd0a2a019411283dd021222b405d84ad271a01e43a086970d22016c0cb8191038a1fbc45f84d928ce05cc380828304ce133481e830d066647cc47f84e680b71a4434b804f0212089403288ad021e4e340ef86e500b501e605e851528ee0e741b7896100e312849b24065809e042405d80bd28c207642c586f7055605bc8a2938d009e043c0ec80bd055602ec08486f702d608940e386e30d2e1a4402dc183073216d4151879b0595013e02d86fd009e08940478f27260a077202dc04f08964c144a3404fa71a518402785830b16016c76d816701be1be4256841f17e60abc2978cf280b7016c02781d70556162c013810b0325013e9c6806500ba016c2569461011e3b6c06f80dd01b60abc6798e2b009d01960478edb044a0384053405b80b626540478f2680bb1e8c04a405b895a4e342c1858b011e3b6c79380df02ce2e8420f8cf311fe2fcc0a0843c809f14bc5f94039809e00e429789fa807300e426e805b1eda53fa02dc03909ba016c1ca94fe80b712b4027852f16f6309c17c8c0480b312b405c8bdf004623fa027c039152626cc0278f6d0f8d013e2568a9501722a2467982f9004629a201cc4dd009e00e402c8a930ae626cc0d284ad152a009c04588cb05f22164544879304564d14a9a839f016206f43a683cb08190166027803909ba02e4013852f13f612b461382f905de30145e6822b28224d141cf8d5f0e9a103411b8a03119d013e027852f027e13740d280b902ae2f842988c29072e388c01683e10daa16d2027ca930ae613741b489b3095a2a5439d88cb10c6200c54187e115120e5ca7f403994d214bc5bd4021800e1d2434b84ad0026170a004c4e123f9001e003869928f9001e2568205000e009c2ce89de800f00242258006801312b49c0866d000e0104ac58d25040a2802003c66d05460a9c2cd86210b69000e00180211c49000e01080031a8a001c00484ef02fa048a010c003000e0024277802102fa341c02e8d148043001c00484ef007a16542c888411489000e2248003000e00242778e0f00723cd2004c007000600840048f010092112c28a8d2f09f201e2004c445000e00842cb8593089225dc694802f02fa00242e085ed1e3a38241498e470f521ec4409876b00fa0ad400289a48013111400384491a52551c785817d12ee00842ca85910012013c783848d26e6152c78884ed0a6e21143d982908013001caa38f0b0d0605f42ca85911046210c29b853b09ba0022027c0212ab639a40278f1d12363a2a027c97d000e551c785868302fa165c2c985950b221864238845b1e22001427a886b0ed2210c29d80098d761a7a003c003000e00244e18dc68013002401081cb009d002600380210012028c4918eba80130024027c97f004100260048021008e165c2c881d303aa0aac38594f7040211147858f11092a137c22b8cc88013000c02c40078042001c004804709fa016c03280710042011c27e8683276a013c009812b1a4200a2038c02109fa1a0c9da80030146139428991851e5e11ac791406584524fd202dc02109fa04ac032805b03964b72032c02109fa1a0c9da804f002604ac71c80470006027445b8029131e019427589a880b7008427e8683276a013c023805b013e0704060405b804213f434193b5000616441068513230a3cbc2758c12809f04ac02393f500b607040e58c470f3a05c41064009800e000c0108dcd0012))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc047804f024600a45828c57075e0f6c18a812102de25741a786b705ca05c469885bd019105c66968dd082df1bec04781230dfa00a405080dc82431bf403c86fb011e00a462b83af160a1a74342805f0c020d6406e40c988be31ea03cc6fd0df605fc06480b900f2023c091837880f30324393868500f205fc226818309260484151816f069a3c4c342807903060324393817f089a124c09082a302de1bf4a4a9439189a45120b7d4f107b60e6a090c34b0d1e4eec779851a819301e437886e501ba03240c1834f135a1d9a064c02701ba03241a781208193023c091804f076e1a1403c86fd28ee53c418d817907b6007c2129535073a05ba03cc17f0dfa1bc437d86e50d0a08fc34b80c90b3203742da92ef29e20c6c9a381790d4e0ebc1ed801f003218c403c84c31cd901e62cc898b0c8601e2064c6fb0de21a5c11f86850dca1bf40bf804f10761c4c3cd81710192055c49c8349032211340c093bb026a0cbc5ba41918d0a44fc37e86fb0de21a5c11f86e502fe20ec3cd80c902ba3b9c0b8808f10ea048ca788ce51d6e04ca0c0c31b00324d1c77984b3047e11342a084b5049e4c64318417f8d0a1bf437886fb0dca17c4014817f1f4e0c6a0bfc08f280a12b4342869f047e16643cd80c9263e04d43fc834b1ac104d634f86ad072a2ee2064c135267e135c06484d882e31a141d78cf7003e08f20b7c467105901e61a486c480531a14014831900f2037437886e50ece0d6405340798dfa17c4342802900f208fc389804f096250e41f0416b88e611f480a412fa4ee49bc7fc878f220904a65338a5907022952057cfcb23de435c3c791ea80f31a142f886f1047e20ea014c0290022145403c80dd0d0a00a418a83db0de21b9434c844b088a132c35c8723015d01e63428029062a00441ed85f10de208fc39383ed00f2112c057c39d13bd01e634c85148053048c37e804f025e02e40148699058a54d4873902308fa438a014c12907b61a142f8823f025e1c4c18d80af0d3e12c42258e3d085211140fa8079005104be342831b0de203741d983590257112c4ef41298d0a0c6c05783db075e17c489f86fd0de21b94027823f0d9a166406e81b306b60b940ae816708c608342518230815f0ebc2f881230d0a44fc37886e5047e003c094872306b212d406e830b0c4e02ba094c00f07b617c437886e50d0a08fc09485410d6a181c36687130a2a112c09586990546355a094c23f0d0a1b9437885f1075e20ec25a800f024644fc0948631015f02bc38981f5025712c471e85148253189c225834f0305048e02780c482430d641504117895a004c36640958a2a004475a405f858e02543cd404fa8c24e34027801300be009c3fc839907421b0c3a086990d2e1a4408b812104a60c4436888cf278a09941f74121a71a017c01387f90742001c02780130d1651844ac4117a71a017c01387f90742001c02780130d16518436a89590b6901ae1978060800f1bec37086ed0df2017c0278013271a001c0f192ed022e0e641d0898115da1a644ad88651a4201ac8de94d129ad045e02f814e800f017c01387f900be17b4376938d07320e8457680070c7d017e02f804f271a048c08b812902424c140e58047040208140b5412182520484091811700be1bec027938d28c204ac097842529fe0a94436828921ae479c199914e825f1b8437680070c5639b2095c1290246045ca35805f009e4e34a30812b0bda04bc00382a50d3d04be2f686fb0dda21b40ff8699051202742e8863e8253048c02f86fb0df2013c09441218246017c37d86f9009e0484094c203117224da090c123022e017c37d86f9009e004c9fe931502421f8c0e580470401048e02f86fb0df24b9409181290e4e4c54027805f0df21bec0f192e50252048c9c6867f0e4e17b437086ed025e05ac34f8d2105421664735416b8df20a9434c850510da109402b8be8825f1c9c37686c30de60812094d461025204ae348869529fd04a602f86e10dda094c29e86fb0df2078c091946b29a24bb42f6804f00264e34a3084b50bfe0a8415194d7073a541434c84b3119d048e02f86fb0df24bb40f185ed009e004c31281230d0a4bbc094894f06f6257416285ff040a0d92091c05f0c4a1bec37086ed009e004c99a82550586048c12987e3197d048e31285ed0e4e19fc430894e824317b449b8ad92629045e02f85ed0dc21bb40278013271a52dc1a186251ce64cd4342894f04ba195c7e24111a3ca457c19590e68007000ca37410f80061e7a085c0030f41041e00181ee81f7000c3b040dd8de21b94129405f81ba1a649c694610f12518402f80dd0d3254a49c6842501f6013c08389fb02160e94605410ba8c20a2424b938d084a10e461e86af073a2fb499a956523b5041e06e869928c24e34212805f01f6013c24b94132a52041c29995131849041e11184111002217c4d9860d152103ee02f80dd0d32013c9c6946114da54a407d82fd0e36279a07dd38d01ba1a6402f804f14da5184760405f80be26aa076d1f123ea11dc8f440dd81ba017c027946129fe004c2da87eb119d0376a3094ff01831d0405ec5bb119d02c615382a30b6a360a050c0b906f1017e050805e814f10cc4ef40a1809e004c32a865113ba1fa4a3094fe80bf02c405082a1054e017c053804f0e321c8439187270026518452882410962) (ReplayFast.packedGroup 6 0x10a429c8d9a81f700e45bd95410073005c01c83db002e018c01c80fb18564e44a2840fb802e018c05c80fb1da20e7c48e851e81f70f6c00b4039807201760278072807300e40d280c500720174254801700c62a1c00b8063093e125ca7f893d004e03ec2ba811913fe2a5c60780b700ea034c7c480ff0b021dcc3c68c2481f706241f3893d034a2a4c3e089fb181601d406980ff0ee61dd407d879302c205dc5f681b727c6270208cc1890e6e14cc4d9870d07a22a0a02eca95007227f400b806300ea27f43b880170172046498a82e7192e54a4207939110ce340c60680d300b9046600b80cb2a5201765fc818927220f2c4fe8213016e03fc3ba87932ac6538a01cc4ad034e12b454a801700c63d4a00bc0270ff20e8400b84ad179e0b1c077802700ba259c11687f906ea308416c8edb00e600e434c852680bb005c01387f91842017434486bc80bb009c3fc80b90b6a005c01387f906ea30841df85c706a20e6200bc77d1db234b402e80b90ce218ec31e801715ee09944ae8118802f005c1cd814e802f3b6402e80b911ea1a2a006c275004e0a0400b8275004e1d341ef8403036205d40d087210b6e23340069555268a09020d0c17504ea1d3400b83df080606f40d880270df64fb425889bf074e037c0d0825282eb09d43a6801707be100c0ba85a9009e147c37588c5034616da0dec1b10f960f6c41b41b1809e23920bac68d17162332033c6c301ba1a4434b879a802f018c3a68275081a4fac0fa8017065e019c05588891d7609c495385be815753c404e406791de09d4197874d05561b0c03385ed0a7a176c390895b19ad019e3a6840d03e609d419787cb01020aac03385ff19ae194c3498bdc80cf1d34206832f002e08ac9c88671096209d43e5883713d62f4c5418bc111522f8a00bc74d081a07c413a832f00ce09b413585c9002e006416083c080cf09d4197874d081a07c40f4806704e200641e0849911ce4eca033c32f0e9a1b5439140638e9a09d40138063065e08ec03380b902ea340c3e5824d015610340f881f504561dc40c388370c5e129c0d884b50432126a0d8c32f04ea1f2c05c86a90d0e126a055c7cb0172100c1ed883704da167c49985c903fa02aa0bac0b90d5a03741e44067893e018e3a68175045610340de839304ea009c19789bf0362018c03382f7297d05d613a8027050209d43a68175037a0e4c0e084b1045e50e49c88771004e0ec4979898904e208340e4800d0032222405c8d2501360ed417d857b0345070613a8b5b27da09b419741bd84ea009c714409b9cc6026a0d8c5b7074e09aa0d0c71f126623e400688d082eb09d40138e290726068413a890d017201ec197826d131206040ba41a1895a19b400982050bde23ca0cec387195506661b58a84832f1b8c3778252832b22641258bf083271a9c27d41918f7a48320c0c5cb282105fe34d86831f8505e622685f111e105c66da84ed21b505be0278ee08263189c15a412d84a61b5c37440f382fa1472070d021219611d486240c98cce45d2063c17d113902a60f181b0814b00c462a40a1832a107a048c6970d221e6c4c04085987603f203eca1918890166014938b00b21a5c047808480b300a49c5868500b207c40f9822d00fa1b5418e83191b9e007c58894490c0605c40424083827a0f4c016407d8106024402c81f103e6180c03e80292716013c256823f010a1a6434485b502ae54d4739922d01720af2048c05903e207cc301802927161d04042d2e31a9d020e02c81f103e6180c116802927161a14098834b02e2353a03ec05903e607c401486f90dda1b842e583c729a21d9c2e3807c80b300a425686850152016437686e10b9604b40cc8def19cd01f605c83bc80b31a1401480a109aa0df41a686d5041a0ee402c8083004d0166014868501420df426a834d041a013c0d08bf7069e067436a8085014a02a411f8f27266e0164063871303ce11a403e95350d3213d428d8090818f028426a868506fa1b545fb8029271626046a74059809e02141a6820d1e4e4cdc039938b0172016467989290472260401687451c460f4c2fa40a183fa029402780290d0a032409893a70696534406380a10d320e54a9a832f133600b2050d33f01c2036c0fe80a11325031e34281fd005203249d3831d0022013c10180c68193080c052868501520b742798689021200a49c580c8814b1a1405280a99622037c5fb40a580524e2c34280f301523bcc1ce8725014a1d043618284815303cc0b78049069a08fc27989a3015105be079834d014a0d3c027832100524e2c25680a9050a1d040b740f380520c5c02780f30092031a0b8c6991892233a079c04f00521a14098834b06424e2c256816f0d3221d41ca9535065e3c9c0798b71274e19320b7c0290d0a1a7c0d984ff077a4c7c71e8a9e825b08fc38980e1047104863a28d2681930e7401480a10266128454740a18d0a1a7c27a931f012100a603c86990d3a1a1437e86f10df61b9411f80a129e20c6c58283af07b6006401482331cd60e7405340a180f21a6437e86f10df61a1405083db292a50e462b812d005227dc9c7834b088a0cbc53040a1819202843fc840b00f102860648685227e028409194ab053e0d5c2e340a181920284a558e668143013c1f080790d321bf437886fb09ee02841d940c980f21a6434e86fd0df6)) (q (ReplayFast.packedGroup 6 0x528c1e5938a8197005c5b88295114d002e2c680ef00e62dec58d80c500161cdc34c8b7e80172dec26e80ef16f2062c10b890f1226005c2b190a90b4a216c42b885910ba20f4423882525f6040c08094d5019607b406780d1019a207c5b98b690cb207bc2278fe10272120c0fe811b0016204444f8665093e2df20fec42d03f904e6216844f0ac604e40fec5470e12143c21c8b76827318cc09c890f1226046c24f806f125a32ec15841ef842e169442c882510ae211c0c590a909ba074423f84810236179c3a941e9801a0e620f3c5f905c1077e0ab8903005a27c44f581d787a601ca0e6c38903ad01360ef804c837f0f440e640a583be06fa042c4f50109025627c8094807f00fc05241b38be206ca0efc02319e507760d2873483b34cb417441d784362e1a0e9c56f0911068e85b8149161d06063c7907a82cb013c1f04151942e050e2778036826f177c91084e1241104b60b293f8823f299c1bf8b4a814703a400b804300960a8c051802309fa1284181844c8147028c0218017054e044c58a825b037e3674299814282271a6407440e7802a3672051c0e70086028a073c04b02a2039c102831e81cf039c00a822f2722044c07394390029039e073822f272250e4089ce3d29f1039e00b839702a2038e470881b2a51037e247812c817f1aa45dc40ad88963722038c13d00e501b6011801701720e743bf82591e8a1adc07182e304a618b4038404da92e2a5200ac023002e0054a4784b1023e3d9c1024015802a005c05c825904ba23641ce40158e8e005c05c84a5009a1bec2f6840d05da07d412e8014809b02e400b839701ce1d1c1c8802300da0bb452087bb01721d1c20681f5262a005c176825d009e008c69d80c5037a013400782bb015a3aec4ee95350a2a10f2026c01701721d1c176825d081a07cc0f883f5009e008c69d82c7009a2774a9a8157206640d481080bf0cc6352a026c7470b821b44a3b81a304a61a945c284f5009a04da036c6fd07b61b940278023002e0e5c05c94850f7603140de806d192e24c2036c1330be206cc2ac88970226082c85a4023858e005c13a80b901de060401184b901be504402781d303ae290402c839d07ea08ac9c59345051e147c17f86fd192e1f543af87ab099a2ed403641d78fa6005a0e9c017017212e412e94111a76023c153868910c907360c4949883970cac7c841c982fa439a0e3c017240107060168a4d06620c948b1410b82161f3416941bd816e01ca0dbc017054a45120dac15715de00da0d8d53502ae00da0d3c1572a6a109401b41a3a9e2132401488548343240c57782fd0de9063e02f931482ef00fc6ea403b807a00eca9e40518b0a05dc71e81f32796029c25580130d3a132409080290d3212a40f887c30e8a5184028849d031e35bc35b932506ce3d1422483a104860ab20c7c36f073a24649b9896082ef161422284f9074501462bd805082eb41d40a7c1570059046600b83bc822701dc96b4105846a4daa074c04f02ad03963078621088a3e8c6d486f9014e041408984b1125a3f840fe80e501d2501c4958119029e005c027832f16360e14833414f9f46183c31084451b523f840748f6702331bb43974113820a183c31085d500f61cc47d1844b0bda0464119811307ae1bec9c580b08227044c499861d27150466082860f0c423e8c7b38d67022735f41d041058896060a07fc4450886222428340a78956029c10285ef0952013c39889530df2004c48685ef11d61d1412980c5287216a40f881f501fe1bec43886990de503fe06285ef08563c640088871120a16b207dc9e90c7d029ea3080a70956103c3a286f9018a16a42ce873103ea060c02b886d0896381a061d43907390116068810527fe516201bc037220a42f42f4804521f2112c07d4045808a441401bc6f9006d028e1538016808b028c4188f9522060114405887b10121d642f390d70cc637142d88638814718cc089407187760b0a01bc0ff006e409c8808e6708f243e201bd101006e43e4038803721f2440402780c508d6128468790fc80e311dc8824037a20200dc87e844b1f2a440c238910528fa01c440e87b31c8e42f2038c44521f6112c7ca958d09f243fa01bd103088a028c87d80371caa118c882848508963e5469b8755023100de0518049018601c42229103009212b425084ab21ae343c9b291050b82198c96f80370d3206d2038c5d500e2004a08cc86f1cb2435a089c44b21f2023c882847b204e010423694c321f903fe00b90d6808b179c21384dd008a43e423d846d08ee409c87e9101012e175a022c515217a01142f480fb9f2a111487d8aa5220500e60c7958c802f005c07d80630072197408981191b3602e43a680fe8233005c07d8063004e1fe41c98b6d16d604645b7830714d205841b4874d017208bc9c885a9079623145bc949b0fea1fb41a286a10ba5046600b80fb00c604645bd83db2721046600b80fb00c61d3401c865d022602e42d08d9b01ff1aac47b40fb8072197407d82eb004e1fe400b938b007202e400b80ff2ace03ec08c954d16fd046601c956701f60bbc5e6853317a103fe25c941101be219c1cf40fb81f6005c9c8840f01720e7c197835301b903ee00b8b7f045e29a4298895e807303ec01c84a916f903ee01c801716fa29a4256874f01722dec07d814f0a5e2dd43388205088a) (q (ReplayFast.packedGroup 6 0x12843a6840d00ae12ac0988699040a087410c814104450866047820719da1134a69822b0e9a10349b187cb065e1a6410c843f0d8604c4084802500ae230436081f704471bf4266421d865e31d2102c4ad16fa12ac2938a75174a2eb4001864501b2081210cd4d304564d8c0478207089a1f2c19784ab1b35085e1248f9c842312b4066420ba2ae0a4c7e94207859e17c422284ab011e013c103842909f21a6424b931f0a320e7c63482a311420cfa103c5f1088a12ac04792df18d2080ca7f41c983923f6a102c73b2389080e04088ce84030e0456e419d833a2e220aac155187e38440aa8ca2836f246402b8919056e188c00982031c9217b405382010da618fc3c28953156219bc2fd81b68407246415b8623093e3d5a100c0130c4647a400b80b90bda176c053863f03d30a94a7f41c3895a008c47f40eb81d645fa094c331064643d200ac015002d047e5f28129070e047a0d4c69f28ee1a0c3c041958a4627120c9c891207105b62928531148d03fe0ab80fe82c7235c09f8141166500ee01d90c082c33e641958fde820f013c2c6409789ea025a080c18704e5018e080804f00c62d54080804f151a06a44fa8063020e055c0b0813d0fbd05865468163072e14a40b08ba882c700dc5468aa30a5232641b68c7e820f055c54680cd16b2320c09e816d006e2bd41b68bad19360eac5e4871d0c8a0654641815716b22a3409e816d006e2bd45d6836d19360eac5e480d107d633540b187cf020e06242038ca480c7013c0ab89f502022a340318b59190604f40b6803715ea07fc5d6416d827a0e5c0b08bac80c727d40808a8d009e06a43a680cd0326070c3838b0300c601d40f48bc902da2d349a98773104e1f642168fe7010107a63a685bb072e0e4c5818829166d070e0c989f5009e055c546870716ea009c066806300ea05847e681ad04f1064e4fa804f07b6070c0ff81931605070e5fa80cd0e760f2c0c4870c832709d43a685bb072607a20b0c063038504065469461081e0da41cb8393002e0b244fa819320b22dd45f5810102c21d5a0e1c075038507fe1cb958283c306241bf821507a6058418384af07fa1c0c3828487037d064e2c78a8c80c7018c20e414983c2064c48a8148802b0e5c00a41fd8cd650741f041f9803e24120c9c1e10326005c32e8027029211140fc8003244e456c7eb8851242507e62ce832e83df07a41cf41938cde1b9c31e863b00ae004c4a981931339067e0cf846483db28b468e41e181ca05220d5c6d5061d06a649e821d14fd064e31e863b032506960ab8903006d038e117935e802b005407141719b6a05c49044191866a1cac0c84175842a15a43d7407d84ee01f44ec4155940a31041788a228293015c1024009801247da036c66300d903fe4a2894280af015c167407b868206aa02bc5cb00b21bec37083c30df2013c04784ad0942039448683d700ae1134034807b297e04e422185111b6101ee04784ad0df61be403d890d055603fc793884c81ff128425683d7011e039422680690dc21bec37c841b0b6a4e2c03d8059073a03fc1a986b709b6155a07fc08f095a039422686e10df61be420d85b509424e2c486804f12d20e7498f80fe827319dc2e641258c8a07e2086c149216d03d651e89d30ad228ea066ca9501ea033420940f5824a2a5407a891f180d03d608681a501ea27f40de812506d2305454a80cd183a01b42948c27093a1de4a1c8c0d0796158c2bd80d311da308a07ac4ab01e9049660a80f5024a1a8c4fe4125821a069403681bd0f8612746038c0d01a61e0c39c8138821b04340668d74821b01cc0868c2b0b0e03d607a8c26821b03345c840f583c2033654a80cd2a5203d434c8c1481eb0434066d46117c603d46138d3d019a03d6028815700e604f4255806d13fa031405ec1bd204501b605c8017017a309c092815517c603d41c88a95180e06a460e86b7009e075c3a2825300da1b546ce83e10d4605d20d4ca9502aa14ac61540f5817a309c20781a902aa30ac092801701ea2e420d4c4ab1b39055605e8c27002e04941ca8e20824b02f4613946102aa4e446038125152a2f8c0eb869902e9049605e8c2702aa4e441ce812482ab02f4613946100e62fbc00b8155180e0c241ed8a9518562f8c5fc833d1055055605e8c2728c20fd41f086d507ea04941ce80b90b69049654a80bd184e04940288c1d0a5604e634c8c2a824b02f4613840f180e2fbc1b9804f00e6305409f803701464fd40aa8125182a14c46ba84b3185502f605e85a1019b1a64a9440bd8b42005c60a8571270e033409c874d017904e66038efb027103361b48397019a301a09cc0cd01df013c067c57500e503365f18ed5009e075a065c38b0c160d1c200870f1125000e02780cb16f603342b785770ac6033c53c8bab042212a43e1805109562ef45ce8bb3093a279417e83e502c62e9c05b80d31e3606a400140cf9116033c53a89b109521f0c05b8a7d14e2029c24e82d114e60f2c78d40cfa872231425480a703e21274168815d0796033c028869909fa2dfc68b83a1006e14ac09e8b8c819f278c05b8790819b032c2b18b07149e2bf424e84ab287212a458089c715fe2c241bf83a4819716842ba838f0d3228ba005c00b16f629a42c08a9a801701cc5bd82170ac62de40c5800b13b629a42568b7d110221643c980cb16d6) (ReplayFast.packedGroup 6 0x362a03ac699009e1b940a7869900c6013c04180750fe21fec36a86e5017605d4402837f1519020e03a87f10ff61b54372869900c6013c2548157037605d406682870e7a00b40d0808880eb1a5c11986d10da61b5437286e30d921a64031804f0e82020c147815702ea0a1c0168269037e0eb41828325095207ac0ab802d0342093c8f385a903e60e5443a827303ee042c302807502f2394a0f5c7e71579018e05e80628107013c34c86d50dca020c0bac15703d5020e027869902ae344c2d0869704661b4c36a86e50d921c7c3a0873f050e09841b483fd1002217c148817501062b82148c699009e08fc5aa426182ae00b413483ad037e09845958abc84d32b1c09e8b3c84c30c141b0826104d21dba147ccb116b2055c0418ae2850f0f341e98b3c837f06fca4d8b568507013c2978283050e15c49cd4287879a0f4c52b4285879a0f4c1bf8a568507013c2978a55155215cca8f408f9662023c632409184260242003c00726b5015e02b93ee8433218410c428183c60aca06fc0df0c8d09e612c8278807f00fc57c41fb8526197a0c3cbc926d2329a07dc2390349029e05380e580ae1be402780c5030e03942f680fa830f052402b813b0e62061c6d1824282ff1aac040823f03f6157c0bf41778d021b7410c403f82160a64067403b82ee00fc01d427f9f3a2a9489041eb95de362c016401d803a23fa03ec1eb2171007600e807c835300743dd4013802606a200ac01d0029039e00e80e6834b00740d24063803a018a0efc01d03bd03d600e80f482b300740ac40df8026037a0d0c01d0341019e009806684fb004c4a8427b803a21b213cc013110d01fe00e807e84ef007458d41bb803a06ea0b9c01302e509ce0098a7684e3007444741dd803a0772137c0130f0109b600e893e84d700745054267803a283a0adc01d02b5099600e86d884bf0074642425b8026277208ec01d02390956009898c849f00744814249803a3bba121c01d1b39090600e9380847f004c3f5423d80261a9a11dc013133d08e600e8a30846f004c3894235803a4be20f2c01303c908ce00984c8846300744de422f803a284a116c01d142108ae00e8a14845300744db4227803a276a112c01d138d088e00e89b2843b00744f8421b803a287a10cc0130969084600e89ca841300745034207803a2892102c01d146507a600e89d2838f007450d41c5803a289a0e1c01d1441070600e89d4835700744da419d803a27320cac01d139d05ee00e89ae82df00744eb416d803a26ea0aac01d1451053600e89d0827700742584139803a28aa009c01d002504c60d5870082532e241bf819c815f45140539145093a168420781310252112c2229305012a02ba094c12926fd04c61f1801d023a39e417e80cc825347d48f4856108ee25ac9b9411d8a4205b408e412392ca11f4669411d832a26f2075c957025203aa03ec07d141205540a283f2801300246e4410b82163fec08e80e52005047606785e102163fec0658f7f1f9a198c7d5828d2a6e1eac3ac84451d9e3ff2085c0cb1efe11e423d8fff0df2400a084c01d298503be195802c81bb1bf41bc40db895a004c02b868a817b12b400980570d16015c3a1811d02de12b400984a90f76013c4d5864b0c9227740ab95350179031600e80c481af076c5468c9106da31b2067c0d724ba052494e80cf01b64c1406b925d02924a7403b80dd005a112c80080cf088a4a340a3814c81bb033c06b925d0292037494e40e580ae039206ec47d2531035e0e380d70275036e23d928681af112c94380cb211a036c225928701ae1be494c40db88f64a7206bc479019f4234065c01d0245024605b9472811f08541e7808881170fac0854059816e047a02bc057004e05244a580a703d1015e0a487f902920a9a02ac1c105b600dc199832922c100963618196804730c454e813d164500760458023009e015400e80cf114d007602a801d009e1a640ab808b004a015c10384ab0176042406b802d00b21b0c37e83e101ba133406587f280ab12ac0458055003a013c34c808b0046023c0eb837f27361d6c2b88a5c811f0094255801d009e022c0118057040e023c039804f05e60da434c81570e821d6c1e5830f03562a0c38084cf08761664048918b0b4605ea065d18b0dbd007610880db0116008c077813107f61fec9b6808b0e7a128401180250956023c5498c0b1852086c0658b7b1d7e0a8c00e8bcc826303bc04584ab009e04260eb8be081df036c045802301de229a06dc08b00460094255804f1912047c3ad81d70511035e0ab80370177058c457408b804a12ac602802515120094045852f0d322ffa045c0250be9008e01281c3095a01342558023055e013c5ea808b0a6614bc604869917e5022e1bf8c9480ab2f841bf8a92804b035c06d8025040e12ac047844d271601545a4839f07b64f1424b4055880a023c103844d094208ac08a8109074e022c02a88b508860f6c05d85430a26131c09c40bb80460b1c10385270dfa05c202acd3b0456071402a80bb07fe237c9dd4115809e25fa06dc08f040e1134115808f268a04547938c69004a015c10380db083e2d2400b40db81b608ac245846508c61344a3b938b0dfa5112012cced0e9a1b0c115808f004a045410494d3040e015c00b841e804b33b436194d304564d8c0478207089a1f2c1978025085a)))) (q (q (ReplayFast.packedGroup 6 0x8ac0ff813518e614fc1d2406380ae2a0a02dc0570d221a5c010811700be08dc027857d00b629541148265156e2ab40418ab280b71bf49c880570d221a5c0108117046e1c9c027805b00c6067459a8b2f01160e92031c01b0a4a1a4434b8021022e015c02f88ff0afa1c9c37e8699009e04fc035806303bd01ae34b8691046e2f62031c09103a61dcc6438c8d104e342c7e1405b8afa015c34b8691004208dc34c804f15de31c46358b2d03a608b202bc6910d2e008402f82370c821c9c00d804f00b606ec03583d3028a0f44031857d00ea149402b82090272081c0aa821b07d6062c22880d9010a146c0af91ae80af006c0a283d30d2e1a4401082370e4e1bf402b808f010a0224654408f803605141e986970d22008411b87270dfa074c02b8cb7010a022628d89391cdd01d6565816d03a62b42031c06b07a20f4c027805b03761a4434b8021022e017c37e856300c601d456a40638d3201ac1e9805b12da013c0ab86910d2e008408b805f0dfa006c2978985055e018c5cf813507e2187c31480fd047609ba03acad302da2a7446988d5158a1cec04c406b80b6013c34c81570d221a5c010811700be08dc37e856300362f54031806b0112023c03a8a59117622f40bd8a6314a604b414140758a5e2d1c4c2816f164e0dfc09a80751cc1023e532852f16cd0226027801b0d2e1a440108237022e016c34c86fd0df2055c02f8bd500c601ac35d857d265a022459f8b6516a62ca448486f5120e02142289127225a4f5c16a84b700ee178430d8dd68113013c2be86910d2e008402f811717aa06ec11b87270116022410881c1029a065472e88a51599022634b8691004208dc027805f022e2f5434c81570dfa006c0448a5b16822c940a083cd1cc200dc59d82a9072a0fc2045c3690f910226027857d0dfa158c3488699074a06d45a28b23072a114494093d7167201d615483f080d72df457f8cfd16020e94112406384ea1c9c5dc832f07320d2c04e405b80421c9c00d804f17720e5c02d80631c861a4434b80211546017c3938bb9072e335c19740638dfa4e4202dc6fd27220f440108aa30d221a5c02f872717720e5c66b801b00b6187c035832f00c501ae07e955f2b0d018e537852f1731016e0108aa30d221a5c02f87270d322ee41cb8cd700d5008637e86e30b6a23bc34c86e30e82094c3558599004216d400d804f036223f402d8aaa8043013c0eb802080af0f4465081d31939008634b86e30e82094c11e86ab0b321be437e801b0d221a64027830f07e20aa431782b92aee05640398bc707d208740dd8be71802300c06881690316043c04588490ad9006e02b874100361a64031859901ae1a6402b801b0e82013c01082530d5616d4047815716aa00dc09e8a8c80431a6403180570036029c3a082530d5616d42cc808f009e01d404487010b5200a40ed81f102ae00dc05b802103422b9205bc1b70a2a025424e80eb001e05742318122811301d434c80570036029c3a085b50b32023c02786fd03ae076c06281a516c241dc22580b701fe297203ac0570e82006c2da85990d32018c02780d70369006e34c86910d2e045c06680630036071411b8ca700be2fcc0278b4300ea158c0448773104e502c2278187085a015c0bf819b0ade32ba044c0630122071200dc69900c6013c03a8563017606ec34b8691046e029c02b87410e0200a41e5805f022e2fcc0668bc90e4e023c39e80890ff64db400d81e9040a08c49ee944b04960aa42d481f103e650bc1b381c303c2071a00dc69900ea158c34b8691014e015c3a087010796045c066805f1792034400d86970d2208dc05380570e8201d42b1870107961a6408b80cd00c6013c5a6815b08fa3c6a05dc6970d2208dc05380570e8201d42b1870107961a64031805f022e2fcc0668bc90c821c9c047804f10f202ec07a812503d2034423e942281eb0f2c2b19419100220bc5dc814f01ea0814a2c844f03f9053e1b494190ff64db4400877b0ffa1f9433480d12846213c44c81af03ce0cda05dc6990d221a5c08b80cd182601d42b1806300be2f2411b804f038a1594653850d28161f64227842d02fe1f7203ac69900c61a4434b805f022e2fcc0668bc900ea02ec0a78c13084209c20a7c0bb00ea1a6403186910d2e017c08b8bf3019a2f2411b814f038a329c10980d102ea040c3cb87730312062c4138c9f195e502c2be88e282eb1a64031814f038a02dc05d414f817601d434c80630d221a5c02f811717e603345e48237009e0854a0c88010ff61e649b6814f040a512c1548157049e00b40dc93d900520614a1781c2829f02ec03a86990d221a5c08b80cd00c6017c5f994191192200205dc0750d32018c348869700be045c5f980cd046e013c0f48b43169a056c10f873d01120ea478d40758d321a4434b8117019a08dc0478063009e01d40f48b43169a0e941bf8a5c813308842d2407587961a6403186910d2e017c08b8bf3019a2f2411b80a7011e013c1e989731b1625d40e28ca7013201d46094099838a0b440418cae811f1a645ed40838132024203ac2211195015e34c8063009e1b543698075166208bc6328c6d00ae320c25480cd04be1cf404788010f32337c1e7818929c5015e34c806300ea31b40278b310daa31941e786d3190208bc2b48e4f00ae033203ac6d50d32018c0278075050e) (ReplayFast.packedGroup 6 0xcbc00582a1054600546c08056801b01740cb857d0b4e059c006848d00d2154c106400d817a001c37e857d1ae2059c9c8827b00ba0b8c0068d81093a01bc197804f018a06ec227804500ae0a82006c0110899001e37786e30e46001c2c0858509fe02f409d848d000613c417a4007817a1bbc371872300ba065c37e800328ee003c006813b091a1244033800700ea01dc1ac831280ef02f437e805d0dde1b8c391800328ee003c006813b091a1244033800700ea0c4c05e800d0276123402e86e300061bbc357872c80eb1bbc3718723032e1bf437c84cf262a01d4a7e806306a63bd400a887e80eb02f406280cd046a0c3c15f4067820e0036001947700ba065c37787a50dc61c8c2be85a71ae21184006855106ba040202ec0bd091e019c3f9400f8be23cc40f2800f01bd015e520832f00ae01dc02e4057829201d4197806300f20afc027800300e601ec5ba827700ad01ee0278073010e0234a7f88db272245040ee805780ae408a03cc14901b901de0a4837900c6137403e8d77035a1bf4056407582920282031c115009e018c0ab40678afa04ea031c50500c6052427e8503009e0de40a48133091a052409980a31d76054c093855c80cb05245da832f048a1ea49808a17054637a47e791ab00ca2522031c4fd0a061414027806708b23aec09380630292264c24e801480cf1414226406382920de2029c05309de00448304053961635dc008c06700f6360498280cb00ee004485c90231f2211d472390df0f5211140a3875521ba5634870401180f63cc40088d81019601dc2f0807900fe01d423a808100c6051c7ea805302fa0a4c28e406388ea018c7e9805301e502068ac8f0f22ad01fe06587db00f63cc40088475088a4844787920e80f301ec27f8d81019601dc2f086330236138c222807f22aa418c7e88d9f052647e4063807915bd01fe271811b00ea02cc7d28d9f0dfa042a03acf7b00ea40da03bc07b029641a403b814724464c146c090e501663f6203dc0cb0c6601ec81b81a3088a418c9829023089601d47bd407b88fa456c913844524264c142258fd715d21e2a03ac17d0f1501ae21d8198802b02f400a80e680cf029c0154047817a04ea019c0bd1dbd00ae019920d0056112c7ed4033a2be00ac7ed8033004e541413a88fb244900ae0199305005500ce019804700563f6a032ceaf185d00ce873915f0066019c023915f24563f6c0fd806480cf011c0e44065888a485a023c44b21ce4834277802704ea439c211915f0c2a00ce19981110052480a015d20d22be17ac01590e71be620443d9915f0bd600cc03792ab048900ae01580471b560642023c047021100ae906915f0bd641ac20f837900ca094440887b310fa480c14b802b0f7247948d88d4723e90196270939f2449018e03f84750415011600b822716e601145b440618dfa51dc0cf405fa32602cc8ce405b8286000202cc8ab1cb1012e0948b8904022b2a024c14b254100c602c82388043009c0024001804200148f4917524d20a34053926b0cc63a24934844924c217dc76787b710de21dc01b87550f6654ac00084350a12142c72f92648043112c002c05f1f5209347fb85e900b63fb40188fbf00423df402493050a2a00dc22284f913da3fbc7f987b70f5210542fb850b0cc2198c3df8755159210d49a0842f0cf219d400287d11bfd00860108ff6806300c401082491ef90086018805b1fda3cc401040318062016c7f6804b006e11143db8fee80b7016c02fc0a71ff1016e211805b1fda017c23b8ff480bf3fb42368ff1012e3fcc7d48fed049a23ea02dc633159d00c63318fca804311f47fa401d88fa10ac982844509f200dc71a926c80374afc23992c4801b1e9437f957f0419000e02d81830006008405386b3154650e4089801b0e820e5c00b800d0e0208fc0558064801b000c1cb801700b62a8c089801b0d32013c3a086bb0dca019c608800d00f63e4485c90e5219a00c429640038226008400d80030dca007400b8119110605c200ec697000608cc36a86e500b6044c06d802100361a6402782a304ba007403a92df0779000e001805b0d32017c03082a705462ad41ca85b51aba080a030c05f0042016c05387410e0200a4001811300361a6400b8063014e0e643ca806103da0cbc7d884ed0579018e02d86da80bf008402d80a70e821c0403381828007008402d80a70226036c00d874100c61c040018171002e090c03382a68007008402d80a70e82018c3808029093a16a40f981f10d221a5c34c844525be1454040800f012a1574001805f02ca2c4ca17400384a616d4058824d002e000ca404063814e044c01086910d2e013c39086e50daa1b4406283bd023208640ac405b80b63b9c010805b0d221a5c08b805f00361a64027815700c601ac03ac24302e101ae34c950280c70e5c013405b8d32540c02d85b5009e1a640ab802100361a6411f84d30691016e010801b0d221a64649805b002e540c09b93b502e1016e02780c501b61a4434b869917721ab405f80a70042006c0278741011a055c02d94390b5207d428a8171026606849e38037031e09b202dc6990181008601086fd009e1a640ab95350059015e277838c80431a4434b8021022e017c11b86fd00361a64027805700b60194031852f0456058c6478c7d186e01ac5c781cd115231cc1e48c6080d7)) (q (ReplayFast.packedGroup 6 0x78c038804c80130004014800d00360524031800904ea0cbc01f93750666026c15e40098046006c0318685001a006401480011ad60a8c9a38ef3001200549c892e309663422004c0090666436c6d9807c805b198c03d40198082006c00c80450059006600d80630082005c00d800100760194a97801919b1011626e834b0bfa010e00194ae8083006c00082a3124a113201ec1ef004500d61a5802c8037006c018c0010ff1006e1538001819600c4000800d153201bc00d80632a0a00141968323089648cc47d9230803700c4000800d00aa02740a48d4100da02a46c0801a806300040068a9900de00c4021947900c6029c26e8505000a285c19691f7251201b40674031889600c2019c3bd015201b414040318036013c3ff401b801a000400d806f000a015c017c0070029002e00181b28003112c000806300022a640058a1709ba03a2005c001149600a4006806f000a0c8c053833a80030004003804f0015000601480a7001a01bc00280eb00020c8c198847b0ad611dc812804121e10006006806f07ee000200dc32d003500b619780238006001c8c3401f803e001c5e6401f800630e45e8401d859a2a2200dc3310059004e03b8013000e2a4a009c04f0b42088c023801300e62a442108a8100062a5c00e845d091a125ca7f869d04f9004e03982230c1a21644128857108e06f42b38a5f0e76062c8548013118e230c5408003152e007422781d108fe13a400d401d8b42011c7f0843907b1006e31a86370316183442b884710b622342b3873b08da00f4213854903a2201c36588690f4e035430482468027088c0de860d10b21e4c229873b0316159c8548825018a168407284830902108c227800d06663dc2005c3690dfa002a006c00707062f6c34c82888017031400a8082800b008400240078016169c49d80070006006ca3081a7081e001e006801b28c2001c06280a72a6a10f2006c00b0dfa111400d800328c2001c9c8839d1ade112c05380c503be06f4006807500a50036070811d037a2404086902d154a3dca003c0070017029c005800300361d14a30870128ce184436781730be24e4409880c51471002e05380032872002c00d8745093a003406183a128ee09641a986e500890036001943928c2002c0628745093a006c1ce85a903e651dc01480f706ce09cc39385f102661184985846500c22e4c00f807e8017000c006800b00521d14071835f06dd00360059461018a04ac0db400b80061d1424e800b0036003400e80e306dd003600d85f1088a50e4009836f015d002e3a28a1d001600a41b1400b8d621ab4005800d003617c434f400d80361274006801da8ee25849b281b6801b1d140718d1680171ab4125801b28c20964005840f01f606ec3a5803301a2003c32288990f9e1dec018810280171d14071801d0be2096400d9461004600dc076800d001605140344023803639da00ec6ad0d621a7c00dd4610b0a000c34e849d1c7a1f0c053820f03e6006c1b4836f0472345c018804b003a2f5c01186e500520d7c53d836304960964393874b00ba0b5c3b9947280471f0c001801b1a2e0dbc1b48e3d03e6029c34e85850242519c62c8232803b127400187c30036012c11c80d328c200c401980a70b0a508c1e5946500b5006e00e801b01960144a3085850e8a12740538e3d03e2008c72f8003018607cc34e8133005e007c63d86d305a2117c014825b04aa17fc139402f893a029c2c281332616014471e80030f860e8406181f5198652e403380808047141c4bf8ebb1325006e00187c3003a1d142c280c31c7a07c424e94610b4213e4ac280cb09f211142258505014e006c011802f021a3dcc818902d00b20042017c47d042d008e8659135224a0f547d0401b89f211142258003074209d4053869d09ba008c00d90a521621e3c7c6401b8672006c80e900f203205ac2aa837106a63ef200dc17d00be006c059878b25a9006e963801b016a15741b881f92499008e222844b08460e8413a8023006a11d423e802f010a012495d92c10bc215741b884610832046c049801f120a0d4c30b80f1238619f4082408588fa02cc9698787002100be19c900b202e40442aa837106a63ee2011c275067204340118f891f0e3e0c23885551f0a3ddc3f98278804700bc011909f21421064238909d0aba0dc49858093003e24141a9905520e2413475c4023805e05f42f0833919f217dc3c787650eda42bc3aa930110ee11c467a8c2f1cb23b3c85382d503b2008c1d281aa803b029c34e85850b42008400280850a0a111421484f9006e04bc488801d030241fa042c58528c203140db405b823e31e414283cf15510086010808500de000454c81508043008413a806f0002021401b803d00b6029c8bf85e7084e20243ac914f22fa112433189c8804301bc0104085804e01bc000805b04ea285c0378001010a029c2118193019211dc0c6917a810b016c0378001014e45fc0138275142d016e037805b0002138426e8423014e541493b89e12a0a01bc000815703aa11ec83f404180822e8a041c01106f205244d3408180220de203fc0bd081101ee05e8b7c80f302f4073406d817a01b203bc0bd0199013605e804c80eb02f40d04069817a2f52033c0bd04d5017605e8266808b02f432d400f817a090a006c0bd17e5002e05e88fe800f00340278007018a) (q (ReplayFast.packedGroup 5 0x1cc9af83cb0dfa04f40f881f308aa51146124005800600345498c29009e0e1c039813d000a0054031802e800b00dc0028115004a03e401a40018002005c14a802500c6000400b802700520104017400180020024003807880130004007800d0542006400e80a700410006008802d029200ac0198023006600b4004839d0672000401784ef006209d414e8449003e095c00d4009805a0524000802b0bc209d435d803b08961114014801b0072002c004403b829200ac00085e1006600ec011c11508f6008a01dc033000200bc04f84ef148a20243ac8aa700361124018c041005100b605380210006109200ec06b003900860028021004a00c401d829b054e00b2007c2c7001d0006000915c807700048be4035800240e2019c00122a500c6000917e805f000485c402980023e92012c001229d008e0009036803f000489b401b8002455200cc259003d00268ac800180360024006806300010026012802280030004145828d0031000600480010066359414981ca804b000415380630062032c0068025029200242ee802f08f600a2019c00912f100c603180cb001a0524012802f0bd2002400c8979005203e455c814a805f0024131402980121512012c0250292018c018402580c6032c13a8001005e00eca9587ad0fae1ec4407802507ea17940a4800d001200cc2268b49058e0c0417f866312e200a46f992fc8067000401d952b0f62203c2f280091a2200ac23d803d1ef500be37e8025287200ca012c025022a00bc0a48031801a002404e803500da00c201ac32701dd00c60049237066643d2012c063005e00040a4800d00120274007806d017202a40128ebe805f018c0658275000200d401d952b0f62203c0a4800d005e00c40148a4508f613bc7b9402f84ea000401a803b2a561ec4407800d0bca0524017803d801234440158df3039d00d603180cb02ca00342f88001054600f412e8177006a0cac01f80b90b6a3afa01ac0770292002400080350052198c7e440358292010c01a817d0099010e00490d5008305f4009403d801a0524000800f007a0cac0208f90807b0024000803d1f91010622286fd0bca2a940a48001205a449423e827e807f05240008445057900f637e8009007a00d40be80a4806b002401a90f4807b00ac82d847d23c100d60789024806300240008160805300240008d32803300240008e268013002400087f90052002600c800900020a9c01893910067005400840318032000415389a10546101420183db05bd006600c8031006a0e62014c0350079006600082a7054600641208cd880330034014800900020a9c0a485f1260a010c27f83bd0066) (ReplayFast.packedGroup 1 0x38001000606a2000c013001a000400a804f00c601cc09e802e800301dc00080050e76000c0068533092e53fc027874729fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34774 : (runProg 6 (evenMask 217) (s34774,get4 s34774 0) p34774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h116 h122 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z6836 u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),(R Z4799 u90 90),(R (R Z7519 u88 88) u116 116),(R u79 Z750 79)⟩,⟨Z1631,(R (R Z5367 u22 22) u86 86),Z1631,Z1631⟩,⟨(R u113 Z2634 113),(R Z6186 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3826,Z6978,(R Z167 u36 36)⟩,⟨Z976,(R (R (R Z4937 u22 22) u76 76) u86 86),Z7689,Z976⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5567 u90 90),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6354 u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z376 u40 40),Z4166,Z7114,(R Z376 u40 40)⟩,⟨(R Z1204 u22 22),Z5065,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2180,Z5959,Z2180,Z2180⟩,⟨(R u126 Z3227 126),Z6535,(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R u44 Z585 44),Z4636,(R Z7238 u82 82),(R u44 Z585 44)⟩,⟨Z1407,Z5211,Z1407,Z1407⟩,⟨(R u126 Z2380 126),Z6068,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,Z6721,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R Z6884 u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4842,(R Z7553 u88 88),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5408 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6220 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,Z7005,(R u65 Z226 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4962 u76 76),(R Z7738 u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5658,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z3018,(R (R Z6390 u88 88) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4258 u22 22) u86 86) u90 90),Z7141,(R u1 Z426 1)⟩,⟨Z1289,(R (R Z5086 u22 22) u86 86),Z1289,Z1289⟩,⟨(R u44 Z2243 44),Z5986,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3254 127),Z6570,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4688,(R Z7288 u82 82),(R u79 Z660 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5265,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2454,Z6095,Z2454,Z2454⟩,⟨Z3463,Z6746,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3726,(R Z6909 u82 82),(R u65 Z62 65)⟩,⟨(R Z885 u22 22),Z4887,(R Z7594 u116 116),(R Z885 u22 22)⟩,⟨Z1808,Z5451,Z1808,Z1808⟩,⟨Z2806,Z6255,Z2806,Z2806⟩⟩,⟨⟨(R Z295 u102 102),(R Z4054 u76 76),(R Z7043 u82 82),(R Z295 u102 102)⟩,⟨(R Z1072 u86 86),(R Z4987 u76 76),Z7783,(R Z1072 u86 86)⟩,⟨Z2107,Z5747,Z2107,Z2107⟩,⟨(R Z3093 u58 58),Z6436,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z475,(R (R Z4302 u22 22) u86 86),(R Z7184 u82 82),Z475⟩,⟨Z1362,Z5140,Z1362,Z1362⟩,⟨Z2302,Z6016,Z2302,Z2302⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6608,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z702,(R Z4747 u76 76),Z7360,Z702⟩,⟨Z1494,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6126,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3519,Z6783,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R Z6949 u88 88),(R u65 Z118 65)⟩,⟨Z952,(R Z4916 u76 76),Z7643,Z952⟩,⟨(R Z1918 u102 102),(R Z5517 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2870,(R Z6296 u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z335 79),(R Z4100 u76 76),(R Z7089 u88 88),(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),(R Z5037 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2138 44),Z5850,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u126 (R u122 Z3208 122) 126),Z6480,(R u126 (R u122 Z3208 122) 126),(R u126 (R u122 Z3208 122) 126)⟩⟩,⟨⟨(R u15 Z518 15),Z4444,(R Z7215 u82 82),(R u15 Z518 15)⟩,⟨Z1389,Z5180,Z1389,Z1389⟩,⟨Z2347,Z6042,Z2347,Z2347⟩,⟨Z3327,Z6668,Z3327,Z3327⟩⟩,⟨⟨Z721,Z4773,(R Z7497 u88 88),Z721⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5336 u22 22) u86 86) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),Z6156,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3563,Z6810,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,Z6846,(R u1 Z12 1)⟩,⟨(R u79 Z754 79),Z4806,(R Z7527 u88 88),(R u79 Z754 79)⟩,⟨(R Z1654 u88 88),(R (R Z5371 u22 22) u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2652,(R Z6195 u82 82),Z2652,Z2652⟩⟩,⟨⟨Z179,Z3832,Z6986,Z179⟩,⟨Z981,(R (R (R Z4941 u22 22) u76 76) u86 86),Z7695,Z981⟩,⟨(R Z2001 u40 40),(R Z5573 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6362 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4179,Z7119,(R u104 Z383 104)⟩,⟨Z1239,Z5070,Z1239,Z1239⟩,⟨Z2189,(R Z5964 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3237 63),Z6540,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4652,(R Z7249 u82 82),(R u15 Z621 15)⟩,⟨Z1411,(R Z5224 u90 90),Z1411,Z1411⟩,⟨(R u126 Z2390 126),Z6072,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3432,Z6727,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z6890,(R u65 Z34 65)⟩,⟨(R u79 Z788 79),Z4853,(R Z7562 u88 88),(R u79 Z788 79)⟩,⟨(R u100 Z1753 100),(R (R Z5413 u22 22) u86 86),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2739 113),(R Z6226 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3976 u76 76),Z7012,(R u65 Z237 65)⟩,⟨Z1023,(R (R Z4967 u76 76) u90 90),(R Z7745 u116 116),Z1023⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5726,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z3049 127),Z6406,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4270 u22 22) u86 86),Z7148,(R u65 Z440 65)⟩,⟨Z1294,Z5099,Z1294,Z1294⟩,⟨(R u44 Z2249 44),Z5991,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3258 127),Z6579,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z681,Z4714,(R Z7309 u88 88),Z681⟩,⟨Z1465,Z5292,Z1465,Z1465⟩,⟨(R Z2503 u108 108),(R Z6104 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3488,(R Z6752 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R Z6918 u88 88),(R u65 Z68 65)⟩,⟨(R Z889 u22 22),Z4894,Z7601,(R Z889 u22 22)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5462,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2834 127),Z6262,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R Z4060 u22 22) u76 76) u86 86),(R (R Z7050 u82 82) u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨Z1130,(R Z4996 u76 76),(R Z7805 u116 116),Z1130⟩,⟨Z2112,Z5819,Z2112,Z2112⟩,⟨Z3124,Z6442,Z3124,Z3124⟩⟩,⟨⟨Z481,Z4344,(R (R Z7199 u82 82) u116 116),Z481⟩,⟨Z1367,Z5145,Z1367,Z1367⟩,⟨Z2319,Z6021,Z2319,Z2319⟩,⟨(R u127 Z3295 127),(R Z6619 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z707,(R (R Z4752 u22 22) u86 86),(R Z7392 u116 116),Z707⟩,⟨Z1499,(R (R Z5320 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6132,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3525,(R Z6793 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R (R Z6956 u88 88) u116 116),(R u65 Z129 65)⟩,⟨Z963,(R (R (R Z4921 u22 22) u76 76) u86 86),(R Z7649 u116 116),Z963⟩,⟨Z1923,(R Z5529 u90 90),Z1923,Z1923⟩,⟨(R Z2884 u40 40),Z6311,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4112 u76 76),Z7097,(R u79 Z344 79)⟩,⟨Z1181,(R Z5042 u76 76),Z1181,Z1181⟩,⟨Z2145,Z5857,Z2145,Z2145⟩,⟨(R u126 Z3212 126),Z6494,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u15 Z531 15),Z4482,(R Z7219 u82 82),(R u15 Z531 15)⟩,⟨Z1394,(R (R Z5193 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2352,Z6051,Z2352,Z2352⟩,⟨Z3355,Z6695,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4784 u22 22) u86 86),(R Z7502 u88 88),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5344 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6162,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3572,Z6816,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z6859,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R Z4815 u90 90),(R Z7533 u88 88),(R u15 Z759 15)⟩,⟨Z1659,(R (R Z5397 u22 22) u86 86),Z1659,Z1659⟩,⟨(R Z2671 u36 36),(R Z6200 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z188 u76 76),Z3863,Z6992,(R Z188 u76 76)⟩,⟨Z985,(R (R (R Z4947 u22 22) u76 76) u86 86),Z7708,Z985⟩,⟨(R u104 Z2007 104),Z5601,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u126 (R u122 Z2992 122) 126),(R Z6367 u88 88),(R u126 (R u122 Z2992 122) 126),(R u126 (R u122 Z2992 122) 126)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4190 u22 22) u86 86),(R Z7125 u116 116),(R u104 Z394 104)⟩,⟨Z1259,(R (R Z5075 u22 22) u86 86),Z1259,Z1259⟩,⟨Z2229,Z5972,Z2229,Z2229⟩,⟨(R u63 Z3244 63),Z6555,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4664,(R (R Z7262 u82 82) u116 116),(R u79 Z645 79)⟩,⟨Z1425,(R Z5232 u90 90),Z1425,Z1425⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6086,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3451,(R Z6734 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,Z6895,(R u1 Z38 1)⟩,⟨(R Z810 u76 76),Z4857,Z7578,(R Z810 u76 76)⟩,⟨(R Z1787 u36 36),(R Z5420 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2750,(R Z6240 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z247,Z4022,Z7025,Z247⟩,⟨(R Z1045 u22 22),(R (R Z4973 u76 76) u90 90),Z7757,(R Z1045 u22 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5734,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3057 127),Z6411,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4286 u22 22) u86 86),(R Z7167 u116 116),(R u65 Z449 65)⟩,⟨Z1302,(R Z5108 u90 90),Z1302,Z1302⟩,⟨(R u44 Z2258 44),Z5996,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3262 127),Z6588,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z690,(R Z4734 u76 76),(R Z7318 u88 88),Z690⟩,⟨Z1479,Z5296,Z1479,Z1479⟩,⟨(R u49 Z2514 49),Z6110,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3495,(R (R Z6761 u82 82) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,Z6930,(R u1 Z91 1)⟩,⟨Z935,(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z7609 u116 116),Z935⟩,⟨(R u38 Z1873 38),Z5495,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2846 127),Z6278,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4076 u76 76),Z7069,(R u15 Z308 15)⟩,⟨Z1142,(R Z5007 u76 76),(R Z7815 u116 116),Z1142⟩,⟨Z2125,Z5828,Z2125,Z2125⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6454,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z503,(R Z4378 u90 90),(R (R Z7204 u82 82) u88 88),Z503⟩,⟨Z1375,Z5168,Z1375,Z1375⟩,⟨Z2329,Z6030,Z2329,Z2329⟩,⟨(R u127 Z3300 127),Z6624,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z713,Z4760,Z7412,Z713⟩,⟨Z1506,(R (R Z5325 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2534 113),Z6138,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3543,(R Z6797 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z146,Z3794,Z6962,Z146⟩,⟨Z967,(R Z4926 u76 76),Z7663,Z967⟩,⟨(R u38 Z1932 38),(R Z5537 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6318,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z354,(R (R Z4126 u22 22) u86 86),Z7103,Z354⟩,⟨Z1190,(R Z5047 u76 76),Z1190,Z1190⟩,⟨Z2154,Z5869,Z2154,Z2154⟩,⟨(R u126 (R u122 Z3216 122) 126),Z6499,(R u126 (R u122 Z3216 122) 126),(R u126 (R u122 Z3216 122) 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4522,(R Z7225 u82 82),(R u79 Z556 79)⟩,⟨Z1399,(R (R Z5197 u22 22) u86 86),Z1399,Z1399⟩,⟨(R u38 Z2359 38),Z6058,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3378,(R Z6704 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4788 u22 22) u86 86),(R Z7508 u88 88),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5350 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6171 u82 82),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3589,Z6821,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,Z6872,(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4827,(R Z7540 u88 88),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5403 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6211 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3875,(R Z6998 u116 116),(R u1 Z211 1)⟩,⟨Z989,(R (R Z4952 u76 76) u90 90),(R Z7727 u116 116),Z989⟩,⟨Z2015,Z5632,Z2015,Z2015⟩,⟨(R u126 (R u122 Z3003 122) 126),(R Z6378 u88 88),(R u126 (R u122 Z3003 122) 126),(R u126 (R u122 Z3003 122) 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4230,Z7131,(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),(R (R Z5081 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2237 u108 108),Z5978,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3250 127),(R Z6560 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4680,(R (R Z7269 u82 82) u116 116),(R u79 Z656 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5254,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6091 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3456,Z6738,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,(R Z6905 u82 82),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4883,Z7588,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1796 100),(R Z5428 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2775 u22 22) u62 62),Z6248,(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩⟩,⟨⟨(R Z268 u22 22),Z4044,(R (R Z7039 u82 82) u88 88),(R Z268 u22 22)⟩,⟨Z1064,(R (R Z4977 u76 76) u90 90),Z7770,Z1064⟩,⟨Z2093,Z5739,Z2093,Z2093⟩,⟨Z3068,Z6418,Z3068,Z3068⟩⟩,⟨⟨Z459,(R (R Z4294 u22 22) u86 86),(R Z7176 u82 82),Z459⟩,⟨Z1341,Z5127,Z1341,Z1341⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6007,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3271 63),Z6594,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z694,(R Z4738 u76 76),Z7345,Z694⟩,⟨Z1490,Z5301,Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6118,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3501,Z6775,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,Z6944,(R u1 Z104 1)⟩,⟨Z948,(R Z4910 u76 76),(R Z7630 u116 116),Z948⟩,⟨Z1885,Z5506,Z1885,Z1885⟩,⟨(R u127 Z2852 127),(R Z6284 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4092 u76 76),(R Z7084 u88 88),(R u15 Z320 15)⟩,⟨Z1167,(R Z5030 u76 76),Z1167,Z1167⟩,⟨Z2134,Z5841,Z2134,Z2134⟩,⟨(R u127 Z3163 127),Z6460,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4410 u90 90),(R (R Z7209 u82 82) u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1382,Z5174,Z1382,Z1382⟩,⟨Z2342,(R Z6035 u82 82),Z2342,Z2342⟩,⟨Z3320,(R Z6662 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z717,Z4765,Z7462,Z717⟩,⟨Z1529,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2538 113),Z6147,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3553,(R (R Z6803 u88 88) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3810,Z6972,(R Z163 u36 36)⟩,⟨Z972,(R Z4932 u76 76),(R Z7682 u116 116),Z972⟩,⟨(R u38 Z1942 38),(R Z5560 u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2929 49),Z6336,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z365,Z4140,Z7108,Z365⟩,⟨Z1200,(R Z5054 u76 76),Z1200,Z1200⟩,⟨(R u122 Z2170 122),Z5954,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u126 (R u122 Z3220 122) 126),Z6518,(R u126 (R u122 Z3220 122) 126),(R u126 (R u122 Z3220 122) 126)⟩⟩,⟨⟨(R u44 Z578 44),Z4622,(R Z7230 u82 82),(R u44 Z578 44)⟩,⟨Z1403,(R (R Z5203 u22 22) u86 86),Z1403,Z1403⟩,⟨(R Z2371 u62 62),Z6063,(R Z2371 u62 62),(R Z2371 u62 62)⟩,⟨Z3395,Z6716,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4794 u22 22) u86 86),(R Z7513 u88 88),(R u79 Z746 79)⟩,⟨Z1627,(R (R Z5360 u22 22) u86 86),Z1627,Z1627⟩,⟨(R u49 Z2598 49),(R (R Z6180 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3613,Z6827,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,Z6837,(R u1 Z5 1)⟩,⟨(R u79 Z751 79),Z4800,(R Z7520 u88 88),(R u79 Z751 79)⟩,⟨Z1644,(R (R Z5368 u22 22) u86 86),Z1644,Z1644⟩,⟨(R u113 Z2635 113),(R Z6190 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z173,Z3829,Z6980,Z173⟩,⟨Z977,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),Z7691,Z977⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5568 u90 90),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6356 u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R Z377 u40 40),Z4168,(R Z7115 u116 116),(R Z377 u40 40)⟩,⟨(R Z1205 u22 22),Z5066,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u122 Z2181 122),Z5960,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u63 Z3232 63),Z6536,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z586,Z4644,(R Z7240 u82 82),Z586⟩,⟨Z1408,Z5215,Z1408,Z1408⟩,⟨(R u126 Z2384 126),Z6069,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,Z6722,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R Z6887 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z768 15),Z4846,(R (R Z7554 u88 88) u116 116),(R u15 Z768 15)⟩,⟨Z1712,(R (R Z5409 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2732 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R Z7006 u116 116),(R u65 Z227 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4963 u76 76),Z7739,(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u104 Z2064 104),Z5660,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3025 63),(R (R Z6391 u88 88) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z429,(R (R (R Z4260 u22 22) u86 86) u90 90),(R Z7142 u116 116),Z429⟩,⟨Z1290,Z5091,Z1290,Z1290⟩,⟨(R u44 Z2245 44),Z5987,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3255 127),Z6571,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,Z4696,(R (R Z7290 u82 82) u116 116),Z669⟩,⟨Z1447,Z5266,Z1447,Z1447⟩,⟨(R u44 Z2466 44),Z6096,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3464,(R Z6748 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,(R Z6911 u82 82),(R u65 Z63 65)⟩,⟨(R Z886 u22 22),Z4890,Z7595,(R Z886 u22 22)⟩,⟨Z1817,Z5457,Z1817,Z1817⟩,⟨(R u63 Z2814 63),Z6256,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z4057 u22 22) u76 76) u86 86),(R Z7044 u82 82),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),(R Z4989 u76 76),(R Z7791 u116 116),(R Z1074 u86 86)⟩,⟨Z2108,Z5748,Z2108,Z2108⟩,⟨(R u122 Z3101 122),(R Z6438 u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z476,(R (R Z4304 u22 22) u86 86),(R (R Z7185 u82 82) u116 116),Z476⟩,⟨Z1363,Z5141,Z1363,Z1363⟩,⟨Z2305,(R Z6018 u116 116),Z2305,Z2305⟩,⟨(R u127 (R u126 Z3292 126) 127),Z6615,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z703,(R Z4748 u76 76),Z7366,Z703⟩,⟨Z1495,(R (R Z5314 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z6128,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,Z6784,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R Z6950 u88 88),(R u65 Z126 65)⟩,⟨Z960,(R Z4917 u76 76),Z7644,Z960⟩,⟨(R Z1919 u102 102),(R Z5519 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2872,Z6298,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z340 79),(R Z4104 u76 76),(R Z7091 u88 88),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R Z5038 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2140 44),Z5853,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 (R u122 Z3209 122) 126),(R Z6482 u116 116),(R u126 (R u122 Z3209 122) 126),(R u126 (R u122 Z3209 122) 126)⟩⟩,⟨⟨(R u15 Z519 15),Z4456,(R Z7216 u82 82),(R u15 Z519 15)⟩,⟨Z1390,Z5183,Z1390,Z1390⟩,⟨Z2348,(R Z6046 u88 88),Z2348,Z2348⟩,⟨Z3328,(R Z6690 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z722,Z4777,(R (R Z7498 u88 88) u116 116),Z722⟩,⟨Z1553,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1553,Z1553⟩,⟨(R u49 Z2544 49),(R Z6158 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3564,Z6812,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z6852,(R u1 Z18 1)⟩,⟨(R u79 Z755 79),Z4807,(R (R Z7528 u88 88) u116 116),(R u79 Z755 79)⟩,⟨Z1655,(R (R Z5393 u22 22) u86 86),Z1655,Z1655⟩,⟨Z2665,(R Z6196 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u100 Z180 100),Z3854,Z6988,(R u100 Z180 100)⟩,⟨Z982,(R (R (R Z4944 u22 22) u76 76) u86 86),Z7697,Z982⟩,⟨(R Z2002 u40 40),(R Z5577 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),(R Z6363 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4180,Z7120,(R u104 Z386 104)⟩,⟨Z1242,Z5071,Z1242,Z1242⟩,⟨(R u44 Z2191 44),Z5966,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3238 63),Z6547,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4656,(R Z7253 u82 82),(R u15 Z622 15)⟩,⟨Z1412,(R Z5228 u90 90),Z1412,Z1412⟩,⟨(R u126 Z2393 126),Z6078,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3434,(R Z6728 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3683,Z6891,Z35⟩,⟨(R u79 Z792 79),Z4854,(R (R Z7564 u88 88) u116 116),(R u79 Z792 79)⟩,⟨(R Z1763 u102 102),(R (R Z5415 u22 22) u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6228 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3986 u22 22) u86 86),(R Z7013 u116 116),(R u65 Z238 65)⟩,⟨Z1037,(R (R Z4968 u76 76) u90 90),Z7746,Z1037⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5730,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3050 127),Z6408,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4272 u22 22) u86 86),(R Z7149 u116 116),(R u65 Z441 65)⟩,⟨Z1296,(R Z5102 u90 90),Z1296,Z1296⟩,⟨(R u44 Z2252 44),Z5992,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3259 127),Z6580,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z683,Z4716,(R Z7310 u88 88),Z683⟩,⟨Z1466,Z5293,Z1466,Z1466⟩,⟨(R u49 Z2509 49),Z6106,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3489,(R Z6753 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,Z6921,(R u65 Z70 65)⟩,⟨Z917,Z4899,(R Z7602 u116 116),Z917⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5490,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u127 Z2837 127),Z6264,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,(R Z4064 u76 76),(R Z7051 u82 82),Z300⟩,⟨Z1132,(R Z5004 u76 76),Z7806,Z1132⟩,⟨Z2113,Z5823,Z2113,Z2113⟩,⟨(R u63 Z3136 63),Z6443,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z483,Z4348,(R Z7200 u82 82),Z483⟩,⟨Z1369,Z5146,Z1369,Z1369⟩,⟨Z2326,Z6022,Z2326,Z2326⟩,⟨(R u127 Z3296 127),(R Z6620 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z708,Z4753,(R Z7395 u116 116),Z708⟩,⟨Z1500,(R (R Z5322 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6134,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3536,(R Z6794 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R Z6957 u88 88),(R u65 Z130 65)⟩,⟨Z964,(R (R Z4923 u76 76) u90 90),Z7650,Z964⟩,⟨(R u38 Z1929 38),(R Z5534 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2885 u40 40),Z6312,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4114 u76 76),Z7098,(R u79 Z346 79)⟩,⟨Z1187,(R Z5043 u76 76),Z1187,Z1187⟩,⟨(R u44 Z2147 44),Z5858,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u126 Z3213 126),Z6495,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u79 Z550 79),Z4490,(R Z7221 u82 82),(R u79 Z550 79)⟩,⟨Z1395,(R (R (R Z5194 u22 22) u86 86) u90 90),Z1395,Z1395⟩,⟨(R u38 Z2353 38),Z6052,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3357,Z6696,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4785 u22 22) u86 86) u90 90),(R Z7503 u88 88),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5345 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6163,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3574,Z6818,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z6860 u116 116),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),(R Z4819 u90 90),(R Z7535 u88 88),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5399 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2672 u36 36),(R Z6202 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z194,Z3864,Z6993,Z194⟩,⟨Z986,(R (R (R Z4948 u22 22) u76 76) u86 86),(R Z7709 u116 116),Z986⟩,⟨(R u104 Z2009 104),Z5604,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 Z2994 122),(R Z6368 u88 88),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4191 u22 22) u86 86),Z7126,(R u104 Z397 104)⟩,⟨Z1260,(R (R Z5076 u22 22) u86 86),Z1260,Z1260⟩,⟨Z2230,(R Z5974 u88 88),Z2230,Z2230⟩,⟨(R u63 Z3247 63),Z6556,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4668,(R Z7263 u82 82),(R u79 Z646 79)⟩,⟨Z1427,Z5236,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6087,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3452,Z6735,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R Z6898 u116 116),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4876,Z7582,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5424 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,Z6242,Z2753,Z2753⟩⟩,⟨⟨Z249,Z4024,(R Z7031 u116 116),Z249⟩,⟨(R Z1046 u22 22),(R (R Z4974 u76 76) u90 90),(R Z7763 u116 116),(R Z1046 u22 22)⟩,⟨Z2083,Z5735,Z2083,Z2083⟩,⟨(R u127 Z3061 127),Z6412,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4288 u22 22) u86 86),Z7168,(R u65 Z450 65)⟩,⟨Z1305,(R Z5111 u90 90),Z1305,Z1305⟩,⟨(R u44 Z2261 44),Z5998,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3263 127),(R Z6590 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,(R (R (R Z4735 u22 22) u76 76) u86 86),Z7321,Z691⟩,⟨Z1480,Z5298,Z1480,Z1480⟩,⟨(R u49 Z2515 49),(R Z6114 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3496,(R Z6762 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R Z6932 u88 88),(R u1 Z92 1)⟩,⟨Z939,(R Z4906 u76 76),Z7619,Z939⟩,⟨(R u38 Z1874 38),Z5496,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2847 127),Z6280,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4077 u76 76),Z7071,(R u15 Z309 15)⟩,⟨Z1153,(R Z5008 u76 76),(R Z7837 u116 116),Z1153⟩,⟨Z2130,Z5838,Z2130,Z2130⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6455,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4394 u90 90),(R (R Z7205 u82 82) u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1376,Z5169,Z1376,Z1376⟩,⟨Z2330,Z6031,Z2330,Z2330⟩,⟨Z3317,Z6658,Z3317,Z3317⟩⟩,⟨⟨Z714,Z4761,Z7413,Z714⟩,⟨Z1512,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1512,Z1512⟩,⟨(R u113 Z2535 113),Z6139,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3545,(R Z6798 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z152,Z3795,(R Z6968 u116 116),Z152⟩,⟨Z969,(R Z4929 u76 76),Z7665,Z969⟩,⟨(R u38 Z1933 38),(R Z5538 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2912,Z6320,Z2912,Z2912⟩⟩,⟨⟨Z356,(R (R Z4127 u22 22) u86 86),(R Z7104 u116 116),Z356⟩,⟨Z1191,(R Z5049 u76 76),Z1191,Z1191⟩,⟨Z2167,Z5906,Z2167,Z2167⟩,⟨(R u126 Z3217 126),Z6500,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4525,(R Z7227 u82 82),(R u79 Z557 79)⟩,⟨Z1400,(R (R Z5200 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2361,Z6059,Z2361,Z2361⟩,⟨Z3392,Z6713,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4791 u22 22) u86 86),(R (R Z7509 u88 88) u116 116),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5352 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z6172 u82 82),Z2594,Z2594⟩,⟨Z3591,Z6823,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R Z6878 u116 116),(R u65 Z26 65)⟩,⟨(R u15 Z764 15),Z4831,(R Z7542 u88 88),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5404 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6212 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,Z6999,(R u1 Z213 1)⟩,⟨Z990,(R Z4953 u76 76),Z7728,Z990⟩,⟨Z2029,Z5634,Z2029,Z2029⟩,⟨(R u122 Z3005 122),(R Z6380 u88 88),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4238,Z7133,(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),(R (R Z5082 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2238 u108 108),Z5979,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3251 127),Z6562,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4682,(R Z7270 u82 82),(R u79 Z657 79)⟩,⟨(R Z1442 u90 90),Z5261,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6092 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,Z6740,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,(R Z6906 u82 82),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4884,Z7589,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1798 100),Z5432,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u126 Z2781 126),Z6250,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨Z275,(R Z4049 u76 76),(R Z7040 u82 82),Z275⟩,⟨Z1065,(R Z4980 u76 76),Z7772,Z1065⟩,⟨Z2095,Z5740,Z2095,Z2095⟩,⟨Z3071,Z6420,Z3071,Z3071⟩⟩,⟨⟨Z465,(R (R Z4296 u22 22) u86 86),(R Z7177 u82 82),Z465⟩,⟨Z1343,Z5130,Z1343,Z1343⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6008,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u63 Z3272 63),Z6595,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z695,(R Z4740 u76 76),(R Z7350 u116 116),Z695⟩,⟨Z1491,Z5303,Z1491,Z1491⟩,⟨(R u49 Z2522 49),Z6119,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3505,(R Z6776 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z6946 u88 88),(R u65 Z115 65)⟩,⟨Z949,(R Z4913 u76 76),Z7633,Z949⟩,⟨Z1897,(R Z5510 u90 90),Z1897,Z1897⟩,⟨Z2855,Z6286,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),(R Z4094 u76 76),(R Z7085 u88 88),(R u79 Z328 79)⟩,⟨Z1168,(R Z5032 u76 76),Z1168,Z1168⟩,⟨Z2135,Z5843,Z2135,Z2135⟩,⟨(R u127 Z3164 127),Z6464,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4428,(R (R Z7211 u82 82) u88 88),(R Z510 u90 90)⟩,⟨Z1383,Z5175,Z1383,Z1383⟩,⟨Z2343,(R Z6036 u82 82),Z2343,Z2343⟩,⟨Z3323,(R Z6663 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z718,(R (R Z4768 u22 22) u86 86),(R Z7489 u88 88),Z718⟩,⟨(R u126 Z1530 126),(R (R (R Z5333 u22 22) u86 86) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2539 113),Z6148,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3555,(R Z6804 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3813,Z6973,(R Z164 u36 36)⟩,⟨Z973,(R Z4933 u76 76),Z7683,Z973⟩,⟨(R u38 Z1943 38),(R Z5561 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2930 49),(R Z6338 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z367,Z4158,Z7109,Z367⟩,⟨Z1201,(R (R Z5057 u22 22) u86 86),Z1201,Z1201⟩,⟨Z2171,Z5955,Z2171,Z2171⟩,⟨(R u126 (R u122 Z3221 122) 126),Z6520,(R u126 (R u122 Z3221 122) 126),(R u126 (R u122 Z3221 122) 126)⟩⟩,⟨⟨Z579,Z4624,(R Z7234 u82 82),Z579⟩,⟨Z1404,(R (R Z5204 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2375,Z6064,Z2375,Z2375⟩,⟨Z3397,(R Z6717 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4795 u22 22) u86 86),(R Z7514 u88 88),(R u79 Z747 79)⟩,⟨Z1628,(R (R Z5361 u22 22) u86 86),Z1628,Z1628⟩,⟨(R u49 Z2610 49),(R Z6182 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3614,Z6829,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z6840,(R u1 Z8 1)⟩,⟨(R u79 Z752 79),Z4801,(R Z7523 u88 88),(R u79 Z752 79)⟩,⟨Z1645,(R (R Z5369 u22 22) u86 86),Z1645,Z1645⟩,⟨(R u113 Z2636 113),(R Z6192 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3830,Z6982,(R u100 Z174 100)⟩,⟨Z979,(R (R (R Z4939 u22 22) u76 76) u86 86),Z7693,Z979⟩,⟨Z1977,(R Z5569 u90 90),Z1977,Z1977⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6358 u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R Z378 u40 40),Z4176,Z7116,(R Z378 u40 40)⟩,⟨Z1235,Z5068,Z1235,Z1235⟩,⟨(R u122 Z2182 122),(R Z5962 u82 82),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u63 Z3233 63),Z6538,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,Z4649,(R (R Z7245 u82 82) u116 116),Z618⟩,⟨Z1409,Z5219,Z1409,Z1409⟩,⟨(R u126 Z2386 126),Z6070,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3418,Z6723,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z6888,(R u65 Z31 65)⟩,⟨(R u79 Z786 79),Z4851,(R Z7555 u88 88),(R u79 Z786 79)⟩,⟨(R u38 Z1730 38),(R (R Z5410 u22 22) u86 86),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2733 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,Z7007,(R u65 Z232 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4964 u76 76),Z7742,(R (R Z1021 u88 88) u116 116)⟩,⟨(R u104 Z2065 104),Z5689,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3031 63),(R Z6396 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4262 u22 22) u86 86),Z7143,(R u65 Z434 65)⟩,⟨Z1291,Z5094,Z1291,Z1291⟩,⟨(R u44 Z2246 44),Z5988,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3256 127),Z6572,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,Z4704,(R Z7307 u88 88),Z671⟩,⟨Z1452,Z5285,Z1452,Z1452⟩,⟨(R Z2478 u40 40),(R Z6102 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3465,(R (R Z6750 u82 82) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3732,(R (R Z6914 u82 82) u116 116),(R u65 Z65 65)⟩,⟨(R Z887 u22 22),Z4891,Z7597,(R Z887 u22 22)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5458,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2815 63),Z6258,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7045 u82 82),(R (R Z297 u86 86) u102 102)⟩,⟨Z1075,(R Z4991 u76 76),Z7792,Z1075⟩,⟨Z2109,Z5750,Z2109,Z2109⟩,⟨(R u122 Z3110 122),(R Z6439 u116 116),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z478,(R (R Z4306 u22 22) u86 86),(R Z7186 u82 82),Z478⟩,⟨Z1364,Z5143,Z1364,Z1364⟩,⟨Z2317,(R Z6019 u116 116),Z2317,Z2317⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6616,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z705,(R Z4749 u76 76),Z7368,Z705⟩,⟨Z1496,(R (R Z5315 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z6130,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3522,(R Z6790 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R Z6951 u88 88),(R u65 Z127 65)⟩,⟨Z961,(R Z4918 u76 76),Z7646,Z961⟩,⟨(R Z1920 u102 102),(R Z5525 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2882 u40 40),Z6302,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4106 u76 76),(R (R Z7092 u88 88) u116 116),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),(R Z5039 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2141,Z5854,Z2141,Z2141⟩,⟨(R u126 (R u122 Z3210 122) 126),(R Z6483 u116 116),(R u126 (R u122 Z3210 122) 126),(R u126 (R u122 Z3210 122) 126)⟩⟩,⟨⟨(R u15 Z524 15),Z4464,(R Z7217 u82 82),(R u15 Z524 15)⟩,⟨Z1392,Z5184,Z1392,Z1392⟩,⟨Z2349,(R Z6048 u88 88),Z2349,Z2349⟩,⟨Z3351,(R Z6691 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z723,Z4779,(R Z7499 u88 88),Z723⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6159 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3566,Z6814,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z6853 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z757 79),Z4810,(R Z7529 u88 88),(R u79 Z757 79)⟩,⟨(R Z1656 u88 88),(R (R Z5394 u22 22) u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2668 u36 36),(R Z6198 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z183 100),Z3860,(R Z6989 u116 116),(R u100 Z183 100)⟩,⟨Z983,(R (R (R Z4945 u22 22) u76 76) u86 86),(R Z7702 u116 116),Z983⟩,⟨(R u104 Z2004 104),(R Z5578 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),(R Z6364 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z390,Z4184,Z7122,Z390⟩,⟨Z1248,(R (R Z5073 u22 22) u86 86),Z1248,Z1248⟩,⟨(R u44 Z2193 44),Z5968,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3239 63),Z6548,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4658,(R (R Z7254 u82 82) u116 116),(R u15 Z630 15)⟩,⟨Z1413,(R Z5229 u90 90),Z1413,Z1413⟩,⟨(R Z2396 u102 102),Z6079,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3436,Z6729,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,Z6892,(R u1 Z36 1)⟩,⟨(R u79 Z793 79),Z4855,Z7567,(R u79 Z793 79)⟩,⟨Z1765,(R Z5418 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6236,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3988 u22 22) u86 86),Z7014,(R u65 Z239 65)⟩,⟨Z1038,(R (R Z4971 u76 76) u90 90),Z7755,Z1038⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5732,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3051 127),Z6409,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4282 u22 22) u86 86),Z7150,(R u65 Z446 65)⟩,⟨Z1299,(R Z5104 u90 90),Z1299,Z1299⟩,⟨(R u44 Z2254 44),Z5994,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3260 127),Z6586,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,Z4724,(R Z7316 u88 88),Z688⟩,⟨Z1470,Z5294,Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z6107,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3491,(R Z6754 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3738,Z6923,(R Z87 u82 82)⟩,⟨Z922,Z4901,Z7603,Z922⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5491,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z2840 127),Z6270,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4068 u76 76) u90 90),(R Z7054 u88 88),(R u15 Z302 15)⟩,⟨Z1135,(R Z5005 u76 76),(R Z7812 u116 116),Z1135⟩,⟨Z2115,Z5824,Z2115,Z2115⟩,⟨(R u63 Z3140 63),Z6444,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z484,Z4356,(R (R Z7202 u82 82) u88 88),Z484⟩,⟨Z1370,Z5165,Z1370,Z1370⟩,⟨Z2327,Z6023,Z2327,Z2327⟩,⟨(R u127 Z3297 127),Z6622,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z711,(R Z4754 u90 90),(R Z7400 u88 88),Z711⟩,⟨Z1501,(R (R Z5323 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u113 Z2532 113),Z6135,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3540,(R Z6795 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z3774,Z6960,Z139⟩,⟨Z965,(R Z4924 u76 76),Z7656,Z965⟩,⟨(R u38 Z1930 38),(R Z5535 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u104 Z2888 104),Z6314,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z349,(R Z4116 u76 76),Z7099,Z349⟩,⟨Z1188,(R Z5044 u76 76),Z1188,Z1188⟩,⟨(R u44 Z2149 44),Z5860,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u126 (R u122 Z3214 122) 126),Z6496,(R u126 (R u122 Z3214 122) 126),(R u126 (R u122 Z3214 122) 126)⟩⟩,⟨⟨(R u79 Z551 79),Z4500,(R Z7223 u82 82),(R u79 Z551 79)⟩,⟨Z1397,(R (R Z5195 u22 22) u86 86),Z1397,Z1397⟩,⟨Z2355,Z6054,Z2355,Z2355⟩,⟨Z3359,(R Z6702 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4786 u22 22) u86 86),(R Z7504 u88 88),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5348 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6164,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3575,Z6819,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,Z6861,(R u65 Z23 65)⟩,⟨(R u15 Z761 15),(R Z4822 u90 90),(R (R Z7536 u88 88) u116 116),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5400 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u36 36),(R Z6204 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,Z6995,(R u1 Z200 1)⟩,⟨Z987,(R (R (R Z4949 u22 22) u76 76) u86 86),Z7710,Z987⟩,⟨(R u104 Z2010 104),Z5605,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u126 (R u122 Z2997 122) 126),(R Z6370 u88 88),(R u126 (R u122 Z2997 122) 126),(R u126 (R u122 Z2997 122) 126)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4192 u22 22) u86 86),Z7128,(R Z400 u88 88)⟩,⟨Z1273,(R (R Z5077 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2235,(R Z5975 u88 88),Z2235,Z2235⟩,⟨(R u127 Z3248 127),(R Z6558 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4676,(R Z7266 u82 82),(R u79 Z647 79)⟩,⟨Z1429,Z5240,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6088,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3454,Z6736,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3699,Z6899,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4877,(R Z7585 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5425 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u38 Z2756 38),Z6244,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u38 Z251 38),Z4028,Z7032,(R u38 Z251 38)⟩,⟨(R Z1048 u22 22),(R (R Z4975 u76 76) u90 90),Z7764,(R Z1048 u22 22)⟩,⟨Z2084,Z5736,Z2084,Z2084⟩,⟨(R u127 Z3062 127),Z6414,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4290 u22 22) u86 86),(R Z7170 u116 116),(R u65 Z452 65)⟩,⟨(R Z1311 u58 58),(R Z5112 u90 90),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6000,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3269 63),(R Z6591 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z692,(R Z4736 u76 76),Z7322,Z692⟩,⟨Z1481,Z5299,Z1481,Z1481⟩,⟨(R u49 Z2516 49),(R Z6116 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3498,(R Z6765 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z6937,(R u1 Z101 1)⟩,⟨Z940,(R (R Z4907 u76 76) u90 90),(R Z7620 u116 116),Z940⟩,⟨(R u38 Z1875 38),Z5497,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2849 127),(R Z6282 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4079 u76 76),(R Z7082 u88 88),(R u15 Z315 15)⟩,⟨Z1154,(R Z5009 u76 76),(R Z7840 u116 116),Z1154⟩,⟨Z2131,Z5839,Z2131,Z2131⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6456,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4406 u90 90),(R (R Z7206 u82 82) u88 88),(R Z507 u76 76)⟩,⟨Z1377,Z5172,Z1377,Z1377⟩,⟨Z2338,Z6032,Z2338,Z2338⟩,⟨Z3318,Z6659,Z3318,Z3318⟩⟩,⟨⟨Z715,Z4763,Z7436,Z715⟩,⟨(R (R Z1522 u22 22) u62 62),(R (R (R Z5328 u22 22) u86 86) u90 90),(R (R Z1522 u22 22) u62 62),(R (R Z1522 u22 22) u62 62)⟩,⟨(R u113 Z2536 113),Z6140,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3546,(R Z6800 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z158,Z3799,Z6969,Z158⟩,⟨Z970,(R Z4930 u76 76),Z7674,Z970⟩,⟨(R u38 Z1934 38),(R Z5539 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2926 49),Z6326,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z359,(R Z4134 u90 90),Z7105,Z359⟩,⟨Z1192,(R Z5051 u76 76),Z1192,Z1192⟩,⟨(R u122 Z2168 122),Z5915,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u126 Z3218 126),Z6504,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R Z562 u76 76),Z4527,(R Z7228 u82 82),(R Z562 u76 76)⟩,⟨Z1401,(R (R Z5201 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u38 Z2363 38),Z6060,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3393,(R Z6714 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4792 u22 22) u86 86),(R Z7510 u88 88),(R u79 Z744 79)⟩,⟨Z1606,(R (R Z5356 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2596 49),(R Z6174 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3593,Z6825,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,Z6879,(R u65 Z27 65)⟩,⟨(R u15 Z765 15),Z4835,(R (R Z7543 u88 88) u116 116),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5405 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6218 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,Z7001,(R u65 Z221 65)⟩,⟨Z1004,(R Z4955 u76 76),(R Z7730 u116 116),Z1004⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5655,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u126 (R u122 Z3008 122) 126),(R Z6386 u88 88),(R u126 (R u122 Z3008 122) 126),(R u126 (R u122 Z3008 122) 126)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4254 u22 22) u86 86),(R Z7134 u116 116),(R u1 Z421 1)⟩,⟨(R Z1286 u90 90),(R (R Z5084 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2240 u108 108),Z5980,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3252 127),Z6563,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4684,(R Z7281 u82 82),(R u79 Z658 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5263,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6093,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,Z6744,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z6907 u82 82),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4885,Z7591,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1799 100),Z5440,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2790 126),Z6252,(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨Z284,(R Z4051 u76 76),(R Z7041 u82 82),Z284⟩,⟨(R Z1070 u86 86),(R Z4984 u76 76),(R Z7773 u116 116),(R Z1070 u86 86)⟩,⟨Z2104,Z5741,Z2104,Z2104⟩,⟨(R u44 Z3088 44),Z6426,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z471,(R (R Z4298 u22 22) u86 86),(R Z7178 u82 82),Z471⟩,⟨Z1355,Z5131,Z1355,Z1355⟩,⟨Z2295,Z6014,Z2295,Z2295⟩,⟨(R u63 Z3273 63),Z6596,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z696,(R Z4744 u76 76),Z7353,Z696⟩,⟨Z1492,Z5304,Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z6122,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,Z6777,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R Z6947 u88 88),(R u65 Z116 65)⟩,⟨Z950,(R Z4914 u76 76),(R Z7640 u116 116),Z950⟩,⟨Z1911,(R Z5514 u90 90),Z1911,Z1911⟩,⟨Z2859,Z6288,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),(R Z4096 u76 76),(R Z7086 u88 88),(R u79 Z331 79)⟩,⟨Z1171,(R Z5034 u76 76),Z1171,Z1171⟩,⟨Z2136,Z5847,Z2136,Z2136⟩,⟨(R u127 Z3165 127),Z6470,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4438,(R (R (R Z7212 u82 82) u88 88) u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨Z1387,Z5178,Z1387,Z1387⟩,⟨Z2344,Z6038,Z2344,Z2344⟩,⟨Z3324,(R Z6664 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z719,Z4769,(R Z7490 u88 88),Z719⟩,⟨(R u126 Z1536 126),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2540 113),Z6154,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3559,Z6807,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3817,Z6974,(R Z165 u36 36)⟩,⟨Z974,(R Z4934 u76 76),(R Z7685 u116 116),Z974⟩,⟨(R u38 Z1944 38),(R Z5562 u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2932 49),(R Z6350 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z370,Z4162,Z7110,Z370⟩,⟨Z1202,(R Z5059 u90 90),Z1202,Z1202⟩,⟨(R u122 Z2172 122),Z5956,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u126 (R u122 Z3222 122) 126),(R Z6522 u116 116),(R u126 (R u122 Z3222 122) 126),(R u126 (R u122 Z3222 122) 126)⟩⟩,⟨⟨(R u44 Z580 44),Z4626,(R (R Z7235 u82 82) u116 116),(R u44 Z580 44)⟩,⟨Z1405,(R (R Z5205 u22 22) u86 86),Z1405,Z1405⟩,⟨(R u126 Z2377 126),Z6066,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3399,Z6719,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4796 u22 22) u86 86),(R Z7516 u88 88),(R u79 Z748 79)⟩,⟨Z1629,(R (R Z5365 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z6183 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,Z6830,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z6845 u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),Z4802,(R Z7525 u88 88),(R u79 Z753 79)⟩,⟨(R Z1653 u88 88),(R (R Z5370 u22 22) u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2645 u116 116),(R Z6194 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u100 Z177 100),Z3831,Z6983,(R u100 Z177 100)⟩,⟨Z980,(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z7694 u116 116),Z980⟩,⟨(R Z1998 u40 40),(R Z5572 u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6359 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z379 u40 40),Z4177,Z7118,(R Z379 u40 40)⟩,⟨Z1236,Z5069,Z1236,Z1236⟩,⟨(R Z2184 u108 108),(R Z5963 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3234 63),Z6539,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4650,(R Z7246 u82 82),(R u15 Z619 15)⟩,⟨Z1410,(R Z5222 u90 90),Z1410,Z1410⟩,⟨Z2387,Z6071,Z2387,Z2387⟩,⟨Z3420,Z6725,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z6889,(R u65 Z32 65)⟩,⟨(R u79 Z787 79),Z4852,(R (R Z7561 u88 88) u116 116),(R u79 Z787 79)⟩,⟨(R Z1736 u36 36),(R (R Z5412 u22 22) u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2738 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,Z7010,(R u65 Z233 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z4966 u76 76) u90 90),Z7744,(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u104 Z2066 104),Z5725,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3045 127),Z6402,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4266 u22 22) u86 86),Z7146,(R u65 Z437 65)⟩,⟨Z1293,Z5098,Z1293,Z1293⟩,⟨(R u44 Z2248 44),Z5990,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3257 127),Z6578,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z680,Z4712,(R Z7308 u88 88),Z680⟩,⟨Z1464,Z5287,Z1464,Z1464⟩,⟨(R u104 Z2495 104),(R Z6103 u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3467,(R Z6751 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R Z6915 u82 82),(R u65 Z66 65)⟩,⟨Z888,Z4892,Z7599,Z888⟩,⟨(R u100 Z1848 100),Z5461,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),Z6260,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z4059 u22 22) u76 76) u86 86),(R Z7047 u82 82),(R (R Z298 u86 86) u102 102)⟩,⟨Z1129,(R Z4995 u76 76),(R Z7794 u116 116),Z1129⟩,⟨Z2110,Z5817,Z2110,Z2110⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6440 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z480,(R (R Z4308 u22 22) u86 86),(R Z7191 u82 82),Z480⟩,⟨Z1366,Z5144,Z1366,Z1366⟩,⟨Z2318,(R Z6020 u116 116),Z2318,Z2318⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6618 u116 116),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z706,Z4751,Z7371,Z706⟩,⟨Z1497,(R (R Z5316 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2529 113),Z6131,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3524,Z6791,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R Z6955 u88 88),(R u65 Z128 65)⟩,⟨Z962,(R Z4919 u76 76),Z7648,Z962⟩,⟨(R Z1922 u102 102),(R Z5526 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2883 u40 40),Z6310,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4108 u76 76),(R Z7093 u88 88),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R Z5040 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2143,Z5855,Z2143,Z2143⟩,⟨(R u126 Z3211 126),Z6486,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u15 Z525 15),Z4470,(R Z7218 u82 82),(R u15 Z525 15)⟩,⟨Z1393,Z5187,Z1393,Z1393⟩,⟨(R u38 Z2350 38),Z6050,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3352,(R Z6692 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),Z4781,(R Z7501 u88 88),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5341 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6160 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3569,(R Z6815 u116 116),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z6854,(R u65 Z20 65)⟩,⟨Z758,Z4811,(R Z7531 u88 88),Z758⟩,⟨(R Z1657 u88 88),(R (R Z5395 u22 22) u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2670 u36 36),(R Z6199 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u100 Z186 100),Z3861,Z6990,(R u100 Z186 100)⟩,⟨Z984,(R (R (R Z4946 u22 22) u76 76) u86 86),Z7706,Z984⟩,⟨(R u104 Z2006 104),(R Z5581 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),(R Z6366 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4189 u22 22) u86 86),Z7124,(R u104 Z392 104)⟩,⟨Z1256,(R (R (R Z5074 u22 22) u86 86) u90 90),Z1256,Z1256⟩,⟨Z2215,Z5970,Z2215,Z2215⟩,⟨(R u63 Z3241 63),Z6554,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4660,(R Z7255 u82 82),(R u15 Z634 15)⟩,⟨Z1414,(R Z5231 u90 90),Z1414,Z1414⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨Z3437,(R Z6731 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,Z6893,(R u1 Z37 1)⟩,⟨(R u79 Z794 79),Z4856,Z7576,(R u79 Z794 79)⟩,⟨(R Z1786 u36 36),(R Z5419 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6238 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z4018,Z7023,Z244⟩,⟨(R Z1044 u22 22),(R (R Z4972 u76 76) u90 90),(R Z7756 u116 116),(R Z1044 u22 22)⟩,⟨(R u104 Z2076 104),Z5733,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3056 127),Z6410,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4284 u22 22) u86 86),Z7159,(R u65 Z447 65)⟩,⟨Z1300,(R Z5107 u90 90),Z1300,Z1300⟩,⟨(R u44 Z2255 44),Z5995,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3261 127),Z6587,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,(R Z4733 u76 76),(R (R Z7317 u88 88) u116 116),Z689⟩,⟨Z1478,Z5295,Z1478,Z1478⟩,⟨(R u49 Z2511 49),Z6108,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3493,(R Z6760 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R Z6929 u116 116),Z88⟩,⟨Z934,(R Z4904 u76 76),Z7606,Z934⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨(R u127 Z2841 127),Z6272,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4072 u76 76),Z7057,(R u15 Z305 15)⟩,⟨Z1141,(R Z5006 u76 76),Z7813,Z1141⟩,⟨Z2121,Z5826,Z2121,Z2121⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6450,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z492,Z4364,(R (R Z7203 u82 82) u88 88),Z492⟩,⟨Z1371,Z5166,Z1371,Z1371⟩,⟨Z2328,Z6024,Z2328,Z2328⟩,⟨(R u127 Z3299 127),Z6623,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z712,Z4757,(R (R Z7408 u88 88) u116 116),Z712⟩,⟨Z1503,(R (R Z5324 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6136,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3542,(R Z6796 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z6961,Z141⟩,⟨Z966,(R Z4925 u76 76),Z7658,Z966⟩,⟨(R u38 Z1931 38),(R Z5536 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u104 Z2899 104),Z6316,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z353,Z4124,Z7101,Z353⟩,⟨Z1189,(R Z5045 u76 76),Z1189,Z1189⟩,⟨(R u44 Z2151 44),Z5864,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 (R u122 Z3215 122) 126),Z6498,(R u126 (R u122 Z3215 122) 126),(R u126 (R u122 Z3215 122) 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4508,(R (R Z7224 u82 82) u116 116),(R u79 Z555 79)⟩,⟨Z1398,(R (R Z5196 u22 22) u86 86),Z1398,Z1398⟩,⟨(R u38 Z2357 38),Z6056,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3372,(R Z6703 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4787 u22 22) u86 86),(R Z7506 u88 88),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5349 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6170 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3578,Z6820,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z6870,(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R Z4823 u90 90),(R Z7537 u88 88),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5401 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R Z6210 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3868,Z6997,(R u1 Z201 1)⟩,⟨Z988,(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z7720 u116 116),Z988⟩,⟨(R u104 Z2013 104),Z5606,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u126 (R u122 Z3002 122) 126),(R Z6372 u88 88),(R u126 (R u122 Z3002 122) 126),(R u126 (R u122 Z3002 122) 126)⟩⟩,⟨⟨Z406,Z4226,Z7129,Z406⟩,⟨(R Z1282 u90 90),(R (R Z5080 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2236 u108 108),(R Z5976 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3249 127),(R Z6559 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4678,(R Z7268 u82 82),(R u79 Z648 79)⟩,⟨Z1438,Z5245,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6090 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3455,Z6737,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,(R (R Z6903 u82 82) u88 88),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4879,Z7586,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1791,(R Z5427 u90 90),Z1791,Z1791⟩,⟨(R u38 Z2765 38),Z6246,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u38 Z262 38),Z4036,(R Z7034 u116 116),(R u38 Z262 38)⟩,⟨Z1063,(R (R Z4976 u76 76) u90 90),(R Z7766 u116 116),Z1063⟩,⟨Z2089,Z5738,Z2089,Z2089⟩,⟨(R u127 Z3063 127),Z6416,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,(R (R Z4292 u22 22) u86 86),(R (R Z7174 u82 82) u88 88),Z455⟩,⟨(R Z1314 u58 58),Z5120,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6006,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3270 63),(R Z6592 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z693,(R (R Z4737 u76 76) u90 90),(R Z7340 u116 116),Z693⟩,⟨Z1482,Z5300,Z1482,Z1482⟩,⟨(R u49 Z2517 49),Z6117,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3500,Z6768,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R Z6943 u116 116),(R u1 Z103 1)⟩,⟨Z941,(R Z4909 u76 76),(R Z7627 u116 116),Z941⟩,⟨(R u38 Z1879 38),Z5504,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2850 127),(R Z6283 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4080 u76 76),(R Z7083 u88 88),(R u15 Z318 15)⟩,⟨Z1155,(R Z5010 u76 76),(R Z7849 u116 116),Z1155⟩,⟨Z2133,Z5840,Z2133,Z2133⟩,⟨(R u127 Z3162 127),Z6458,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4408 u90 90),(R (R Z7207 u82 82) u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1381,Z5173,Z1381,Z1381⟩,⟨Z2341,(R Z6034 u82 82),Z2341,Z2341⟩,⟨Z3319,Z6660,Z3319,Z3319⟩⟩,⟨⟨Z716,Z4764,(R Z7450 u116 116),Z716⟩,⟨(R (R Z1525 u22 22) u62 62),(R (R (R Z5329 u22 22) u86 86) u90 90),(R (R Z1525 u22 22) u62 62),(R (R Z1525 u22 22) u62 62)⟩,⟨(R u113 Z2537 113),Z6146,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3547,(R Z6802 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z162,Z3800,Z6971,Z162⟩,⟨Z971,(R Z4931 u76 76),Z7676,Z971⟩,⟨(R u38 Z1941 38),(R Z5540 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2927 49),Z6328,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z364,(R Z4136 u90 90),Z7107,Z364⟩,⟨Z1199,(R Z5052 u76 76),Z1199,Z1199⟩,⟨Z2169,(R Z5942 u116 116),Z2169,Z2169⟩,⟨(R u126 Z3219 126),Z6512,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u44 Z569 44),Z4548,(R Z7229 u82 82),(R u44 Z569 44)⟩,⟨Z1402,(R (R Z5202 u22 22) u86 86),Z1402,Z1402⟩,⟨(R u38 Z2366 38),Z6062,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3394,Z6715,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4793 u22 22) u86 86),(R Z7512 u88 88),(R u79 Z745 79)⟩,⟨Z1617,(R (R Z5359 u22 22) u86 86),Z1617,Z1617⟩,⟨(R u49 Z2597 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3602,(R Z6826 u116 116),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,(R Z6881 u116 116),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z4838,(R Z7544 u88 88),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5406 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6219 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3882,Z7003,(R u65 Z225 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4960 u76 76),Z7733,(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5656,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u122 (R Z3015 u90 90) 122),(R Z6388 u88 88),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4256 u22 22) u86 86),Z7135,(R u1 Z424 1)⟩,⟨Z1287,(R (R Z5085 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨(R u127 Z3253 127),Z6564,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4686,(R (R Z7287 u82 82) u116 116),(R u79 Z659 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5264,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6094,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3462,(R Z6745 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3725,(R Z6908 u82 82),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4886,Z7593,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1800 100),Z5443,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6254,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4052 u76 76),(R Z7042 u82 82),(R Z294 u86 86)⟩,⟨(R Z1071 u86 86),(R Z4985 u76 76),Z7774,(R Z1071 u86 86)⟩,⟨Z2105,Z5743,Z2105,Z2105⟩,⟨(R u44 Z3091 44),Z6434,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z472,(R (R Z4300 u22 22) u86 86),(R Z7180 u82 82),Z472⟩,⟨Z1356,Z5135,Z1356,Z1356⟩,⟨Z2300,Z6015,Z2300,Z2300⟩,⟨(R u63 Z3274 63),Z6606,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z697,(R Z4745 u76 76),(R Z7359 u116 116),Z697⟩,⟨Z1493,Z5308,Z1493,Z1493⟩,⟨(R u113 Z2525 113),Z6123,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,Z6781,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z6948 u88 88),(R u65 Z117 65)⟩,⟨Z951,(R Z4915 u76 76),Z7641,Z951⟩,⟨Z1917,(R Z5515 u90 90),Z1917,Z1917⟩,⟨Z2860,(R Z6294 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z334 79),(R Z4098 u76 76),(R Z7087 u88 88),(R u79 Z334 79)⟩,⟨Z1174,(R Z5036 u76 76),Z1174,Z1174⟩,⟨(R u44 Z2137 44),Z5848,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3166 127),Z6472,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,Z4442,(R (R Z7213 u82 82) u88 88),Z512⟩,⟨Z1388,Z5179,Z1388,Z1388⟩,⟨Z2345,Z6040,Z2345,Z2345⟩,⟨Z3325,Z6667,Z3325,Z3325⟩⟩,⟨⟨Z720,(R Z4770 u90 90),(R Z7491 u88 88),Z720⟩,⟨(R u126 Z1542 126),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2541,Z6155,Z2541,Z2541⟩,⟨Z3560,Z6808,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3823,Z6976,(R Z166 u36 36)⟩,⟨Z975,(R Z4935 u76 76),Z7688,Z975⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5566 u90 90),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6352 u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R Z375 u40 40),Z4164,Z7112,(R Z375 u40 40)⟩,⟨(R Z1203 u22 22),Z5062,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u122 Z2179 122),Z5958,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u126 Z3223 126),Z6534,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u44 Z581 44),Z4628,(R Z7236 u82 82),(R u44 Z581 44)⟩,⟨Z1406,(R (R Z5206 u22 22) u86 86),Z1406,Z1406⟩,⟨Z2378,Z6067,Z2378,Z2378⟩,⟨Z3403,Z6720,Z3403,Z3403⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4797 u22 22) u86 86),(R Z7518 u88 88),(R u79 Z749 79)⟩,⟨Z1630,(R (R Z5366 u22 22) u86 86),Z1630,Z1630⟩,⟨(R u113 Z2633 113),(R Z6184 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,Z6835,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34774 ok34774)
