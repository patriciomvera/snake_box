import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s35162 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 1062939679261130788) (lf 57349)) (node (lf 14832345229) (lf 1080959579020197934) (lf 14832345229) (lf 14832345229)) (node (lf 120410416439435) (lf 116561118134316) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389500973) (lf 129755190755376) (lf 8389500973) (lf 8389500973))) (node (node (lf 1188963496839159812) (lf 3342675) (lf 16375513136) (lf 1188963496839159812)) (node (lf 12282355879) (lf 1117012567442522202) (lf 12282355879) (lf 12282355879)) (node (lf 134704470319253) (lf 8855392018564662329398) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 1044946177043005514) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 3441023) (lf 1062970471626932294) (lf 1187857)) (node (lf 1369155862660497452) (lf 927847086018904080) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1008927827197329564) (lf 891817738707189768) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8389615707) (lf 9002956938666584981512) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282175639) (lf 105563585798172) (lf 12282175639) (lf 12282175639)) (node (lf 1532061) (lf 8855419023669752184856) (lf 1532061) (lf 1532061)) (node (lf 9003074085041038983332) (lf 1044940126843371540) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050873) (lf 9003074034455920082956) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335435) (lf 3244337) (lf 107763280150566) (lf 1335435)) (node (lf 1269911) (lf 927843788759089210) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 1080981565829988396) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960495) (lf 1062972119552196658) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885902347) (lf 3440993) (lf 115460666966066) (lf 2885902347)) (node (lf 15570600072) (lf 864774701002719248) (lf 15570600072) (lf 15570600072)) (node (lf 14430134471) (lf 1080977173152399438) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028069) (lf 16376389748) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1543675923) (lf 878297594512916496) (lf 15839494252) (lf 1543675923)) (node (lf 133603213598867) (lf 9298167898639304491024) (lf 133603213598867) (lf 133603213598867)) (node (lf 193520556818464) (lf 860268902083624972) (lf 193520556818464) (lf 193520556818464)) (node (lf 14020102025499227619436) (lf 8707601870102859120652) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10330428900450345598984) (lf 100059182366755) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 140750441922720) (lf 864786796436111388) (lf 140750441922720) (lf 140750441922720)) (node (lf 1908841) (lf 12819136548) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 120956211560468) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 107763548586026) (lf 9463472261)) (node (lf 6509830161) (lf 117660630409302) (lf 6509830161) (lf 6509830161)) (node (lf 102158438002440724053245970) (lf 864793394713935918) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695729) (lf 134153237332024) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15944059559941) (lf 3244397) (lf 14093533240) (lf 15944059559941)) (node (lf 26941055131661) (lf 9297861653864642740240) (lf 26941055131661) (lf 26941055131661)) (node (lf 2039961) (lf 1135030264285593696) (lf 2039961) (lf 2039961)) (node (lf 7986667575) (lf 1099008059235991647) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 1080953530431176720) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 981868287690637336) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876131) (lf 909832137485139980) (lf 1876131) (lf 1876131)) (node (lf 16980549853) (lf 1044912086343614476) (lf 16980549853) (lf 16980549853))) (node (node (lf 6107389979) (lf 116553870237740) (lf 6107389979) (lf 6107389979)) (node (lf 1026937276495052932) (lf 7896161312436369653788) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908965) (lf 1004413778718703654) (lf 1908965) (lf 1908965)) (node (lf 3490065) (lf 111060607123476) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 129749620293680) (lf 4765048839)) (node (lf 1368227) (lf 1080977171206242382) (lf 1368227) (lf 1368227)) (node (lf 8929206034056095482002) (lf 9150539919346505515054) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 1099000917779185732) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 3408249) (lf 8560199085085080240196) (lf 5301739535)) (node (lf 61026049777679) (lf 7822203192758487072784) (lf 61026049777679) (lf 61026049777679)) (node (lf 9224371956933029675210) (lf 122606687084582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259515496) (lf 990885385637019656) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268876933) (lf 981891931351760920) (lf 10268876933) (lf 10268876933)) (node (lf 171531867463704) (lf 7822257240352062128152) (lf 171531867463704) (lf 171531867463704)) (node (lf 7852630117) (lf 105013293023252) (lf 7852630117) (lf 7852630117)) (node (lf 2056439) (lf 8707745985290935238668) (lf 2056439) (lf 2056439))) (node (node (lf 1279038238836817932) (lf 136352529055788) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630345) (lf 954863182198259756) (lf 1630345) (lf 1630345)) (node (lf 16040943819) (lf 1062972119015325738) (lf 16040943819) (lf 16040943819)) (node (lf 3490077) (lf 765702100364902436) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3244331) (lf 108862657576996) (lf 286739)) (node (lf 221207) (lf 1135002774548742190) (lf 221207) (lf 221207)) (node (lf 1053955576127045770) (lf 131954281152556) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 1004410480989077554) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1122439) (lf 3408215) (lf 129757136912432) (lf 1122439)) (node (lf 15503646887) (lf 1080987068958376032) (lf 15503646887) (lf 15503646887)) (node (lf 16443416773) (lf 9298239977124063477814) (lf 16443416773) (lf 16443416773)) (node (lf 68727597867109) (lf 14093639762) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035172900632860393480) (lf 107212852977692) (lf 127556905664586) (lf 10035172900632860393480)) (node (lf 63225878470707) (lf 1008911879311720464) (lf 63225878470707) (lf 63225878470707)) (node (lf 1135030266232471708) (lf 12818907144) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980599027) (lf 7231790286609372577804) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 954870333855924252) (lf 12282159239) (lf 12282159239)) (node (lf 2072769) (lf 783712100156801052) (lf 2072769) (lf 2072769)) (node (lf 7047274535) (lf 1099000914557960212) (lf 7047274535) (lf 7047274535)) (node (lf 17249018097) (lf 90169885884436) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3309875) (lf 129753513033766) (lf 7158066364012550996100)) (node (lf 1237135) (lf 1008908582051905594) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339913230) (lf 1080987063388209196) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 122608700391480) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 3539297) (lf 134152364916786) (lf 11476770955)) (node (lf 58827831894059) (lf 9150269686876188377104) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798001593970114710) (lf 1008922877649223764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461525) (lf 1062964973599031378) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422773267) (lf 837748700024881168) (lf 134156257230956) (lf 3422773267)) (node (lf 2007219) (lf 702645107706527768) (lf 2007219) (lf 2007219)) (node (lf 17248821469) (lf 1004393985764278284) (lf 17248821469) (lf 17248821469)) (node (lf 1711438235534524524) (lf 765688905688498188) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 88520954912905) (lf 102258474057763) (lf 88520954912905) (lf 88520954912905)) (node (lf 614467) (lf 864791194482688028) (lf 614467) (lf 614467)) (node (lf 1621357445551800420) (lf 1004418176631062564) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3350935) (lf 882786895388934164) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 127554758180906) (lf 10000375941)) (node (lf 15100813469) (lf 123158188548192) (lf 15100813469) (lf 15100813469)) (node (lf 133605092925651) (lf 927847088032170030) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577312605488510992432) (lf 909834881834975295) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3020136461) (lf 3408241) (lf 16375513144) (lf 3020136461)) (node (lf 59926403964941) (lf 105562780303376) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033349713947) (lf 7896161339924160348238) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130743) (lf 76974940848136) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190542357) (lf 1135014318145765392) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 1134990677302935576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892515) (lf 122610311593996) (lf 1892515) (lf 1892515)) (node (lf 1056887) (lf 97865930522636) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 119857706909740) (lf 14698127515) (lf 14698127515)) (node (lf 12027664488512300269574) (lf 9150666010240467468316) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2040041) (lf 1062972118746890278) (lf 2040041) (lf 2040041)) (node (lf 3277077) (lf 14765162516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 945863679390810160) (lf 11208351879)) (node (lf 1315075282931302404) (lf 1135020368882270286) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 64327135158293) (lf 9150666020136072118318) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332403) (lf 13288333382) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723143) (lf 3539321) (lf 127556503011396) (lf 5301723143)) (node (lf 96218744414351) (lf 9297942718657935556624) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956382669815962) (lf 860268901815189512) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710125199416) (lf 1044909887320358920) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14295408773) (lf 1135014318682636312) (lf 14295408773) (lf 14295408773)) (node (lf 11584834533905444192282) (lf 963875883574804504) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7852564517) (lf 891817739512496148) (lf 7852564517) (lf 7852564517)) (node (lf 2023647) (lf 990902978091761676) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 138551552344108) (lf 121506572230805) (lf 121506572230805)) (node (lf 127556637982856) (lf 1080963973643681836) (lf 127556637982856) (lf 127556637982856)) (node (lf 15772246187) (lf 107764957872176) (lf 15772246187) (lf 15772246187)) (node (lf 3440927) (lf 90163711967268) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 134151425392676) (lf 1204357)) (node (lf 516119) (lf 927848737836482614) (lf 516119) (lf 516119)) (node (lf 5033730061) (lf 1080977167783411756) (lf 5033730061) (lf 5033730061)) (node (lf 138554371817700) (lf 11946156082) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10268844169) (lf 3359067) (lf 11945836594) (lf 10268844169)) (node (lf 15637733541) (lf 1117024662070427760) (lf 15637733541) (lf 15637733541)) (node (lf 121510330671253) (lf 1080969476168351802) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936103172250681444) (lf 1827036) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88520417976457) (lf 138551552344099) (lf 9002956974950468698186) (lf 88520417976457)) (node (lf 11289920813158002606098) (lf 8265069165716397735952) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778327) (lf 1004418174752014344) (lf 778327) (lf 778327)) (node (lf 16846315739) (lf 8559955859918876213260) (lf 16846315739) (lf 16846315739))) (node (node (lf 1253401) (lf 1008913529384468508) (lf 1253401) (lf 1253401)) (node (lf 516155) (lf 927827290380140572) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 860285396368900132) (lf 16577798375) (lf 16577798375)) (node (lf 17248821441) (lf 990885386442326036) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 1044928579018031146) (lf 2483101701)) (node (lf 1826959) (lf 1116999922454822970) (lf 1826959) (lf 1826959)) (node (lf 1071978770998018190) (lf 1135039055815114796) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943791) (lf 1564728) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 3260771) (lf 945863679390810168) (lf 11476885643)) (node (lf 129205167055019) (lf 6715317483540607893520) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101255833) (lf 1080981571198910550) (lf 15101255833) (lf 15101255833)) (node (lf 9298276040563618513108) (lf 127558114336872) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013707411) (lf 927831143100301328) (lf 1062977070173093992) (lf 12013707411)) (node (lf 1351829) (lf 8855139800492854706200) (lf 1351829) (lf 1351829)) (node (lf 942181) (lf 122604942131212) (lf 942181) (lf 942181)) (node (lf 16980599005) (lf 93467883945996) (lf 16980599005) (lf 16980599005))) (node (node (lf 720660063086346376) (lf 12885262371) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1663171) (lf 927847086824210460) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 1062954526426628132) (lf 16712016103) (lf 16712016103)) (node (lf 3211529) (lf 1062930883168108564) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 9003074050948594499626) (lf 13221666949)) (node (lf 15100813457) (lf 136352328081528) (lf 15100813457) (lf 15100813457)) (node (lf 133604958691475) (lf 1008911881324986414) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507192107241) (lf 945863686705791044) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 702640716170477700) (lf 3506545) (lf 134155183489080) (lf 702640716170477700)) (node (lf 59926403915789) (lf 981863889644126224) (lf 59926403915789) (lf 59926403915789)) (node (lf 12765696389844703002650) (lf 8265105231896812109908) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16577781943) (lf 81372987424776) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981044251920580612) (lf 783715955561054232) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 855784546461073558) (lf 7822203197156533583896) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990851) (lf 1098983321835044876) (lf 1990851) (lf 1990851)) (node (lf 974959) (lf 9395699724) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 123158389325868) (lf 14698111115) (lf 14698111115)) (node (lf 15503843527) (lf 954858784151683116) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 105014769418282) (lf 7315742763) (lf 7315742763)) (node (lf 3408153) (lf 990907376675209236) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 13288128560) (lf 7305658333200028598407)) (node (lf 10773348923200854310916) (lf 981902379597906006) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1531287650685304852) (lf 8855274924974350483510) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16443662547) (lf 120959568175174) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 3391869) (lf 9002956971651933814852) (lf 11745239183)) (node (lf 1071961176664260774) (lf 8855256889685120040976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 139103053766869) (lf 1004393985495842824) (lf 139103053766869) (lf 139103053766869)) (node (lf 141303956283625) (lf 107761266884616) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677910023) (lf 107212853051420) (lf 1677910023) (lf 1677910023)) (node (lf 16845856947) (lf 1116998270905679896) (lf 16845856947) (lf 16845856947)) (node (lf 15638241477) (lf 12819005460) (lf 15638241477) (lf 15638241477)) (node (lf 9445859000902036996286) (lf 115458116829196) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813397) (lf 105564794544174) (lf 10805813397) (lf 10805813397)) (node (lf 5302214667) (lf 927843783054671916) (lf 5302214667) (lf 5302214667)) (node (lf 7584194667) (lf 516144) (lf 7584194667) (lf 7584194667)) (node (lf 3178789) (lf 1044925280483147812) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 93469628776486) (lf 1204359)) (node (lf 1319063) (lf 1135007172595253302) (lf 1319063) (lf 1319063)) (node (lf 182523896823820) (lf 1080980466318344236) (lf 182523896823820) (lf 182523896823820)) (node (lf 7584211047) (lf 120959098306610) (lf 7584211047) (lf 7584211047))) (node (node (lf 1138699) (lf 3490139) (lf 108863597101106) (lf 1138699)) (node (lf 15570616484) (lf 5756068777307456864272) (lf 15570616484) (lf 15570616484)) (node (lf 1761367) (lf 8855446063959214129210) (lf 1761367) (lf 1761367)) (node (lf 16712114419) (lf 15838576703) (lf 16712114419) (lf 16712114419))) (node (node (lf 87970662170764) (lf 89619861700624) (lf 14765670482) (lf 87970662170764)) (node (lf 16308953267) (lf 9298113855443775946768) (lf 16308953267) (lf 16308953267)) (node (lf 1827031) (lf 1062954524547579912) (lf 1827031) (lf 1827031)) (node (lf 16846119099) (lf 738667307924226060) (lf 16846119099) (lf 16846119099))) (node (node (lf 31338296188937) (lf 1134996726765027356) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564859) (lf 1080949679992438812) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 891817740586237988) (lf 16577781959) (lf 16577781959)) (node (lf 3195139) (lf 81367618945044) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 97867943788586) (lf 4630618117)) (node (lf 2214830097) (lf 113262785462350) (lf 2214830097) (lf 2214830097)) (node (lf 63227757764691) (lf 7822239238048180518958) (lf 63227757764691) (lf 63227757764691)) (node (lf 8855513644349823500462) (lf 122609640030264) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1155085) (lf 3211625) (lf 13288128568) (lf 1155085)) (node (lf 1053937981793255562) (lf 7895909104260166680592) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 2040021) (lf 1080983770222166106) (lf 2040021) (lf 2040021)) (node (lf 8121147479) (lf 134155385667700) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 981874338628845584) (lf 12013756563) (lf 12013756563)) (node (lf 134152365310100) (lf 105563317174296) (lf 134152365310100) (lf 134152365310100)) (node (lf 1892581) (lf 882810539720867852) (lf 1892581) (lf 1892581)) (node (lf 17249050861) (lf 76969572433932) (lf 17249050861) (lf 17249050861))) (node (node (lf 6107144219) (lf 113260637044780) (lf 6107144219) (lf 6107144219)) (node (lf 5704818693) (lf 1080969474155085852) (lf 5704818693) (lf 5704818693)) (node (lf 16175145189) (lf 1004400584578973734) (lf 16175145189) (lf 16175145189)) (node (lf 3326217) (lf 990899680093700116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 1044932977064558640) (lf 1543577607)) (node (lf 319523) (lf 963883583041880142) (lf 319523) (lf 319523)) (node (lf 8929206034056162730178) (lf 8265069182209072152622) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140753663541480) (lf 1044942878508122180) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 85771571798148) (lf 3277173) (lf 7748524331441874059332) (lf 85771571798148)) (node (lf 26941189349415) (lf 1134986279256424464) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439131) (lf 9150666041026793046100) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440393833) (lf 738665108900970504) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312403) (lf 107215269855256) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 864791194214252568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315726437) (lf 860280997248581652) (lf 7315726437) (lf 7315726437)) (node (lf 2105591) (lf 107761535320076) (lf 2105591) (lf 2105591))) (node (node (lf 10477894764999764770828) (lf 131954482479148) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630405) (lf 1135002771930857516) (lf 1630405) (lf 1630405)) (node (lf 16040960235) (lf 11409285162) (lf 16040960235) (lf 16040960235)) (node (lf 3375389) (lf 1098999265290518548) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9739988966106397196292) (lf 3195219) (lf 14093533232) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 1008926174237950042) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295916693) (lf 981890284097585206) (lf 14295916693) (lf 14295916693)) (node (lf 16846315731) (lf 1098987173548294214) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 3539325) (lf 14765572166) (lf 11745222791)) (node (lf 62125695688749) (lf 8264979093723850162192) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709890928797) (lf 1004400582565707784) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058410315284712) (lf 14765064200) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5838659603) (lf 837759151358033948) (lf 5838659603) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 8855392002071987912728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676901) (lf 945837291984273428) (lf 15906676901) (lf 15906676901)) (node (lf 8658067553) (lf 134149814779916) (lf 8658067553) (lf 8658067553))) (node (node (lf 14832378013) (lf 963877534318641198) (lf 14832378013) (lf 14832378013)) (node (lf 50033081278475) (lf 1080966172666970156) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584194661) (lf 115461539381296) (lf 7584194661) (lf 7584194661)) (node (lf 3309861) (lf 97867541135396) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 107763145932836) (lf 155653)) (node (lf 8117288054694580748428) (lf 1080971124630487086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129206509461643) (lf 117660629778476) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016824881924623630630956) (lf 134153237332016) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731907719) (lf 3391829) (lf 120960372588592) (lf 9731907719)) (node (lf 11745419399) (lf 1135026963804553306) (lf 11745419399) (lf 11745419399)) (node (lf 14832804037) (lf 9298113876334496874550) (lf 14832804037) (lf 14832804037)) (node (lf 68727597867123) (lf 1062960575552520266) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9346855575561) (lf 3473791) (lf 1098999268645961798) (lf 9346855575561)) (node (lf 11216124826914795126800) (lf 954868683783176208) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9298167940976811344028) (lf 1004411577682149384) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389615675) (lf 6051198665889813790732) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429659287) (lf 107215269888028) (lf 14429659287) (lf 14429659287)) (node (lf 2072763) (lf 8855446045267516456984) (lf 2072763) (lf 2072763)) (node (lf 1892455) (lf 1062954525352886292) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 6272631656766815633428) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597579) (lf 3162419) (lf 108862791794726) (lf 1597579)) (node (lf 1269903) (lf 927848738104918074) (lf 1269903) (lf 1269903)) (node (lf 43435743043599) (lf 1117010363385823276) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 1098983324385181746) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3473761) (lf 14765408306) (lf 5033517067)) (node (lf 1400875) (lf 7822104113566684741648) (lf 1400875) (lf 1400875)) (node (lf 16577650899) (lf 1117005970171428942) (lf 16577650899) (lf 16577650899)) (node (lf 16980582645) (lf 120960373481554) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812111379) (lf 878301992559493136) (lf 16376365172) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 9150666003643397701648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1585337444088922144) (lf 1004384090159480844) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 14020102025499227619436) (lf 6272640659568023879692) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 84122774184073) (lf 100066497314860) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 7822203199355556839452) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 11006631972) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293443) (lf 1044916484390125588) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 8560172049193664806954) (lf 10000343173)) (node (lf 10805813401) (lf 117660831973462) (lf 10805813401) (lf 10805813401)) (node (lf 102158438020455122562727954) (lf 7822257252446690033710) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926084153393) (lf 134155384815672) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 24740957921293) (lf 3211631) (lf 1802296) (lf 24740957921293)) (node (lf 59926672416811) (lf 783705503087034384) (lf 59926672416811) (lf 59926672416811)) (node (lf 1117015867253227672) (lf 1117024661869101168) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712130803) (lf 1099008066416705644) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944596496403) (lf 1080971122617221136) (lf 15944596496403) (lf 15944596496403)) (node (lf 30239992635415) (lf 1008889885857513496) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 9396019212) (lf 1925351) (lf 1925351)) (node (lf 16980484317) (lf 1062926485121531916) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537361555) (lf 116561319460908) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 8265096193911231774748) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 12819152934) (lf 16712081641) (lf 16712081641)) (node (lf 3522833) (lf 7748542319452104507412) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 134148203675696) (lf 9597689991)) (node (lf 1400995) (lf 1080977173353726030) (lf 1400995) (lf 1400995)) (node (lf 1744981) (lf 9298113871936450363438) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 909835989198389318) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239499) (lf 3424633) (lf 9002920942854914785348) (lf 3154239499)) (node (lf 91277957943850287122169870) (lf 8264925050528321617936) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191345281055680184474) (lf 122608834625599) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515448) (lf 8707628889501600137224) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14295441557) (lf 1008913529116033048) (lf 14295441557) (lf 14295441557)) (node (lf 1531963) (lf 8855274908481676066840) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 122605479067668) (lf 7315693637) (lf 7315693637)) (node (lf 2056431) (lf 9002893890470824935436) (lf 2056431) (lf 2056431))) (node (node (lf 1279039888305586188) (lf 138546786959395) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1908933) (lf 963870381587218476) (lf 1908933) (lf 1908933)) (node (lf 16040943787) (lf 1098983323848310826) (lf 16040943787) (lf 16040943787)) (node (lf 3522845) (lf 7231889378995314442276) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 14765293604) (lf 77978150488493595035746308)) (node (lf 221199) (lf 1135014320159031342) (lf 221199) (lf 221199)) (node (lf 1053962173196812426) (lf 136352327729196) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 891817741525762098) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731907717) (lf 3424599) (lf 134155183489072) (lf 9731907717)) (node (lf 100617059360903) (lf 1117015865977405536) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295802005) (lf 954868686601748538) (lf 14295802005) (lf 14295802005)) (node (lf 68727597867093) (lf 14966997074) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035244966473436872716) (lf 107214597963811) (lf 129755928952906) (lf 10035244966473436872716)) (node (lf 63225878437907) (lf 1080969473349779472) (lf 63225878437907) (lf 63225878437907)) (node (lf 1826911) (lf 9127583752) (lf 1826911) (lf 1826911)) (node (lf 16980599019) (lf 7453151215494289850380) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 963877533110681628) (lf 14429642887) (lf 14429642887)) (node (lf 16980123805) (lf 819740897712635932) (lf 16980123805) (lf 16980123805)) (node (lf 7986798631) (lf 1004393987374891044) (lf 7986798631) (lf 7986798631)) (node (lf 17249018049) (lf 990882087907393556) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3326259) (lf 1098999266498478118) (lf 1089541)) (node (lf 1564823) (lf 1008913531397734458) (lf 1564823) (lf 1564823)) (node (lf 1071978770998051014) (lf 1117015860944044076) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194319) (lf 108864469516344) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 3162467) (lf 1098999267303784498) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 9297843639466133225488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761493) (lf 1080980471687282772) (lf 1761493) (lf 1761493)) (node (lf 16980549861) (lf 1062972121699680338) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 878304191582781456) (lf 1062970472432238674) (lf 5570453523)) (node (lf 12013838485) (lf 6420169582758764707864) (lf 12013838485) (lf 12013838485)) (node (lf 15101304993) (lf 860280996711710732) (lf 15101304993) (lf 15101304993)) (node (lf 139105067245805) (lf 6567806579146423091212) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805780629) (lf 102265520603180) (lf 10805780629) (lf 10805780629)) (node (lf 680003) (lf 7822239228152575868956) (lf 680003) (lf 680003)) (node (lf 1621361843598311524) (lf 120959098191908) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3482023) (lf 9932570644) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 129753781469226) (lf 11074117765)) (node (lf 10805780625) (lf 123158390112352) (lf 10805780625) (lf 10805780625)) (node (lf 118211795902611) (lf 954868685796442158) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323242032) (lf 13154902084) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 86321394720907) (lf 3441009) (lf 1098993765584617528) (lf 86321394720907)) (node (lf 26941055082509) (lf 927820693310373904) (lf 26941055082509) (lf 26941055082509)) (node (lf 67626072629275) (lf 8265096221399022469198) (lf 67626072629275) (lf 67626072629275)) (node (lf 16577880279) (lf 990868892962357256) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182728842672787832836) (lf 878287699444989976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730988573316399126) (lf 6715398552731947221016) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990891) (lf 1044940126306500620) (lf 1990891) (lf 1990891)) (node (lf 1056879) (lf 8707664920497642422284) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 119859854393388) (lf 12550627475) (lf 12550627475)) (node (lf 12027736546106338197510) (lf 819750793317302316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 1099000915765919782) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 127553281785876) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 120959432949808) (lf 13355835527)) (node (lf 1315106069726666786) (lf 1080980471888609364) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 64327135043605) (lf 9298239972726016966702) (lf 64327135043605) (lf 64327135043605)) (node (lf 7718199347) (lf 14966898758) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 3187075) (lf 129755526299716) (lf 5301985295)) (node (lf 131403384971431) (lf 6863008529720864587792) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709890978005) (lf 1004384089891045384) (lf 123709890978005) (lf 123709890978005)) (node (lf 136905775554793) (lf 1098953083654111240) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7822122132367603810436) (lf 85764860043292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11585104751532957909018) (lf 981890282084319256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778560549) (lf 1004411578487455764) (lf 6778560549) (lf 6778560549)) (node (lf 2023615) (lf 8560199054298754662412) (lf 2023615) (lf 2023615))) (node (node (lf 10537361549) (lf 819750800632234030) (lf 10537361549) (lf 10537361549)) (node (lf 1663051) (lf 1116992771199516716) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 122608700391472) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473695) (lf 882795691481890852) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 990907377748951076) (lf 1335429)) (node (lf 516111) (lf 963877534855512118) (lf 516111) (lf 516111)) (node (lf 7315480589) (lf 1117005965339246636) (lf 7315480589) (lf 7315480589)) (node (lf 138554573168868) (lf 14966734898) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10268844169) (lf 3391835) (lf 107764085456946) (lf 10268844169)) (node (lf 15637733513) (lf 1135039058432458864) (lf 15637733513) (lf 15637733513)) (node (lf 134705007206549) (lf 1116998273187381306) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724918087124272316500) (lf 15570821224) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 720655664502898824) (lf 878285499884830736) (lf 1062970471895367754) (lf 720655664502898824)) (node (lf 11289920815357025861650) (lf 9298086833846011674640) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778319) (lf 120959097962504) (lf 778319) (lf 778319)) (node (lf 16846315707) (lf 8707529812508821061644) (lf 16846315707) (lf 16846315707))) (node (node (lf 13745439023113) (lf 1080953531236483100) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 954848888547016732) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 1004400584444756004) (lf 15638257831) (lf 15638257831)) (node (lf 9482761497348356702400) (lf 8560054943508725055508) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 1062942977795948586) (lf 4630585349)) (node (lf 8191210140627507527822) (lf 1135009371618508858) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 1135043453861691436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 778296) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 3309923) (lf 120959432949816) (lf 13624369291)) (node (lf 129204361715851) (lf 6862891436130552741904) (lf 129204361715851) (lf 129204361715851)) (node (lf 2040023) (lf 1117010368217940054) (lf 2040023) (lf 2040023)) (node (lf 2023543) (lf 129757137592428) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 927848735286345744) (lf 1099008066215379052) (lf 14161191059)) (node (lf 2007205) (lf 783709901133545496) (lf 2007205) (lf 2007205)) (node (lf 876647) (lf 860285394758287372) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 990885385905455116) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269787) (lf 12886237228) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 963875883843239964) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 1062972118612672548) (lf 16712016103) (lf 16712016103)) (node (lf 3227913) (lf 1098959680723943444) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 97860293378096) (lf 13221798021)) (node (lf 15101075617) (lf 136352529645688) (lf 15101075617) (lf 15101075617)) (node (lf 133605361377491) (lf 1080969475363045422) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837160) (lf 1004418178778546244) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 79174300680324) (lf 3539313) (lf 1099008059235991608) (lf 79174300680324)) (node (lf 11068532859376786292748) (lf 1008885487811002384) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12765696389844702937114) (lf 8265123246295321624660) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16577650871) (lf 7748299118475156291592) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046450943836164) (lf 878297595049787416) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974220161190) (lf 8264925054926368129048) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990819) (lf 1099000914021089292) (lf 1990819) (lf 1990819)) (node (lf 974911) (lf 120955674755084) (lf 974911) (lf 974911))) (node (node (lf 14698373275) (lf 131948911886371) (lf 14698373275) (lf 14698373275)) (node (lf 13893165191) (lf 1008901980485435436) (lf 13893165191) (lf 13893165191)) (node (lf 8255266891) (lf 882810541734133802) (lf 8255266891) (lf 8255266891)) (node (lf 3424537) (lf 8707809040083765051412) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3490127) (lf 1044943972181000240) (lf 1122313)) (node (lf 1351813) (lf 1080981571400237142) (lf 1351813) (lf 1351813)) (node (lf 14832804051) (lf 927847088569040950) (lf 14832804051) (lf 14832804051)) (node (lf 16443662515) (lf 1044943978019749958) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 3416479) (lf 1062970471492714564) (lf 13892722831)) (node (lf 1071961176664260750) (lf 9297978747454954586128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733455517) (lf 860280996443275272) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018101) (lf 7748515291257270468616) (lf 17249018101) (lf 17249018101))) (node (node (lf 3691192343) (lf 783715955829489692) (lf 3691192343) (lf 3691192343)) (node (lf 12550758555) (lf 1135012669415194648) (lf 12550758555) (lf 12550758555)) (node (lf 15638241445) (lf 9932890132) (lf 15638241445) (lf 15638241445)) (node (lf 2105473) (lf 14765096972) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682645) (lf 107215270035502) (lf 121506840682645) (lf 121506840682645)) (node (lf 7181393995) (lf 954865381221548076) (lf 7181393995) (lf 7181393995)) (node (lf 62129722712109) (lf 1564720) (lf 62129722712109) (lf 62129722712109)) (node (lf 3195173) (lf 1062939679261065252) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 91263223595046) (lf 1335431)) (node (lf 1319055) (lf 1135014320695902262) (lf 1319055) (lf 1319055)) (node (lf 182526178574348) (lf 1117009263874179116) (lf 182526178574348) (lf 182526178574348)) (node (lf 7584211023) (lf 122610311905330) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 3318163) (lf 990900781618610226) (lf 2885787659)) (node (lf 127554490237064) (lf 684626311150501904) (lf 127554490237064) (lf 127554490237064)) (node (lf 47834326425623) (lf 9150666026733141884986) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576213) (lf 15839256684) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87970662170760) (lf 79169333854224) (lf 129756465823826) (lf 87970662170760)) (node (lf 12550824083) (lf 8855401004873196158992) (lf 12550824083) (lf 12550824083)) (node (lf 1827023) (lf 1062972116733624328) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 738667308461096972) (lf 2072701) (lf 2072701))) (node (node (lf 84626873552489231146975240) (lf 1135014318951071772) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564855) (lf 1116978477548273692) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 1004411579561197604) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 882786895388868628) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 11408965674) (lf 2483200005)) (node (lf 6509830173) (lf 116561118134307) (lf 6509830173) (lf 6509830173)) (node (lf 50033618214931) (lf 8264961095818015064110) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974385) (lf 14765514808) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559947) (lf 3260777) (lf 120959567183928) (lf 15944059559947)) (node (lf 1053944578863022218) (lf 8264843985735028801552) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1745049) (lf 1117012567241195610) (lf 1745049) (lf 1745049)) (node (lf 8121147447) (lf 1062977068226936936) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 981891930814890000) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 927825091356885016) (lf 1499191) (lf 1499191)) (node (lf 1925349) (lf 1004410478438940684) (lf 1925349) (lf 1925349)) (node (lf 17249050845) (lf 882782497342357516) (lf 17249050845) (lf 17249050845))) (node (node (lf 3959644179) (lf 113262784528428) (lf 3959644179) (lf 3959644179)) (node (lf 11953940565910645915652) (lf 1116998271174115356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145189) (lf 122606687027238) (lf 16175145189) (lf 16175145189)) (node (lf 3375377) (lf 8560172037099036901396) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 107756703383600) (lf 2617319431)) (node (lf 352291) (lf 981897981551394894) (lf 352291) (lf 352291)) (node (lf 8043744303020015894674) (lf 9150512897748741242926) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663525096) (lf 1062957277017636932) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1171471) (lf 3309941) (lf 9002902928456405270596) (lf 1171471)) (node (lf 26941189349391) (lf 6715398548333900709904) (lf 26941189349391) (lf 26941189349391)) (node (lf 138003542139083) (lf 9150666047623862812768) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440393785) (lf 7231862342004387381256) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14295408787) (lf 927848735823216664) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136281) (lf 8855256894083166552088) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852597349) (lf 105013292957716) (lf 7852597349) (lf 7852597349)) (node (lf 2105583) (lf 7748515293456293724172) (lf 2105583) (lf 2105583))) (node (node (lf 10477894764999764770828) (lf 136347495268387) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15637995717) (lf 837769590141796396) (lf 15637995717) (lf 15637995717)) (node (lf 16846266603) (lf 120959098241066) (lf 16846266603) (lf 16846266603)) (node (lf 3391773) (lf 9003074038853966594068) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188959098322862084) (lf 3227987) (lf 1802288) (lf 1188959098322862084)) (node (lf 10847144912193109418018) (lf 1008926176385433690) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 121510330785989) (lf 1008911881861857334) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315699) (lf 1099000917913403462) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 3359103) (lf 127556637229126) (lf 13892706439)) (node (lf 62125695688721) (lf 8855274904083629555728) (lf 62125695688721) (lf 62125695688721)) (node (lf 139103322218653) (lf 105012487716872) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056315) (lf 127552476479496) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 878304192388087836) (lf 5838921751) (lf 5838921751)) (node (lf 1581243) (lf 9150539907251877609496) (lf 1581243) (lf 1581243)) (node (lf 16443547845) (lf 120959098060820) (lf 16443547845) (lf 16443547845)) (node (lf 8658034801) (lf 990907376138338316) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312397) (lf 981891932828155950) (lf 10537312397) (lf 10537312397)) (node (lf 58829174300683) (lf 1116994970222805036) (lf 58829174300683) (lf 58829174300683)) (node (lf 8389533805) (lf 122609640030256) (lf 8389533805) (lf 8389533805)) (node (lf 3326245) (lf 990889785562644516) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 990899681167441956) (lf 286725)) (node (lf 270363) (lf 1116988376039227438) (lf 270363) (lf 270363)) (node (lf 1053962173398212802) (lf 119859653066796) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091627) (lf 134155384815664) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731907719) (lf 3424597) (lf 1098993765584617520) (lf 9731907719)) (node (lf 15503581351) (lf 1135026965952036954) (lf 15503581351) (lf 15503581351)) (node (lf 16443482325) (lf 8855446061760190873654) (lf 16443482325) (lf 16443482325)) (node (lf 66528306159701) (lf 1098989372571549770) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 26939175854093) (lf 3506559) (lf 115462277578826) (lf 26939175854093)) (node (lf 1369155862660481040) (lf 963875883037933584) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1135030266232520860) (lf 909832137216704520) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8255332411) (lf 6272559594774731063308) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 927831143905607708) (lf 12282159251) (lf 12282159251)) (node (lf 16980074653) (lf 9150666008041444212760) (lf 16980074653) (lf 16980074653)) (node (lf 7449944167) (lf 1062972117538930708) (lf 7449944167) (lf 7449944167)) (node (lf 17249050849) (lf 738671705970737172) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335443) (lf 3195187) (lf 111061815083046) (lf 1335443)) (node (lf 1564827) (lf 954870335869190202) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339946054) (lf 1135024762163740716) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 110620845065368920025317422) (lf 1099000916571226162) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9597722763) (lf 3490145) (lf 127555295051826) (lf 9597722763)) (node (lf 32438747504683) (lf 8264825971336519286800) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134423) (lf 963886881375436884) (lf 14430134423) (lf 14430134423)) (node (lf 16712114405) (lf 122610312167506) (lf 16712114405) (lf 16712114405))) (node (node (lf 3422724115) (lf 837748699420712976) (lf 129757942218856) (lf 3422724115)) (node (lf 1466533) (lf 9298239956233342550032) (lf 1466533) (lf 1466533)) (node (lf 1585337444088922144) (lf 860277698176778252) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1711438235534573684) (lf 91268860657676) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 10268893333) (lf 100060054863916) (lf 10268893333) (lf 10268893333)) (node (lf 565315) (lf 8264925057125391384604) (lf 565315) (lf 565315)) (node (lf 66528037642341) (lf 14966620196) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 1098959680723877908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 8707746001783609655338) (lf 11074084997)) (node (lf 10805813393) (lf 119859653664858) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020456222074355730) (lf 8264979110216524578862) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323242088) (lf 891820491177246788) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1946296333) (lf 3285391) (lf 15570108472) (lf 1946296333)) (node (lf 24741897609229) (lf 819734300642869264) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 1135039060378615920) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791))) (node (node (lf 46730922074131) (lf 1116999919636250640) (lf 46730922074131) (lf 46730922074131)) (node (lf 65424633258023) (lf 1080947480969183256) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990887) (lf 1004418175020449804) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 1098955282677366796) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361547) (lf 117658683621420) (lf 10537361547) (lf 10537361547)) (node (lf 56630687948871) (lf 9298113862040845713436) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081641) (lf 14966636582) (lf 16712081641) (lf 16712081641)) (node (lf 3178773) (lf 8707773011286746021908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 909834881834975280) (lf 10134560903)) (node (lf 1466531) (lf 1117005970372755534) (lf 1466531) (lf 1466531)) (node (lf 64327135158341) (lf 8855446057362144362542) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896979) (lf 1004413780866187334) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723147) (lf 3449251) (lf 115461874925636) (lf 5301723147)) (node (lf 91277957943850287122137102) (lf 8855220860888101011472) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956933029675162) (lf 1826879) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543863466164280) (lf 74770549178376) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537312389) (lf 1080971123154092056) (lf 10537312389) (lf 10537312389)) (node (lf 67623924949019) (lf 927847086555775000) (lf 67623924949019) (lf 67623924949019)) (node (lf 7315693605) (lf 882810540257738772) (lf 7315693605) (lf 7315693605)) (node (lf 2056383) (lf 108861046964236) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 138549404860460) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613961) (lf 981884780365135916) (lf 1613961) (lf 1613961)) (node (lf 16846250187) (lf 105015306240048) (lf 16846250187) (lf 16846250187)) (node (lf 3359007) (lf 93469494558756) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 127554355527716) (lf 1106053)) (node (lf 516123) (lf 105565331415094) (lf 516123) (lf 516123)) (node (lf 8634058124478159274122) (lf 138551351017516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957302051044) (lf 1004411580500721714) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10268778629) (lf 3490135) (lf 1062977062656868400) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 1135030262339436640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443416725) (lf 981890284366020666) (lf 16443416725) (lf 16443416725)) (node (lf 66528306045013) (lf 1802431) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10035244966473436872712) (lf 117660831105059) (lf 134153975529546) (lf 10035244966473436872712)) (node (lf 11289668611578869858322) (lf 1116998270368808976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 794719) (lf 14966390792) (lf 794719) (lf 794719)) (node (lf 16980599003) (lf 81373255860236) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 981874339434151964) (lf 14429905047) (lf 14429905047)) (node (lf 2072733) (lf 837755296490553372) (lf 2072733) (lf 2072733)) (node (lf 6912794663) (lf 860280998322323492) (lf 6912794663) (lf 6912794663)) (node (lf 17248952545) (lf 8707601874500905631764) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 872488965) (lf 3359031) (lf 93462246850602) (lf 872488965)) (node (lf 1826967) (lf 1080966176089964602) (lf 1826967) (lf 1826967)) (node (lf 999912930287337614) (lf 1135030259721961516) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194287) (lf 122608834625592) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 3195235) (lf 909834881834975288) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 702640709660016656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16711868629) (lf 1117009268706312276) (lf 16711868629) (lf 16711868629)) (node (lf 16980549845) (lf 1098993770618060882) (lf 16980549845) (lf 16980549845))) (node (node (lf 10134659219) (lf 105564056190992) (lf 1098999269451268178) (lf 10134659219)) (node (lf 16443138213) (lf 864776900562878488) (lf 16443138213) (lf 16443138213)) (node (lf 1153045214564941984) (lf 765688908842614796) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067245789) (lf 765688906225369100) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10268876937) (lf 102259078152236) (lf 10268876937) (lf 10268876937)) (node (lf 1614019) (lf 8855256896282189807644) (lf 1614019) (lf 1614019)) (node (lf 1621361844068098150) (lf 122610311790628) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3383707) (lf 945837291111645204) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 1098999266766913578) (lf 13221601413)) (node (lf 12953329817) (lf 131954281570416) (lf 12953329817) (lf 12953329817)) (node (lf 133605361361107) (lf 963875885051199534) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323209264) (lf 13154115652) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 86321394720901) (lf 3457393) (lf 127558113624120) (lf 86321394720901)) (node (lf 59926672416805) (lf 954842291477250064) (lf 59926672416805) (lf 59926672416805)) (node (lf 12765696389844703002698) (lf 8855446074954330406990) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16577880247) (lf 6051198663690790535176) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980732527781374738436) (lf 89620398571544) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 6862972505321892069400) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925315) (lf 1044957718492545036) (lf 1925315) (lf 1925315)) (node (lf 1007735) (lf 882782497342423052) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 123156241842220) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 837765192095219756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 105014769352746) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 129752305074196) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 1044942872669356080) (lf 11208417415)) (node (lf 10773348923200854310916) (lf 1117009268907638868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1531287650685304900) (lf 864793395250806838) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16577896691) (lf 945864786217418822) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 3219847) (lf 134153572876356) (lf 9731956875)) (node (lf 131403384971407) (lf 864791193677381648) (lf 131403384971407) (lf 131403384971407)) (node (lf 139103322218715) (lf 860277697908342792) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712130805) (lf 97865662087176) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237015) (lf 89620667007004) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 1008911879848591384) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906709733) (lf 909832138022010900) (lf 15906709733) (lf 15906709733)) (node (lf 1958111) (lf 8707773006888699510796) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230797) (lf 837765199141748782) (lf 121506572230797) (lf 121506572230797)) (node (lf 6107553867) (lf 1135007169977434156) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 108864469516336) (lf 1941613) (lf 1941613)) (node (lf 3490079) (lf 891802890870849572) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 6567806593440074252326) (lf 1597573)) (node (lf 86441664369572614215221262) (lf 981891933365026870) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315431437) (lf 963886874261880876) (lf 7315431437) (lf 7315431437)) (node (lf 1957999) (lf 945860937054306354) (lf 1957999) (lf 1957999))) (node (node (lf 1187977) (lf 3440987) (lf 8707746006181656166450) (lf 1187977)) (node (lf 15637717129) (lf 1135039060579942512) (lf 15637717129) (lf 15637717129)) (node (lf 134704470204565) (lf 8855419042361449857082) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101522781798484) (lf 15570108511) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 720655664502898824) (lf 734172510832263184) (lf 1098999268914397258) (lf 720655664502898824)) (node (lf 12550856883) (lf 8265096187314162008080) (lf 12550856883) (lf 12550856883)) (node (lf 1843423) (lf 122610311561224) (lf 1843423) (lf 1843423)) (node (lf 16846250203) (lf 9002677717688710758412) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759301641) (lf 1080971123422527516) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 963856087935975452) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 882810541331480612) (lf 16040911047) (lf 16040911047)) (node (lf 3162371) (lf 8707628896098669903892) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 1098971775351783466) (lf 1409392645)) (node (lf 1318945) (lf 1135014320964337722) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 6863008546213539004462) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1826872) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624500363) (lf 3342691) (lf 1062957271447273528) (lf 13624500363)) (node (lf 837765199679471754) (lf 864776900026007568) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761433) (lf 1135024766727454806) (lf 1761433) (lf 1761433)) (node (lf 8121147507) (lf 129757339156588) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013723795) (lf 954870333050617872) (lf 12013723795) (lf 12013723795)) (node (lf 2007189) (lf 819738698689380376) (lf 2007189) (lf 2007189)) (node (lf 942183) (lf 105012756152332) (lf 942183) (lf 942183)) (node (lf 141304224719069) (lf 8560054939110678544396) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378259) (lf 12885450796) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 981890282352754716) (lf 1613893) (lf 1613893)) (node (lf 1908967) (lf 1098983323445657636) (lf 1908967) (lf 1908967)) (node (lf 3260681) (lf 7453367392674450538516) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3227975) (lf 11945787440) (lf 1105927)) (node (lf 8265006124671490523280) (lf 138551351337084) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 120410953375891) (lf 1116998272382074926) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507124990184) (lf 120959433957444) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 85771571798154) (lf 3178869) (lf 7453376426261984362564) (lf 85771571798154)) (node (lf 11068532857727317475340) (lf 1080943082922672144) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 104576584825607806998102042) (lf 9150593983432754987092) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9150697582724241866934) (lf 9002677715489687502856) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981046451145187332) (lf 878304192119652376) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1107989974220161174) (lf 8855220865286147522584) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8929278100447367282850) (lf 860277698713649172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457138689183988937637950) (lf 1062926485121597452) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 131952334995500) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14430036103) (lf 1080959575597105196) (lf 14430036103) (lf 14430036103)) (node (lf 8255266859) (lf 891817740988891178) (lf 8255266859) (lf 8255266859)) (node (lf 3473689) (lf 1044956069761974292) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13745036271623) (lf 3539279) (lf 13556596784) (lf 13745036271623)) (node (lf 1876133) (lf 1117010368419266646) (lf 1876133) (lf 1876133)) (node (lf 14295916741) (lf 954868686333313078) (lf 14295916741) (lf 14295916741)) (node (lf 16577880275) (lf 1062958376529264710) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 3441021) (lf 1098999268511744068) (lf 11745222795)) (node (lf 1071961176664227982) (lf 864793392700669968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103053766813) (lf 122604673695752) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114409) (lf 9002893888271801679880) (lf 16712114409) (lf 16712114409))) (node (node (lf 5838675991) (lf 878297595318222876) (lf 5838675991) (lf 5838675991)) (node (lf 16845856939) (lf 8855364980474223640600) (lf 16845856939) (lf 16845856939)) (node (lf 16443613413) (lf 14966489108) (lf 16443613413) (lf 16443613413)) (node (lf 8658067577) (lf 127552744914956) (lf 8658067577) (lf 8658067577))) (node (node (lf 10805813389) (lf 954858789453594670) (lf 10805813389) (lf 10805813389)) (node (lf 7181262859) (lf 963872580610506796) (lf 7181262859) (lf 7181262859)) (node (lf 8389501035) (lf 778288) (lf 8389501035) (lf 8389501035)) (node (lf 3227941) (lf 1098968476816900132) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3522863) (lf 11140464678) (lf 1597575)) (node (lf 1564833) (lf 105565599850554) (lf 1564833) (lf 1564833)) (node (lf 182526178525196) (lf 1135023662652096556) (lf 182526178525196) (lf 182526178525196)) (node (lf 7584210991) (lf 1044940128856637490) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 3375457) (lf 111062620389426) (lf 5033271307)) (node (lf 127554490237064) (lf 6420151563962208682000) (lf 127554490237064) (lf 127554490237064)) (node (lf 12618104422856248672278) (lf 954876383585796174) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549875) (lf 15838576735) (lf 16980549875) (lf 16980549875))) (node (node (lf 87970662154376) (lf 107212047745040) (lf 134154512400466) (lf 87970662154376)) (node (lf 16308986035) (lf 8855446040869469945872) (lf 16308986035) (lf 16308986035)) (node (lf 1843297) (lf 1098983321566609416) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 7231862344203410636812) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330320810210796666888) (lf 95668450738220) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564847) (lf 1134992876326191132) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 909832139095752740) (lf 15503777959) (lf 15503777959)) (node (lf 3227907) (lf 9932505108) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 120957688021034) (lf 4630683653)) (node (lf 2214797329) (lf 116561118134339) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020456222141603906) (lf 8855256906177794457646) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856946281) (lf 127556167467064) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140957195) (lf 3309929) (lf 13556596792) (lf 1140957195)) (node (lf 8633913991695749628042) (lf 8855139796094808195088) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2040033) (lf 1080987068757049440) (lf 2040033) (lf 2040033)) (node (lf 7986896951) (lf 1099005865245966440) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161436819) (lf 1008895936393117712) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 954846689523761176) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990885) (lf 891817738975625228) (lf 1990885) (lf 1990885)) (node (lf 139104664527069) (lf 9395634188) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107127827) (lf 116553870049315) (lf 6107127827) (lf 6107127827)) (node (lf 15369674949) (lf 1135012669683630108) (lf 15369674949) (lf 15369674949)) (node (lf 16712016101) (lf 1004410480183771174) (lf 16712016101) (lf 16712016101)) (node (lf 3408145) (lf 8707745989688981749780) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 458800) (lf 4764803079)) (node (lf 417827) (lf 1008919577168183374) (lf 417827) (lf 417827)) (node (lf 8929188018558074372242) (lf 8265096203806836424750) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 1062972120760156228) (lf 1990771) (lf 1990771))) (node (node (lf 1140973575) (lf 3252619) (lf 111063828348996) (lf 1140973575)) (node (lf 61026184060971) (lf 6862972500923845558288) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510733373595) (lf 9298240000213807661152) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440295481) (lf 90169080578056) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86321931657349) (lf 963859940656201752) (lf 86321931657349) (lf 86321931657349)) (node (lf 171527639580696) (lf 9150404799263056248856) (lf 171527639580696) (lf 171527639580696)) (node (lf 7047258181) (lf 81370236190740) (lf 7047258181) (lf 7047258181)) (node (lf 2105567) (lf 990899679556829196) (lf 2105567) (lf 2105567))) (node (node (lf 1279039888305635348) (lf 136350381572140) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13356277897) (lf 105565330522156) (lf 13356277897) (lf 13356277897)) (node (lf 15906726091) (lf 1044940128319766570) (lf 15906726091) (lf 15906726091)) (node (lf 3440925) (lf 8707610890496253411364) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188963496369373188) (lf 3277139) (lf 15570108464) (lf 1188963496369373188)) (node (lf 10847144907794593103878) (lf 1080983768276009050) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 134705007206611) (lf 1080969475899916342) (lf 134705007206611) (lf 134705007206611)) (node (lf 16309182643) (lf 13556768842) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 3383707) (lf 129755660517446) (lf 13892968591)) (node (lf 62125695672337) (lf 9150422809263519252496) (lf 62125695672337) (lf 62125695672337)) (node (lf 139103053717661) (lf 882810539452432392) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615731) (lf 129751499767816) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893331) (lf 105563585536028) (lf 10268893331) (lf 10268893331)) (node (lf 12953542813) (lf 9298113859841822457880) (lf 12953542813) (lf 12953542813)) (node (lf 16443547813) (lf 120956211945492) (lf 16443547813) (lf 16443547813)) (node (lf 8658034785) (lf 9002956940865608237068) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572181645) (lf 1008901984982138926) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233317385788735498) (lf 1135009369000722476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 14765514800) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162407) (lf 11006312484) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 8707745998485074772004) (lf 155655)) (node (lf 270359) (lf 1116999921649516590) (lf 270359) (lf 270359)) (node (lf 981897982089117834) (lf 123158187999276) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091621) (lf 882810542271004722) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268778631) (lf 3359063) (lf 127558113624112) (lf 10268778631)) (node (lf 12282290311) (lf 1080987066810892384) (lf 12282290311) (lf 12282290311)) (node (lf 14832803989) (lf 9150666024534118629430) (lf 14832803989) (lf 14832803989)) (node (lf 68727329415253) (lf 1099000918181838922) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 26939175837705) (lf 3539327) (lf 14765604938) (lf 26939175837705)) (node (lf 1466419) (lf 981890281547448336) (lf 1466419) (lf 1466419)) (node (lf 1135028616763703452) (lf 1004413776705437704) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8255135803) (lf 666609714423037964) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 927848736091652124) (lf 14429642899) (lf 14429642899)) (node (lf 1581213) (lf 9298239960631389061144) (lf 1581213) (lf 1581213)) (node (lf 7047274567) (lf 1098983322371915796) (lf 7047274567) (lf 7047274567)) (node (lf 17249050817) (lf 7231862348601457147924) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597587) (lf 3277107) (lf 127554489745446) (lf 1597587)) (node (lf 1826971) (lf 981891933633462330) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339945998) (lf 1117012562409111596) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 107764957872184) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 3514795) (lf 129754318340146) (lf 10403029131)) (node (lf 32438747488267) (lf 8855121781696298680336) (lf 32438747488267) (lf 32438747488267)) (node (lf 14430036119) (lf 981901279884951636) (lf 14430036119) (lf 14430036119)) (node (lf 16712114389) (lf 1044950575089516626) (lf 16712114389) (lf 16712114389))) (node (node (lf 5570207763) (lf 837759150552727568) (lf 134155988795496) (lf 5570207763)) (node (lf 1466517) (lf 9298275985030361579536) (lf 1466517) (lf 1466517)) (node (lf 1585337444088922144) (lf 1004392886252634124) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1711438235534573676) (lf 8707610877302113878028) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 10268893321) (lf 107214597963820) (lf 10268893321) (lf 10268893321)) (node (lf 581699) (lf 8855220867485170778140) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 945860936114782244) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326211) (lf 97866467393556) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 8707755008982864412714) (lf 13221568645)) (node (lf 12953329821) (lf 119859855229018) (lf 12953329821) (lf 12953329821)) (node (lf 120410953392339) (lf 8855274920576303972398) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991999184944) (lf 1004411581708681284) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3020038157) (lf 3375473) (lf 15838576696) (lf 3020038157)) (node (lf 59926403964965) (lf 837748699420786704) (lf 59926403964965) (lf 59926403964965)) (node (lf 67626072694859) (lf 1135043458425127032) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130775) (lf 6051162634893771505672) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944596496389) (lf 1134996725959720976) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 1116976278525018136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892547) (lf 120959097995276) (lf 1892547) (lf 1892547)) (node (lf 1056891) (lf 7231925394598193938444) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 117660831105068) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504854511682) (lf 8855446047466539712540) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1974505) (lf 1004418176765280294) (lf 1974505) (lf 1974505)) (node (lf 3195157) (lf 115458653700116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 13153894448) (lf 11208302727)) (node (lf 1351717) (lf 1135020366734786638) (lf 1351717) (lf 1351717)) (node (lf 46734814781461) (lf 9298167915131978907694) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896947) (lf 13289119814) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154239495) (lf 3506553) (lf 14765555780) (lf 3154239495)) (node (lf 91277957943849737030778894) (lf 9150368766067990708240) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9224371956933029609626) (lf 860264503768612872) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259417144) (lf 9127198728) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14295474325) (lf 1116999920173121560) (lf 14295474325) (lf 14295474325)) (node (lf 67623924883483) (lf 954868684320047128) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852564549) (lf 1004410478975811604) (lf 7852564549) (lf 7852564549)) (node (lf 2023663) (lf 111060070252556) (lf 2023663) (lf 2023663))) (node (node (lf 10537361557) (lf 138546787147820) (lf 10537361557) (lf 10537361557)) (node (lf 1908873) (lf 1008906378532012076) (lf 1908873) (lf 1908873)) (node (lf 16846250155) (lf 12818251824) (lf 16846250155) (lf 16846250155)) (node (lf 3408159) (lf 8707628904894762926116) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 129753378816036) (lf 1138821)) (node (lf 188431) (lf 107215270101046) (lf 188431) (lf 188431)) (node (lf 7315480645) (lf 1008919572671741996) (lf 7315480645) (lf 7315480645)) (node (lf 138554573168874) (lf 909832140035276850) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1122437) (lf 3539287) (lf 1099005860212703280) (lf 1122437)) (node (lf 11208532105) (lf 1135030264486920288) (lf 11208532105) (lf 11208532105)) (node (lf 134705007206597) (lf 1008911882130292794) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329300565) (lf 1802335) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 79724190736521) (lf 119859854393379) (lf 990907380299087946) (lf 79724190736521)) (node (lf 11289920815357227327522) (lf 1135012668878323728) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 778331) (lf 945860934235734024) (lf 778331) (lf 778331)) (node (lf 16980598971) (lf 7748299120674179547148) (lf 16980598971) (lf 16980598971))) (node (node (lf 7896026202252887867526) (lf 1008895937198424092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138551351525532) (lf 105563585609756) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040927463) (lf 105014366699556) (lf 16040927463) (lf 16040927463)) (node (lf 17248952513) (lf 765693304271880212) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 11408900138) (lf 1409359877)) (node (lf 1564815) (lf 1080971125435793466) (lf 1564815) (lf 1564815)) (node (lf 1071978770998050958) (lf 1117024657037197356) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 111063492804664) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 3228003) (lf 13153894456) (lf 13624270987)) (node (lf 102816082649227) (lf 6420169578360718196752) (lf 102816082649227) (lf 102816082649227)) (node (lf 1843415) (lf 1135023667215827028) (lf 1843415) (lf 1843415)) (node (lf 16443547861) (lf 1099000918718709842) (lf 16443547861) (lf 16443547861))) (node (node (lf 10403094675) (lf 107215269789712) (lf 9003074072938827055186) (lf 10403094675)) (node (lf 16443138197) (lf 7822122132363240767512) (lf 16443138197) (lf 16443138197)) (node (lf 843877) (lf 105012756086796) (lf 843877) (lf 843877)) (node (lf 16980599021) (lf 7231889365801174908940) (lf 16980599021) (lf 16980599021))) (node (node (lf 10805780617) (lf 107214866432044) (lf 10805780617) (lf 10805780617)) (node (lf 1630403) (lf 864793393505976348) (lf 1630403) (lf 1630403)) (node (lf 1621361844068098148) (lf 1044940127917113380) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3178761) (lf 120956211626004) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 8707908131370195288106) (lf 11074183301)) (node (lf 12953329809) (lf 131954483134576) (lf 12953329809) (lf 12953329809)) (node (lf 120410819158163) (lf 981890283560714286) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132188991536) (lf 14966882372) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 702640716170477700) (lf 3482023) (lf 129757136912440) (lf 702640716170477700)) (node (lf 59926672416781) (lf 963849490866208784) (lf 59926672416781) (lf 59926672416781)) (node (lf 12765570287405265141786) (lf 9150666037728258162766) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16577781975) (lf 7231790284410349322248) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046451145187346) (lf 107212584615960) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 135801968418983) (lf 864786796167675928) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925283) (lf 1062972117002059788) (lf 1925283) (lf 1925283)) (node (lf 1007727) (lf 909804095509299212) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 123151745310764) (lf 12550627467) (lf 12550627467)) (node (lf 14430101703) (lf 105564793585708) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 860285396771553322) (lf 7315742795) (lf 7315742795)) (node (lf 3375385) (lf 134150351650836) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 1098986069003108400) (lf 13356032135)) (node (lf 1315106069256880132) (lf 1135023667417153620) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1531270608053633044) (lf 7822257256844736544822) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16846332147) (lf 1004418178912763974) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 3375485) (lf 990907379896434756) (lf 9731956871)) (node (lf 855780147877691534) (lf 8264961079325340647440) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709890977949) (lf 1004392885984198664) (lf 123709890977949) (lf 123709890977949)) (node (lf 16712130793) (lf 9127264264) (lf 16712130793) (lf 16712130793))) (node (node (lf 1677910035) (lf 85766403620892) (lf 1677910035) (lf 1677910035)) (node (lf 12550824107) (lf 1080969473886650392) (lf 12550824107) (lf 12550824107)) (node (lf 16443580645) (lf 1004413777510744084) (lf 16443580645) (lf 16443580645)) (node (lf 1958079) (lf 9002920912068589207564) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 878304193596047406) (lf 88521223348365) (lf 88521223348365)) (node (lf 7181295691) (lf 105565598990380) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930667) (lf 111063492804656) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522847) (lf 11006246948) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 765703199876530214) (lf 1138823)) (node (lf 1319067) (lf 1080971125167358006) (lf 1319067) (lf 1319067)) (node (lf 182526178574404) (lf 1008922871206674476) (lf 182526178574404) (lf 182526178574404)) (node (lf 7584211051) (lf 1004418177570586674) (lf 7584211051) (lf 7584211051))) (node (node (lf 1253513) (lf 3473755) (lf 7453376416366379712562) (lf 1253513)) (node (lf 11141415048) (lf 1135043458626453624) (lf 11141415048) (lf 11141415048)) (node (lf 9003002017000365523092) (lf 9150566947541339553850) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028083) (lf 15571083368) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 79724123619464) (lf 878287698908119056) (lf 9003074068540780544074) (lf 79724123619464)) (node (lf 12282388627) (lf 8855391997673941401616) (lf 12282388627) (lf 12282388627)) (node (lf 1827035) (lf 1044940126038065160) (lf 1827035) (lf 1827035)) (node (lf 16846250171) (lf 6272631652368769122316) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 1116999920441557020) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 1008892084880769052) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 1004410480049553444) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 9002776801278559600660) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 801734195918815274) (lf 2483134469)) (node (lf 2214830105) (lf 113262583898190) (lf 2214830105) (lf 2214830105)) (node (lf 50033618231379) (lf 864791195690647598) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 115461539381304) (lf 16040714415) (lf 16040714415))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 1098986069003108408) (lf 7453250302387237781643)) (node (lf 1053944579064422562) (lf 7822122127965194256400) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1843413) (lf 1008926176184107098) (lf 1843413) (lf 1843413)) (node (lf 8121147495) (lf 134155184103540) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 14161207443) (lf 14161207443)) (node (lf 16443023509) (lf 837753097467297816) (lf 16443023509) (lf 16443023509)) (node (lf 106994141370981130044981282) (lf 122604942196748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653533) (lf 8707628891700623392780) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959660571) (lf 13087801388) (lf 3959660571) (lf 3959660571)) (node (lf 6778691653) (lf 1008911880117026844) (lf 6778691653) (lf 6778691653)) (node (lf 136905372803301) (lf 1099000915631702052) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293449) (lf 107762072190996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 120958224842800) (lf 1006706695)) (node (lf 303139) (lf 138551552901244) (lf 303139) (lf 303139)) (node (lf 133605092909203) (lf 1135012670891589678) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541484) (lf 122610312052804) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 85771370446980) (lf 3195253) (lf 108864805060676) (lf 85771370446980)) (node (lf 1433647) (lf 1116971880478507024) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 9298167936022699835476) (lf 121510733439179) (lf 121510733439179)) (node (lf 2039929) (lf 6272631650169745866760) (lf 2039929) (lf 2039929))) (node (node (lf 10268876947) (lf 105564056256536) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974220062870) (lf 9297942723055982067736) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1876069) (lf 1004393986301149204) (lf 1876069) (lf 1876069)) (node (lf 2105595) (lf 1098955282677432332) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 131948912074796) (lf 1286173) (lf 1286173)) (node (lf 8486466157489704943750) (lf 1116988373152940076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 909832139498405930) (lf 7181262891) (lf 7181262891)) (node (lf 3490073) (lf 1062970468271489044) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3162451) (lf 120959835652144) (lf 13745036271621)) (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 16443416787) (lf 963875885588070454) (lf 16443416787) (lf 16443416787)) (node (lf 16577880243) (lf 1062972120894373958) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 3506557) (lf 9003074065242245660740) (lf 13892706443)) (node (lf 26941189365777) (lf 7600896307069098344464) (lf 26941189365777) (lf 26941189365777)) (node (lf 139103322218709) (lf 860285394489851912) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249018089) (lf 111059801817096) (lf 17249018089) (lf 17249018089))) (node (node (lf 3691175955) (lf 878301993364799516) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109995) (lf 8265096191712208519192) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 945860935041040404) (lf 15906676933) (lf 15906676933)) (node (lf 8658067569) (lf 129751768203276) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506840682637) (lf 954870335063883822) (lf 121506840682637) (lf 121506840682637)) (node (lf 58829979639883) (lf 1008908577555300396) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930661) (lf 1826864) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260709) (lf 7453286336677250744356) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 1062940778772693030) (lf 1204363)) (node (lf 1826977) (lf 107215270133818) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 1008923970718318636) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 1062954527366152242) (lf 7449960527) (lf 7449960527))) (node (node (lf 2885804043) (lf 3408225) (lf 8560199075189475590194) (lf 2885804043)) (node (lf 15570616456) (lf 6862873421732043227152) (lf 15570616456) (lf 15570616456)) (node (lf 12618104422856248573974) (lf 1008919579114340430) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443662549) (lf 16375513183) (lf 16443662549) (lf 16443662549))) (node (node (lf 1204243) (lf 783715955024183312) (lf 15571058792) (lf 1204243)) (node (lf 133603213631667) (lf 9150593946049359642640) (lf 133603213631667) (lf 133603213631667)) (node (lf 193522637217886) (lf 1099000913752653832) (lf 193522637217886) (lf 193522637217886)) (node (lf 70926889558125) (lf 90169349013516) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428900450345598996) (lf 107214061027372) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17248559265) (lf 6715398554930970476572) (lf 17248559265) (lf 17248559265)) (node (lf 9076870068535266164902) (lf 1004413778584485924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260675) (lf 945837291111579668) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 1062942977796014122) (lf 4630814725)) (node (lf 6509830169) (lf 116561320345684) (lf 6509830169) (lf 6509830169)) (node (lf 102157552558725185994768402) (lf 9150404811357684154414) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084186217) (lf 129755190755384) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1946263563) (lf 3342697) (lf 1062960569982206008) (lf 1946263563)) (node (lf 26941055131685) (lf 9150287701274697891856) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843353) (lf 1117015865776078944) (lf 1843353) (lf 1843353)) (node (lf 7986798647) (lf 1099008064269221996) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 1008913528579162128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 963853888912719896) (lf 31339772796951) (lf 31339772796951)) (node (lf 1876163) (lf 1004411577950584844) (lf 1876163) (lf 1876163)) (node (lf 16980549869) (lf 120955674689548) (lf 16980549869) (lf 16980549869))) (node (node (lf 3959644171) (lf 116559171977260) (lf 3959644171) (lf 3959644171)) (node (lf 14295801989) (lf 7822347314543632957468) (lf 14295801989) (lf 14295801989)) (node (lf 16712016101) (lf 1004411579695415334) (lf 16712016101) (lf 16712016101)) (node (lf 3457297) (lf 108861583835156) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 14764408880) (lf 4764852231)) (node (lf 1351843) (lf 1008919579315667022) (lf 1351843) (lf 1351843)) (node (lf 8929206032956583854226) (lf 8855392014166615818286) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255348851) (lf 1098986074036666436) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154255887) (lf 3375481) (lf 990902981849858116) (lf 3154255887)) (node (lf 26941189316623) (lf 864786795630805008) (lf 26941189316623) (lf 26941189316623)) (node (lf 138003407855771) (lf 9298276037806919712880) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528306077753) (lf 8707601867903835865096) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537345173) (lf 963877532842246168) (lf 10537345173) (lf 10537345173)) (node (lf 1405189058262908952) (lf 864793393237540888) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 7047258149) (lf 860285395295158292) (lf 7047258149) (lf 7047258149)) (node (lf 2105535) (lf 8560172032700990390284) (lf 2105535) (lf 2105535))) (node (node (lf 1279039888305635340) (lf 136347495456812) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1908935) (lf 927841584031383596) (lf 1908935) (lf 1908935)) (node (lf 15906726059) (lf 1062954526829281322) (lf 15906726059) (lf 15906726059)) (node (lf 3473693) (lf 765702099828031524) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188963496839159814) (lf 3293523) (lf 15838576688) (lf 1188963496839159814)) (node (lf 10847144912192639614982) (lf 1080983770423492698) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510330785941) (lf 1135012671428460598) (lf 121510330785941) (lf 121510330785941)) (node (lf 9224480056519836713138) (lf 122610312101962) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 134153707094086) (lf 7600842263877932630150)) (node (lf 1369121227842879504) (lf 9297996761853464100880) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1135030266232520916) (lf 1004410478170505224) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389615723) (lf 134149546344456) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893319) (lf 105564056289308) (lf 10268893319) (lf 10268893319)) (node (lf 16980123835) (lf 8855401009271242670104) (lf 16980123835) (lf 16980123835)) (node (lf 15369543845) (lf 122610311659540) (lf 15369543845) (lf 15369543845)) (node (lf 8657969249) (lf 1062970467734618124) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832345237) (lf 1008913530592428078) (lf 14832345237) (lf 14832345237)) (node (lf 129207314800843) (lf 113262583201836) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194605) (lf 127556167467056) (lf 7584194605) (lf 7584194605)) (node (lf 3211559) (lf 120957285367844) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p35162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x138628b84e087830eb41e0440d87621032203c3b1080d10161d88404885b146c216442b8a3610aa218c51b08610d4e1cd835286af0e6c1ab435987360d6222cc3b308b10de61cc8378851b098414642bb84c60aea230c3b308c1116e1d9845a89531464254435187360d421aac39b06a90c8e1328322857b098c15e43d7875e0f5a204c3b10811102e1d8840a88bf0ecc22f44e98a2e13a2272c51709c9138e28b84e289cf145c2735137876244da296c5150a5948661d79218a3db0ecc8f651e584c647920d4c39b0351125602884948fb71434291889f11e61f6c1c881b722c2077c06d80b9022548ce0cf923191421f4e47287d28fcf1f9c10a522f807a0eea446c8a7111920be472882ea45b01a4119522b8c5a194a914c0f1244f092c08d52258d26488e1dd884d11b548860929084a43f1f2c46d521d8aee0f0290dc1d10f494866037859d07ad485e07c80f500510eee1d283ba88bb0ecc22e5215836e0772909c46921dd081e3be8511200a10dc448889311fa23cc44e8889040e148a908c1b70a22401421b8891112623f447987d911120774103c2070939483e3be920da40208ec45481dd0fc721143f1500583821c1c21b84d09f173e2c80245278a1a149a905c6290c4e1552904c39b03020d42903c23b240b14343be85230dc2480e45088e391ca238a900c50d0476148a8ffccab196210dc65c4f6f881e10547b751fd9fb243d4233912ca3f71d643b08744a10b0e9401e815123a60eea22ec67d08b936266c48eaf08ce39827d2d06f1f4a119c842445d827a11728c4c783231247ac2aa51f9876217a42aa51f7842e08840d8480f8ba2026c29b82ab116a210c40751f5843e08b40d851f380a60f028f8c13308bd47be28c8515098547b628b851908b147ae2cd85970ee10c4612e8310a3d3090c0d85013876604cc22e4f8b9f16119c80951898f0646228f3c3b308b91ede2c3805d0b5601f445e866791361eda2c5c0df05c90d162c58667068a14dc13f87a9116947962f480b505750bd61ce82f4a3c715742d551e185e2477e31a86310aa90e863c883a0a3bb3da47ae840f1efd476e2ae83baa3b3097c1aa828ca3af1ddc39251d5882243ca426c89b1099458e093803b08d2458c8ae81508f97226c3e551d3909e1f3642187cca3a315b42c991aea39f18741ca82fb01be0b8a464c8f111e623228e6c61d0bfa192a292c50d0efe14928e5c8070fe147268d787810ee1471e1d7851b0a320f5a8e2c25101b1208e05182aa823b23ac4114117823a086c08b51c3827a11821a3c393068d47063d88848a37f00cc0168f58a37b0ebc03580fd07ad40e612d825d207146ee0558406a37307240e28406a36f14640c38029038608ca40ac8fd102946d6286852503b646ce44f91b191e61f6a42ec85d10d546be38587090aa946b612780d981e2046a06ac0d5001e03628d5c0ab081146a683f840f20e9469e1cb878b074146968d190eb233243728d1d1a30822103c7bb51a3a21610547b351a18bca102420280210e22155277bcef11dfa103c77b519f872e0e828cec20b0215466e0dc84d2a333104c2078f58885f146c07e842ea32f02ac20551959de23bf420a8ec8a3273dcc890841521cd46462b6918f8bba1832452c8a71149463602491530051462e38381c106d546263138770a30f094c1d0518581e2093c089518388d604940a951818abe09ba8bfc58d00c20f328bec26d22f701ec8bcc7f30f6323b43d851778c5a195a8bac2570fe209ba8b9c20101ad45c644388fd0f9d45be3cb8846a2db1d0c307427184ae00dc1688270a2d7033c0f281ef0465230646e88c0a2d307d408880ce8f431e8446c869483531b4c0c68354834706a40d18232a2cf154429e83c0a2cb11a40938152a2c715a413851618476457e10a85230fca23f444e515d8fee1f2646287c8a2b71f5c45388e6a2b318ac32b51578436086417a876706ad45561c981730d760d24373882d11fa237a3d2c70d09c91bde05480ce8ddf1bbc37b87708cb70ec43d246558caa1d6c32d47a58bd202d4204479b8ab61ec43db879b0f4a235c45e86930a6a16aa8a9c12f025a08ca8a8c82311d62352217c637085d0bce1ce82f2a29f146c31b8432a29b06040d8514b8a3610ba402c3311f391ea63d4880490b3226c42c485d91fa231a428c8eb10b91e5e3cb8850a293214447588b6a28f1f7c433c8cf10cd12561d68494900f23ac403487d8f4221f28a2c5870795450e2d588b98f3622e2413c7a1104d214e3cd88528fff1ffc4768824a28323b43ff44958af612541e042ef873a0bba409c813119e1f7a3fec8eb0ff9202646e8808a27f16242d547bf9146184e46787be830f061c0c580288c1f184c29d860ea27b06240c28028a27705fc0be8028a2731c340e484e49fe71804063841a8f5b195c2b686588427084c105870306da1c9c3d5c83711fa23ba045c61d0efe143c06f82410a4a227445187ad0f5622443df88cd09a6042c209864a8107020c04580289fbf3cdc79482d120653cde16682cb057e3cda78ccf191fe60b247ef5137838a072420550bf8eba1d6c1d783b1086542d685a90bf082a42b285ac413082242d2136c25704d944d6527892f05f627ca781c06900da08ca763c04d07813b167638ec5005a00c47814ec59d8e3b3401b8ec49d8f00bc01a803b1d8d) (ReplayFast.packedGroup 6 0x4b0e96183ba8f8717ec3e153078f1a4ab2982c5c70c564b6a981c887113a149a980c095022546de06691b68f3f05c40b78311104e1e7a97fc1c3038a00a297ec277053d1fae30987eaa5f7224c43652f18c3a037c44e88a3102a184c46691cf25e2042a97cc6cb0ee14bde1f692f58c46109a33bc6770ee14bce31182e2a5e30b2432552ef8b564bb645c87f2a5d741ac20890768f87037c30e87c2a497492c08552e984724a948c152e78c26228c29052e58f4e227429052e3836e1c0c1b652e18f1a14b296fc5df056d4b761658f30a5b71e3c32c52d9854a0db293fc78524fd4b5e3c891d0a5ab229428f52d38a4e48c40d052d18efe48f491a52cf81864afa966c2ef05ea18c415d52cb81aa3cf2964c1b7258f077c962d1b1113e1482961c7fb109d4b063df8526a57f0bf406f82a50216473c95ec8150f754aee048824b25464ae611481b0a56f1c1c1f684d2a56b44f41ab52b381d610a2958c71909d14abe31692ad8b8e1962955c09525214aa604a91aca4d308ec17e80c3246a49a4451820b0c26042a953c6c102f6127a952c1b70476227c8d880c503bd4a8e048824b02254a860c08354a4c7186c931529f9e3e3cc415f8f3ca53b012406843218e260c8294dc0ef02350c860e5832106f14a6604a91c4a4eb17ec3bb81b90e020fb4393927509a51f763ee87d3033d1f9e8d887e691f31c9c3f1c7e311f14a5e2e39186a52b025408b52938b8e1952948c0f302354a3e1688f30a51b0704383836ca517077c921810aa51306041ab52878126489a942c7790c024a0e91e8526a33b46740ef528182ea068293fc24909f614b293ec1c909cd49ee30d8426822b088c08a52798e02134a93bc3e1023549d642188f6a4d308ec93452738482186c92bd2570c9549c638189030c3a0a9492ac8c7102a20dc92a82e284271c0c393821311de2054171526f879e10b2936c14903b9193e1b682a305e51926327874b0c9149ae07882f2a4d348d48d981dea4cf229440d526581e24922931c0e1084d49860db81dea4bf02ac06b525d83be46cc293525b8e1a139a92cc2510a59495e9268526a4ab082c1b652538c2248aa928c201022d493e0dc8701086e1342926c8a511a1492e43587baa49318b417952478c6e0bca922c7cd0fdd490e30987dea48321f4425523f8e021342464c8c90e4d48f6393923b91b2227a91cd2350f7e04321d0c39707414786458889ca3b71e9c44e406587ae0fa2031c06300ca08ca8eac7a30fd94746126919ea39b085445a48d3818a17ec3bb82390f87042c32587c311a546d63158430a343159c912519b8e0223aa8c4c0e10219461e3158658a3071de42934f9b88ca3e6a8c0c6f7019e03d4177517d919a192a8bac62d05e145ae1b69169908222a28b1c7250ac21c9a3edc23b0fb545861309188a2af159c8ba5155809245aa407c25b101d45162869160840f1ae4103434584b20d12802c39d23c1241e11d91b4920b00c48be45238efa148a481c777239924061ad915491ff143c80248fd88264752479c03323b5162e1ca858a91e309848e848ed84ae458a411c5d7104523ae287919a91cb08748ab48dd8f1a461a467c3a72289229e12b9180913701048b4489987624682422c03d23050c3612e830c84d3095c13442e3872a0b8a156c25b05590aae12d82aa87fb0ea41fe43c7874e0f1a1e6c3a707990d261c9834884ff096413f427b84b209ea13ec25904f90b961ca82e486970e4c1a542e7872a0b9a137c25704dd09ae12b826a86270974189430f84ba0c3a220c3ab08810f261d383c887970e9c1e5443d875610f2222c3ab088910fe1d5843e899f143c26744d38a1e134a213c513084d133628784cc8fd321143f44841908a2102419c84510652076422881c8f8721143e14215914e08523f0c8a70fc121a6453886890e7229c4394843914e22623e0c8a70f811f5e45387d68017210c00547fb90861fea3dcc8430f7120ae421882a8f47226c3d1487f913621fa466c8cf119921c646788709033233c40c488591ca2212445c8e51115236647988f0912723cc449488391e6220a432c8f310c920e64798838902323cc40848b191fa22c23d3c8fd0f4d224647e8890910f23f4443486b91fa21aa41bc8fd106d20b647e882c918b231446c4835918a20d242fc8dd10bd208646e88208c4b23b431248ab91d622aa3cac8eb0f2921de47588768eab240c3aa48fb920e1d52461c8ff0ea922d64828754916724043aa48b191f61d52312c8c30c4914de4588536915f22bc29b48ad915a14da455c8ab0a6d1fbe45a85368fdb22cc29b42158fda08523f5c7eb04291fa63f782148fcb1fa410a47a78fca0852005c7a700151e8e3d1800a8f3f1e7c005479d8f3a002a3ccc79900151e563ca800aa46f014424883c086d30e441b4436b87220daa1b6c39106d9135628784d489a3143c268449d8a22127224fc511093d109628984248853144c21444438756110a28fc50d0a3d14862868520a43b0eb490e521b8a2e486a3d2c5170f490e8612983a09d8f0eb476351f3875a47ca8fcc26323f147c61d991f0a46b090429251b9876246e28ddc3b12375470e33e91c2a32f0ec48cb518b8722462a8d5c3b1235545fe1d3917ea2cf01348b3513989ea44e2178c39d05e110ce28d8432856b098c15a42b984c60ae215bc263056d)) (q (ReplayFast.packedGroup 6 0x1cca22d43b07d1510e3358da707360e7420a8dab1a4a11f4a20c4d70156117c2058019287f150c146524b80661054207924aa87b105420788a72497161c02e87f10ff21fcc3cb86671172233c03e807b0b5208f407086410c7a492a6efc399073a17a405a82bc9baf09b43f98def1172346632085a899ef1fec453402b9b8650ec1cc839b073a00ac29c85570a7614f42bf85710af615dc1468055002e006403382bd064633dc1de8d191cf23af47118db51d7e378c1d3858704ba00c42e882c704da1fc43cb88ab079a19ac24c8d41a3ce3ab268cc39907360c8c1ce82bd1a32382c6c88e1d1b9e387c1d3858704ae00c42e882c704da1fc43cb88ab079a19846a04d199cce3a4c1d3866304ba0e641ce82bd0b0e50f43cb88ab1a32233c6ef841f0b9e10246eb543d8fe23684741c031114d34662c383a70f2e22ac46785d70ba2107c2048e8299ef347468c8d011a2e33b46798cf70ba20e9c2c38257058e198c45587f104d54fd697685a89d1b00441e04e0f8e821ac2695c55f25de229a045c1c10e0e022a04ed17900f900ae6e1809d005534168bc826c8f47144c0758214813b120c7464047824a4fd2015d43b07321dbc117839b073a47cc1e0800d001e00440158051008e013414685430a8a160c2da82bd013a10c420443a990fe1fe204ec39907360c8c69587a3075202746b88d091cce368402e839907360c8c12b8d050f2e1e541e68127024a350624c91e71c2934163d787f100f6031c9ed47a39ada398c6eb8d051b3a383c1d3825b058a026c02e81250f464f6a695cd4b1a4234f46998d4119ce349469583a704ba049402e80a3114e1e8e3d187f8a8770e6c1ce94398b3a01bc14654378076065c9fa54358a8650ce00b828ca86317748cb542f802e0342a16c1fb01a150ae2b89236a853161c1e3542789ae465aa12c201071d508e2bd93e6a84308041cc8397283f1d041c7541d88d60eeaa07c57b281d506e241921ca8331fdc4628690a82f0e6c1ce8397282b30dc1ad8b4ea8270e345c754118ce21ac2a07c48f1d8d50361cc839b281704f433e8322a81317743045407998650161ad8c7ca8070ccc37c540187320e749fb53ff832e1eda9fec39718154fee1cc839d25bd487e0a8921f0d254fe62bb93e6a7ef02a415a53f582a2457445353f38b0e4fc602e83cca7df00ec0a8915d04dd4fb62c391e2a027128480953eb8af612249f353e9918a1fda9f3c04707814f963318692a7c719c48f8534f8c3a4d3a9f0c3910e0622c29efc26304c20bc233dc78f23a119de33d8676a7bb1c0c39353db807609a2045c2fb01154f663c69258a7af1a6c35491dea5eb03ac97a53d590fa14da9e9c6b902ea127a9e8c8a51086149c10284d2a79f1c049a1c77904764d0a9a4c24101c24d2429353cd806215a49e5c07d279345e413753c78b420fa29e2c1d30e3213929e1c77926854f0607680ef00514efe0db93bd8e060daa99bc253266d4eee1f69106a613090498453b9849e469a9dbc37d25994ed615292e2a76705d435c849ca7630e1c06b53af8ad60eea9d6c5fd11f14e9e45088a311c623349d386e6a75717ec9d4c703250545a68b48526a74f1d4432248338a4e4e6c41988a8a74b44f4014831706a94636054826323194e8e05480d6a74308ec0dc925ca6d708ec9b550df86b6437a8b5c703036e45aa9cfc1b70476460c381916aa73b2fa49cdc35b02e61aec1a45399a7323ce41668f1aa7330b441678fe8a72f3d541659000a40b1a2c9025395a3ca098c27480b1039a0aec2a68028a7270e44381861b11614e462fe8728a71f0634254538d8e024a0a9c5c23f03414e0635c86e2a3bb05cc0ba8be2a1bf05cc9c048fda3ba23f486f841522254e2609d813704654e1e3819284a70b2d242fd8b44a70718042ff8b86a7031df4969c23f25a53256381870119294dfe3ad919ea6fb003400b80d6838f0e640e38232a6f713bc29643d381f618ac1e953798eae1c4c38b87ad0aa94dde3bf85fd26a14dd631b80fd08614cf60bd933ca6e70a94946537183e2454a9b7c0a926db177c15c52d18e0e4b429b5c1b70e0e4cc61b6933103bd4da611c8777018a1f0a8cec2390f821f848ce5365818a4d929b3c0e126cb08e49b1d18326c31efc085535f81f20a2c17a47eb8fd6042a9aec24126b74b0408653598082033a8afc50d02ea457a9abc05b04fd4cfe31b933ea6ab0bbc1148358a6a7179c15d53518e021c9a9a7c2fb0c951f763ee81e2a69b4cc40ee534b830a0d429a4c427268f21c44515345847e4d0e293923b0e49084e1528212a5071de49415341a42e0bd2271c3b30762138a99fc0fd05e94b4615291cf25a20db299ec6c1068d4cee21791e5248d4ce63f48874a66f1e442965335a33e1d643ad9328a6671f8c0ef53318fc220fa968c839102d23e60db870311f2077a8bec5fd05fa1de491a92d111461d3c8be532f9ee60b2c805532d872220dc3d3836b02da0c1c1aa532b917222b2993c28105e20bbc3b39326a6530a0417a932784520d5a992c1bb06d5491e07e9246a6471e8c40653218b5622e4424531f80e64c7613b931b8b420a7a98cc09502351f9e0ba87e6a5c309249705317809a487298ad23b0a4d4c4e111811aa62346a4833530f91162282925d24b084d0f4e1e98430a61b05240ed530b9126227a984c0e10215) (ReplayFast.packedGroup 6 0x479a3f6c8590fd91a160db920e87e30fc4733828f28761a147228cfd117e22f43338de91c4e346401783311ac922fea1d8e450b0e389c73385ab0dbe36ba342d43b07360e7434288bf006609cc67d8e2b19e6017403d810101a6035400b80ab051a38bc29c8543081e38fc1c6861099f750ec34288bf04e600cc1d2943507320e6c1ce8cfb1a32375412d8d1700fa020402a8101020e0a3469e85450b06034c199801f015639e41918e630dbe382c2eb91e31a97198c9954d17832e345a68cc75f0ed6017470e807b280606441cd83971a324ff46a0c35b17b934661ce839705ee505c62a4cfb806637b470e81970662356a679ce2b1bce34d402e8cf2917f0ccc1478d1d19f63464147944b23c622f442683bb08d622fa68cc28f007a22fe1988ce88d0b1ee445f828f0d0a00cc01e944b19d20cdc67d91e28d0b50d4147943b04ea0ccc3dc884f07761a1473c846b1a2f0cc46b446858f72213c1dd868508c622fc3d78797074a161c9f685a90dbe33ec31d8de31c06017412d8641079a346424c8d4b0c1a175c051854b11561e5421c811f1a811a1645f83a51c8238ac6e88d170b0e4fb412d85a90d0a18ec3f78ddd8b9618326a5c58727da16a436f863b231e3a1268ccebf244239d268bce3f1c56161c68c43f19cce39646ef8ddd051e345c01983f1051e38f46a5943b1ce6345c02e807b00fa04040cb80d503f6360267bc5430c210fc61478ddf1bba38f475d8d4b04b650ec7398d1700ba00cc1d2839b073a1ebc3dc884f07760fc4146801701ae080475843f188c61e5c2a2858319ee0f2c1e68e8107de0fc424c88ab0f2a10e408f91e71d4d352e6ff8d17045e08741cb8d4b02260b04a1fc10715913aee6ff8d17045608bc10e804f009636040d88d4b0226065c16081071535377e6ef8e8127f6103c75d543587320e6c1ce8ebd856e50d415a4e679cce39642b383331d79399e2ae855b1b5f0ccc72f40478056011c6d7855f0aba36526d7ce590ad636ba023c0471d2534063b7875f0cb1011e6e1802b1b42011c3af876b1cce1b5c37c85750d4650fc01f826f1b9a1fcc45c8d01288f01cc1504d01a8760e6c1ce944b1a02169c033863b051a51162a186089ccf370c0158da1008e399ca2383a5007e09bc3fc87f3109a22e4a2288f308c611aca1d839b073a51242c18587051a35a4738800d00aa00649e6819103fe05aaa24d1e30dbe38c2a22c0471b4200fc13787f311720e6c1ce944b288a019c14685390a86510c2d454478056511c13593fb1ba60afc6f454478fe622e46e1943b005639142c385ab0dbe389aa21c63b0c19399e6e1802b1b42011c73384632886363601f8d8ca88700ac72f85750d5a50fe6e1943b005639142c3943f0fe622e42d4863b0c1d50fe1cd839d04de00c467e861100ce50fa733c02b1b42399c45f87fb04de00fc01d8e5f066a3592733cdc3005650ec7338e450b0e16a46e1802b008e397ca20c63b0e7e39b62ba86b10a961822733cdc300563684023943b007e09bc3fc884d0776510473c8e67066a35a2733c57508ce39b473886711ccd51062c385a91b8600ac023863b07360e741508067051a50f629c85430c194fd61cc839b02620c8a976c1752702456e8ad819ea4431b7c9f65157866a36d2754c5dd23553a6e2ba8e678e7a1ac2728c4d708b1387e23592209b9b00fc6e6826e9c3b017403e4cfb9a3a1b7c67d4dd78076065c9e54cf3820e01ea023c04719e639646ca8e5b287639142c38de91c4e0b3432086df04d64bb42d34cf3808e399c7498cf31b6200fc71f826f0dbe37363f988b927d933ce7498cf31b4117d62fa88aa9b1b4b0c1374cf3807e095c2c383a504de455c3fc87f3109a22e41dd93ed0b521a142f888aa808f50ec1cc839b008e363470e8cf30032019c19186731cbe39e468e8db51d7e00cca1e4cf39c3a33cc6e64d8380ba065c03e4cf387320e6c1ce828d0a8a0c8c098940d2876360c6798d991cda375c6b44d839b623aa46c18dd7807e229c23392c299e70e641cd839d051a1514191801f0b06150c6d083a504ae00fc45387f10ff21fcc9258797109a22e420783bb0b52375c2f8840919e622ac20f8439078d3876a1d8e071c16364470f803f114e161c3f988b90b5219046f24dcd9cbe0ca47034d8d9d7a0ca470e4047808e3a4a67bc5430b0646ac20f83ca808f0e6c1ce94471b1a512c67b8e5f19fa396c0338de91c4e0a3416686410a72150c2a2826b0fe21fd43f9811d118222e42d386d71b9a118c23b848d1ca23594335812b0076011c1ad83109b9b396c358871b1b9a180c2e88dd299ef33dc74d4dcd87320e7415b4cf7807e512c2078dd71bbe33dc2e585d12886373432093f504d933de2078dd719ee19743358cf29baf00fca2594491bad33ce6ef803f07360e74a268cf31a1e0b1c13687f9109a0eec20a84631a265104673544d807e512c1cd839d00ce0a342a1944304da1fcc45c85a90c8237e420a8dfd284e34ba68ccd191bcd33de01f83a52896097467b87eea89750ec1cd839d0b06161c14680671a0151263b283990ede0e6c1ce94430a8617ac14680170569510e1cc839d059a0b1c15b8dcc9b1b511ca1d839b073a36546768d991b6a36c403385871b1e0a3432085450b5222dc6c6840f1b3936361d2825d1bbe36342e894431155399ea1d8e66a88f))) (q (q (ReplayFast.packedGroup 6 0x1412733c5190a2e146c2038405003e152c2304e638a2e146c72ac0b50bd21032725c7410a0539163a085049c7f145c28d8407080a003c29d83c081d31d2c29340e581ca03a43ca4e3b91b21c8a71bc5190a2e34da717c35506ae0c64715c2890aa9388e07592f29c33145c28a81ff0a01383e3bf92351c1749343264d4d9a0a020245dc8c51175349e6938d4c9bb71cf427f4d538a32145c69f4d498ce247b269fc13308b534de1d991c29a4f382c2ae8d49109e21243fd88b91bb634dc36f8d53066609bc6934d299a7e48646944e0b807e00f469383311a4535266a48ddf08c6121c1dd803d1a4537b628b851b1bc717742024ddf8a2a145c3a184fe9bb7157428c851b27da34fc90c913f1a5137563bc87289ba34bac79f4dc38cd21c0c1894dab8dc6480c2934d9984c2097c14c4d918a1a1a2c29192030dc522fe9c488be822b085c08a4d8780c209f26c0c3e3054135ee38684e09aef177c3084d6d8bbe18326b4c5dd0811358627f81c90a11357e27f85091ab307242744d558b12016c13e4d3d8be216a269ac58700ba0f2a699c5870b553486369938e9183007c06b460389ae47c213dc27b0c0636844608d098ad63662460c56b007e118c961427b9b420fc413d802a8c0736841f8802b0c0609ee7038d391aca500401d81251ba62304684827a9a1f007c0694ce98ad2198c137831119cf04743f8427b99ce1fc413785310a5e0c443ff827a99cf1ff408e8d0e91830fc4703802b067a389a301cda107e200ac01f856b0c0634cc69081251a6a0cf413787f10ffa0474188853504fe016c0308ce707c234f2301c399072e36d43018d5f08d638646e18e228c0736d46ac860300560e6c1cb88c108ce11ac6748eb71d623a8c2b786710dea37443584ce98ad600fc13787f1023a0ce401582770e820a642358467024a00ac2b78ce91b2238dc358833d0cba0c42460cd811af650846c3802b1aaa16341ef8d688c07180c4604d558ad600fc1d2802b04b2198c232826f1aee1fc445585cb0bae509c6b648c1805616242b5803f1ac20cf413787f10ffa355413d46038ad600fc235826f0fe21ff430182010056162471d833d1b5609ea301c02b0ad600fc13787f511820e641cd8397071e180c3a08dd18e7e38ec759833d058e2f72301c39707320e3c38d8eb70e863afc16385d10c0619047014d59a8020e641cb8d5908d6376c6f18dc38402507a6dac56b1b1936c62b5803f04d936ae16c8dfc8f471e8c45a4da7a802374a6cec5dd0c21355616c8d5a9a8f0c4c415c82b0fdd349691186949a3b14ec2a586b08f531ea44274d0f84f621fe29a831087e3343c19283f1065236d21f8cd0f281a0c946d386611a8e34946ca846507e24fd46aa839910fe1a5438d8d9c90ff00f4232922287e3152c29e83f11b6234746d543f190fe0fc46e1487f90fe370e1938d5490ff152ca068da708ca198443f88db0d2a1c6c6e1487f8cc221fa6e1c3991b3b0e5ca128daa90ff119c43f8443098a103c8cb8d9c9b5f065c8424d479a1e351c2b383251b29351e6878329064a36d2687cd470ad615a46874d99807e09ba6c8c4670dea3ab26c7c01701a535c6008801f01a1354602d93ca9a8f392c01f8327281a0e641cb8d471aee34841948d8708ca198413787f7118a1a5438d838f040235ea6a3ce4b007e503413787f9109a50746c6846706523ab268ec7430c2134662328e369a2f1b7c3494d0f8652397a684c2d91bd133b600f832284d30bdc62940798b0e16a2023c67123cd00ae6e1802b008e0a44149807904d23424687803f006633b2687c29122ae37cc2b58d0f04dd344e0fd80d69a1f1fe4426866707360e742c9828d00aa343c03e82931a25343e1498d0f1a270cd468e4d0f83220e6c1ce8593051a006402a800d066a01ec1dd810708c635440fd816a9a1309a403c83351cbd09a603c8e3107360e742c9828d00aa0a4c1488d091b2a33f46f48d650062065c03e87b10fe609a415f94351ba534261cd839d0526164c146801900aa0a44a1d8d091ae200fc2b5826f0ff221341dd846308ce346468b81971a1e344a68cc3990736503419186731d59345e01f856b04de1fe43338d1708ce118c6eb8d0f9a1e33a619c856f19d1345e7388e1d1a2534261498291287636646768d551b6a00cc0cb856f1c3a1ed43e483f102a2118c2338dab1b4e33a637a86711c1d0fc609281271b2250346d340799c620e6c1ce8593051a005c02a800d05260a44a1d83f100f2159c6748d9919da3554019819708d638748e083ba99d3342467481971ae134262b3803f04de1fe4333807d19d333a42358d0880f3365467e8de91aca15a4018819704de1fe433380790202041c0698d3887e30e6c1ce8593051a005c02a800d05260a441f88d9519fa37a42b4803104de1fe43338e5500f604040838d3903fa03421f8c39b073a164c1468019002e015400682930522159c1f88d1708c636ac6898dfd007e09bc9e687f90322199c0b5807b020e07ec6a34d178ace342401983bb19f6213c08087fb285a09bc6c781071a4934262b38d8d19d90fc61cd839d0b260a3400c801700aa0034149829107e234240fe80d699f700cc67d4d098ace33cc6c78ced1a4a00cc0838cfb8776470403d4cf38ace36321f8c46303fe05ac0c88da1279a3422023c02b1b860fc402348bf88ee) (ReplayFast.packedGroup 6 0x116a731ce631a2211a42478d1e9cc705047628da50abe398c9e48e1c9cc7157c2318055032209bc3f988b91ce216aa716ceb908d23a926e0ce831a6a36ee42c87f89b1700bc6c14d2988c647ca670c75d0a2a14643b491f50df2130a0a6ce731b1605342ae8e0d00a6155c1e0814d0ab639ec2ae8e6e829b398c71685a11ce6362c45d8e75029a33841d68eab1cf6370423185a11ce6362c45d8d291cc638b401781510f96236c34986df1b753aae670848902993386706814d08c6398c71685a11ce6362c45d8ce11ceb065c6dd4ce19a5242120a6ce6b0b4239cc6c588bb0282398c71687e50f360eac670814d00a639d20a6ce731b16168445d814d1cf615f467087e50f360eac7318e2d02820f0473ace0d11e6212445c8e7523ea47ba73ac0550dae478a670c7e50f36119c73a414d8fca1e6c2d08e731b1622ec23487e5029a1e6a3f2c5190a2e3aea0a6c3af1b8216847398d8b117634a47318e2d005e338428583ab1d561b5c36c91ef03220f6470688f3108e213c43b87cd0f721104221814d03721f92755ce631c5a01542d588bd109a23cc73ac3d91c19362e28c851b1b1539ce73185a104ce0a82738c6d723dd39be2448e0d8a32146c9264d29824e0494706879b0cfa34a2733c55f286e001c6eb4e6387c239aa706c5190a2e047c09384610f3537260fd929c9b83146428b86610cc61e6c8e18d289b7f0e3406a4db9908e0eea6cdc3351ae935fe179828c9a53146428d8d288fcb020403e823900b2015c3f2849e9aaf0aec1794ce3807a0eec423811d024a0c449cd908499c3146428d8ce3243233826a7c1fd0a0134a670692191b7101562c485871b7614bc6df8e371aae38b402a879b1cc6049c2338dae8f37146428d8dc7243239ba02ac0551afe36fa02ac5890b0e36ec6ab8e2d1b7e38dc29785830b4239ec3cd8ddf117635d46948d9b1a9e058c018819104de37043fc87f71b92199c462931700aa39d497584651cdd1e6e2c485871b7639ec36f875d0ed2168437c8d571c5a145428c8141005e065c8fa84c308c63aac003879b00f9355e6df8e370b12161c6dd852f0a6a0f847378e711aae399c7398eb11cf61b7c1f2922525d53ac66df8e370b0e0f847378e711aae39cc733852f07ca4bac9618e670a5e0cb41378d9a9ceb14bc29a8d169ce7161c2c4846308ce11a497594231cf539c60d68d4e9ccf00f41f292ea9b7f16242c38dbb1cce355c73a8dbf1ce200ec0178d9b051e340a738c5890b0e36ec7338d571cea36fc7398d9b051e399c6ab85870b1236ec73a8e0d024a38b47388eab832e161c2c4852f0a6a118c6d7815125d61f2c24488db1a2e39ea738ce671ce6366c738875d0ed21684a0191ee9ceb162429785830a32145c28d9219238e0f846dc8cf107b20064092819725d64214233846308b6371a739ce671aae16242c38dbb0a5e160c28c851b04de1fe43338e7324320f84678819700a939ce2c38e6a9ce3025c8fa4e678b4205046938d4f035a0a8202ad1c700aa01f2716c5190a36340c90c8cf09a9f16242c385a10282377c6948e2d1a9e37246e0c5871b82398e97583d91cd5370628b851b081e46ec6e04e2d8b4205046938d9b0b12161c6dd852f0a6a1d7428a85190ed239ec37c86df0986118c24592eb007e48926ddc5190a3638b490c8dba9a53146428d8d289c7f1ff43d74e198a9614f43084d9b8a32146c6cd4d8581520ae26bfc32f1ae935be3dc885a9a9f35d473a8e909a7712546ba4d238a2e146c055840c9177349c6918d7f0a2a145c28d91bb1ade22ec6c282010a02120c2078d669177080469d45a78d2622ec2d34d3b8a2a145c7384d279afe348c0fe85150a2e14042438d7e9a4735fc6ef8d271a4534c60d68eb09a4f349c6a78e970eda1d7410f919f0ca634c43208d531a8a146428b848723fd349e6938e731a7535fe1988d7e9bdb11dc6a44de1825619ac6a34ddf9bbe37b46ef8de11c32399c71f84831cc5399e70c8d7e9c7f105471f8d669cc710546b34e2188fa352270ccde11bbe3b0c20a8e4e9bc3377c74b8d851bc215747618e5c9bc33a5c6ef8d851cce3aac7318de11b92145c28d84050b963b0c72e80391c42211c1dd84651c323ad2710c25b1c413b0e2458e3e9b93146428d85890b0e3722710c3ab115619ac3308e21065e3b0a99cc0370abe0b2c1364e658afe47ca70cc4931d85377e99c8ddf1c32399299cce65090e377a73bc55f04d9372673b92191b91124e0ff85150a2e124c72552238bbe0aea6a9c47f1aa5366e2c485871b17362c90c8d9a891f145428b848f22ad377e7328d6f2446120c6ef84131b09488e2088d669ccb488c6bf4d578a32146c2c485871aae48646b54dc18a32146c2c485871b824864732532ba672109a979c0e126b94bae28c851b0b12161c926cdbd2432391a73dc5190a36372c90c8e7aa447493473f848b2445493673f924d24464876028921ca49b104c75a52238822395a910c5df0c1547c647188b2a31f145428b873d0a09455e3a084fe9d7f01842c683ca9d77116c8f680190a8a471a75bd2030dcd1f9644587e49d67198c34a4eb1890e47ba753c175047e1de4751d2330a4d3a1602d87949d03145428b82010a0139e629e8e8c8f431e844254cf78a7233da6edc5150a2e376a73ac73d0a2a145c24984fe9ce715dc91b4e718e86)) (q (ReplayFast.packedGroup 6 0xde27f3c04d01ad3c867f382c11e4150de07a9436a91b0e1c06a4ed785863b5a78bc2cf05863c5aa45d00f29120b3c1758d851e3d522680782c31fc9507e3b1875b283d521e35d8d90a89b088ca2682ee84d309a45854f6d8bfe03241f68f6ca90b00bc71f5483a24e190489454818f5e01eaa3fc1b9241d44be21b912ea8fb3f343208fcaa89f1d6c13a944f28f2025404b8ad5168a08f460483a1233e30a41238b9928a630bc3be947b86f651245fc45818d5e1602a3cc5c1054151de35d8173239951d678f81071db951ce3be823f0a4d50be006942ea8e3168437347a98f52404aa37c1fb01a951b60f580cea8d74f8446f54698e0222c2a33c80310b245faa32c0a703d6035aa31ca9b05f62ccaa30cbcb05f62b12a2fc4b1180551769f380911671516e59c8c07181a4a8c28f83831d8a02e444f8bef28b346c4a2bc1b71a75515602e8cfaa8a71d6c3b386a50b7e1be2a28d2a91535513e13a85c128955086128853b0a724714a10537998164de45ee4edb805e3b6aa25d44b201951361b980b12599512e320900ea8934a94293543b81321022a1bc0a905dd4e7613b8281273950b625e8c28a84b091c06a54238452044aa10c11b01e618e2a0fc4f70e89505e127919ea807431c36f9128a7fb2b5c5ebc2fb17ad4fd65ec82fb15b11f7611b87dca7cf2f3c17d8ac8a7c7080406a53cb87da444a9e4c18d05020d5a9c8c09705414e3e1409288a6f71aec37353798ef61aec465c6450dce238c465536181e20bba9aec8a3268b2334322530399864bde17c8c54a5e30bac31c52eb81e2091408d52bb8152034a7c0d0f7222e10447c04e3f80b6355471f807aa56f00f423586632341493625c8c18a497198c0928312a45b1ff46aa5225848a044a8f9c1251a0d47c645888df0dc5471e17582b69bc30eac6f04ded8aba36ba45fcded117d470e3b19378a2bf08fc8af518f85fa4bc2407c2c9101d345e2ad8d169b231dd46c84dcd8aba373289cc777272140963bc93449bb7163c6ed4db3848236ca811c03b04dd404e2ae922e9d8b0e24a094ec3849a06c275dc0eb25ed3ae60e092b68a471434291490385f2240a73ac2c91ce93ad63c7919e9b9706246e54e77806239da758c47920253aae124937a9d4b08ec8c148f3874a23ca411c25b104523761cb88dc9a4f0504693448189024f8a746c0f323693a1e28b91389d0316a42c38589204a408c1ee8411204139fe0098015241539e6026925e9ceb026c2e882aa9ce7135c2054e71a59a0ad2737c58f0b221dc2716c4f31c59399e35d83469cc70a5c2b9829e9cbb13bc9704e57815202941794e458a4e4d1c2144e2d888e386e0e484e49bef1d9c3b1867f2415377e11082190405376e2ec856d0aa9372e14383569b8f091407782329b8b162413e4dbd82fe48b228dc51b01e608ca4afc261075e16748d7495d92ba257c2aa4db78c5e15526d9c2fb01be4d8491a4dad8bfa1ddc3254da981c2186c2144d9f8ce61ac226ec0b309ba102a6cdc0a90575365e3ad87630e89364e3c591d09b1b094408c4d8984864aec04880cd019644ec0d8464f8366088c3274d83982e1a2c6154d4f837234ea6a4c23b03b9351612091829a7708ec0ef4d298efa4e02691ce7908b534561d3879711560fbc69a4d078cc60c421fdc77d047e4c0c9d943cd879a393c69d8d1507f6341c6d28e671c6934569f5848f1a29341e2d088bb02820fec68393eb091247d48f78d231a1a168445d81971c69348e10f91a716cd341e2d088bb07f60f346f68dc5029a394c093828f19fe00bc71481971b061ed43e48150879b366c19983cd0aba0fec01e81270776213c3e687fb04de054c28a851703ae39146d64cef86de0d522e7d1f127010f361e68ded1a8a16846ef80350aba0fec1dd884f0ff600d413783331b510f366f68e8b1b360ccc1e6855d07f600f409383bb109e1f343fd815303ae173c8c7826f1b59173e1378db288731df49d043cd8aba01542d083cd11760fec01e83bb109222e42d486411bed0f361e6855d1b1a36921e6c14d08c60fec6ba83cd0a2a145c019803f19de36b469881fd0d46140a1e6c4630aba0e9c02a85cf1a0e1e5c1e688ab04ae09741978d92879b157402a84390cd60f3402e832f19f2364c70d8d310dae3732683c5150a2e1fc41378d4f1b59173e2ae85cb0b9e348c6cf8e7f1b9a09bc36b924b1a62341a1fdc46307f6365c694814d1b1235246ed8e569a93118c6a4803b0abe119c7164d8988c6365c01d855f04de36dc36b8d889b6f1fcc45c855f00aa16aa6c4c5150a32025c26143fb9b2e099c69481410a32145c1fd8e6108d2394c1d991c306710fee6cb803b0abe34a42318141029a015428a85190a2e146c2358d8908b647b408f801f0cba152c2068e871b9a1b5c26183fb012e347a1fdc55f04ae0e9c02e826f0fe21e5c3ca88ab07f634d26cbcd290b42371c6de8d9708d636da6dec4630282372c72e8dbc9b97118c0a0846b1b9639761478ce09b8f39746948463029a35247298da91b8e157401e828f1c5b38e40a08d1123ea38b272ecd2908c6053423384691b2e36f47308e57051e376e73185591bb63972731ccff005e05048fa8e291c5b47bc0cb86d70f6d34a60a68d290afe118c29e91ed0af638b474083e51cc534a623193e708c6053428c85171a523a447638e631d1a) (q (ReplayFast.packedGroup 6 0x24c32154d7818a3dcaa6ad1b328ad534e0bd849ca9a31d0c99b54cf99124ea4638548598560d6c5f347d5a90a3a8a138c7d528c209c2a66c073053552aea558c2ea98b531461454cb80ba4fcc6b7807aa9930c8c19c4fe19e5a0b2c1608fe49e5b3dd436f8f789e373f8478d82bf1e593f8616582c11fc1531658e82f718c9530655e82f7174d52f69a38da8a8c30e2430753fd8eb61d9c37c4ae7a7fa0be417e8ae6a76f518417c82fd15b54de69bc82fd05f62f4a9bccae305f22b4a8e3d4671b0d1f569bc91c7012e2dbc138856d0aea1d6c3b386f926f252f48e38095198601cc13885790ada53049db8bb9012a2c2c06182690c6e32842b68579298a08f40708073095e32c40ba81a10faa184c08454c184d2330c65e90df2981531e21b849ca98b0d6ca60c299050231f2a5ed379181150ee11f8580a76f49fc3075379a87612f49db91c7012e4de417e8aa128f252bca1d82710c1e52f4576817306b60bf404b8aa100e60bf493f8ab5096e08dc06494b1034205243e894bfa3620782a5ec5790ada500a9bcd3b71816471c04b8b3928f218dc5ff8271297a50eca5f860e82531aec0b983930ef6144c4da89b126f206842d187cf105a21ac3d388b11cce109c1b281290ba619a46a354bf959201cc30a94bf095e300aa5fc23d01c205d435c81a10f9e1f5443588870c26109c24e810907da10d40628c051d0e2e3aa5ec5790ada531414c547984d24f9aa1dd1c704e215e42b685750eb61d9ca1d93b728f21be4a57547985fa2c240399479012e2a82a3cc26905fa437ca018aeca877471c13885790ada15d49db8097167201cc3ad8767180e50ec37c8c0aa8774f9c86f8bdd28070a0414c53b7812a471a9aec1731ccd4ce603d87998f621e628e5c4e709c207348f351c784e246662bc856d054143861f484af243142d63be9026a08723644705027847e20ca80cc77f0a3d232e3bd88ca8d0b05243424f6b8a4e05249194f4f897e2ce27a6c4ed09cd3cd66038b39047e2ce46038bdd18161dfc4194e9984d24f9c6044e8196de0be45a74d2b8b0e34aa6a6d3b701ad33be8a9818e8feb1aec1ad86e68b031dfc9ae8526877b0ef42c0464381e6489a2f8c0311a9909c68e3826704e20254a3c45a9a16a3d547a6840f1e9d14ce38e88b087bb1c1c4584301806239dc02e917a84e3471c133875b297a17041388f3705420a6467782eb0432467c1344271a38e52f42998ad52982025c5a280730eb609c431b8bd501be30241d0919f1852091c5cc80c5047a042430988a31d4a0e2461842718a7614e431c83010a7614e431c82d71822025c5a2823d0b82155c13882eb05022fa41ee8f51239640ea1eec35b28a630ba138c0730aae18541ee85f104e21fc43f98807117239d474085a90b12196c80c45f181c2042479287bb0b1221ac2d48429116e1ff46c3430185ae17047bb912526721fd441083008bab06341ab45339e6a1d6c2f882670a721d9c2e085330c6e52fc0448299233e0a3410c83550baa19047ba841507ca43a22eacf770aae00dc13687f31172449432185ab0b0e1752321c329280517561f090fc8a67170429d85570a7218e416b94bf0a6619041ee82eb1eea09c43f888071cea41221eec5571eea09c43f888070ffa39d481390491b0e196c87d910907ba4662299c53b0a7218e416b85c10eb617c413385570c2a0a641d0919f05d608d47bb803704da1fc43fa87f3100e208445c82ff020a4494a508e9d1d32412c321809b10460aac29985d50b561b7445a88a510e6149c2138c0e9ebf196c8d245f18be23cd616682cb1eed17c6a5f83e50b824f9c31b82d70aae17c401b826d0fe2201c79a86411cea104c20a90e10cb6410a79ac3e127ce17042f88557006e0b5ca64826d0fe21ff487e9125293640a22f8c5c127ce18dc16b853b0aae3ddc32094c71ebe1fc440385f1081e50ec7b5865b1e69531e1368271007e3d7aa1dce7510460aaca1d8f6aa39709c48e58e74a97b52348e394c7059a0afca5e94c704d2471c15f82cd0b82099c14d82eb209552f602094bd01a5531ea608c0927ce025c02085c101a6531ca1b54c9812e1704a63d4a1298b4f9c1408bdd16720d6ca61d453181553068e394bf84ce51e23dfc7bf0211361e2c68d869c7f00c471f533383724ccc9a854bd8152412aa5dc1b724b952e60db838317dd52de0c381c6a5ab191496a88d0a96b224475c54b386de0ce20f0c1e1040a078aa52c701116552563b7876d227a071c11992cd03860a2c014548b9d4a48ec89c544f9d4a46cc0f15425a43246f417751c78eb6513ca52948b233e086413a94251e2e5254677c53b0a721d9c03382eb238e33bc14654258eb65092a45d4a5012a513ca4582751e2e09a417594958b820a62a45d44f294a52542e0948aa9630bf458154af85fa2c32a45d48b053152b61618fe0a92b025414782690082525402092bb05dd52ae63482f7164552a61928354a1a752a47aa82c1207d3d5e7ab82cf21a552a616782c31e5950968cf94172849529e86382c3207552962e094a384ea0a82134c26905fa0be456f54a1a18e1904862549f997a2ee421c8cb89e430e0406b4f179e2e3c82a4ec6012719526e0308dc4a93331ac17b8b24a8db029ca3654978156034aa4ac0f501a5524e80782cf1e3d524621b83faa91714eca45548f83a6) (ReplayFast.packedGroup 6 0x85ca28823f0a4e229428687630c2a2f7c5f18ac507f61ae49a4843507d613a45f284c7116a0e441bd8bda8eab4cd414088e489a312cc268875b23a22d1c61584ab047e306c8cf824706f62e6c0a4931489a31b5c3b393c90eb6474431b8d8309a22d0c6078be7290a1d54437d2a915a51d5635d81730726144c3bd861501c208f46d4886f10ea21c441787e90eaa399c1b2837b17ed13466c18767279218dc268947f049e03c493b547f8eb64744a3f8b3b153652f480c547f8ef608fc29388a1113a238c435947f28a30d6c6a6d02721be4c7c9bd44d19b061d6c8e8863709a22cec80c889d10d636a4a2844d189564aa43bd823f0a4e227443588a111c6360c0848d4d0ece4f2431b84d104ee51fc86f807306b64c6c9bd547f958a36a45ef4d838ef61d9c9e484990eb6474416b91c728fe2d0c5f3948509561aec9cd882d11be1b8c6c18389185951fe24c82d7238e04246a684ab078613463bd876727921d6c8e8919f046a086412385270952227421a8453112251fc5948b41037213443808389169151fe8138be117162f940a4947e9a9b1d9c9e484990eb6474431886350c6e0b5c30a95152a2e1dfc4f095192a2608fc13b91c70a4622744358da90852543406d87490aaa00549b08095230a02a46a65519929a253c2aa49e193ba27842aa5517937226ec2aa5515939a27442aa5513aa26477c4d190271299544e4a79027134d26fe4df89c30aa9544618c83548dd31b040bd87630ece222c41786e8aa1f0c649504f6b847e3daa99ec17507f64e042348ea28e93098c13093608dd3127499e8435060e19fa372c6e90e921b92a86c91d12321552a85c6b90dcd53b6316863102121832a71d4ed18ad5226a719488aa132c2417b8c508b771de428f4109821216ec13855078e06541634587248b7716ec13a9390aa07361415c80ad2545540607f8232a9ff53e462754fd8126045aa7dc75b23a153e611d8521113e53de06491b11a9d53d605682b8a9e7301c5ff8c05047e148c9a38ebaa46708fc2359232a9e33ae497dd2fb1d75538e16694e2a9df08fc0b992328fc71f8c0ee54ed98aa1a2c62554e3a0960afc80754df848a035aa6ec09505360fa4a6dc4ab24314f4638188b28b734d449e888f68b6f11cc2744109821209c42dc85b7298715e4a29c09505413cde37f82791a8d2afe46c927c8b6f16e432a446d836e51da084c46d1e6e04242db84bd161911b62368f3704e216ec2db94df161d11b623685b71e6e2a8455f8108a1c30afc7714abf84e216ec31586550af215dc8708089011e2afa93ec7750d161ca255fc2710caa15d42f6862b0a8214fc29e853b0ece12dc580877516061a2c2578b05157e0d6c57693a5003e479ca238ab51cba2c1c202927ca88f03240a494e2957f1a2c3ba8abf270149f61f6843722214386870829a9e6f09c42dd81090b6e18b429d87630eb611b417b827528a6315493e8c570c0e1aac1c1874527c60adc78bcf371e2d49f631680c724fa1a2c25b8c4aa4fb19542ba927d01aa3de293ec53d095e195472e84b7189a11642ba8c4f189610dc88e446d84e216dc2dd846d29be3032236c5b704e20424a6182750b7618ec2ab86550aea11b487fc4b7180111b63459127202209ac3f988b900f243fc1f082a0821316dc0848b0904e204242dd86550b6e09c43158b010c5a2b7c0758615154208fca298b0d0a462274435842907863aec58392f507d616ec2f685770c0e2c3c11f9453161a148c44f88d90efa150429f87630ece0fa40398089011e437c57693a503a2139c27484730e521a2c58143bd847e3644345874d204904262db82710b7618ac31683bd05ee2d3c6288c49047a038413a945318aa148c4518613018e511c08443bd8b6e09c42dd8c0716720904a618523113e46c42368c0d0c0e09d41de8ec518020314821c14903c111b6a6182710c5a301c120862b0a46228c309889d10d6228444285bb0ec618545e780df17fe109c75d827507d630141508073021203142088b8f0392139c27484f3086a3004345846c9fc313d493e4abfa0861ca22dbd4dd04e216dca6d8fe115520e1c55f83a1046e0dec1c494ed163d3f861c394db01aa09c42dd862d0a7614e43ad876704ea0a64150919f00ce0dec10c828d056e0d5478d83291fc153b657e9387164d456e8ad86e2a9b709c42db94db29ba16ec315862d0a721d9c54d8acb0a2603ac56b8275070e0a641508aad0742019c11b837b07122b4c1468523158e2b6444e81b70e064cb2a75c6bb27c1536ea6e82710c5a2b0c54e8387155e0e8411b837b0712536c57154dd84e218b429d94dd04ea0e1c1bd82b701aa031c78f82bf1e61539e1be838b169a4e1c5ab54e38c0207843f18728a9bb09c42dd862d0a8214fc29d85390eb61d9ca6e8275070e16dc1d0919f05420a641bd8389046a085c10c821b00ce0adc1468355060e01cc06f94e729d20354315876729c553a62918c331d4a2e6aa73cb97185a2fdc06293bf021253963e0883ea9c701cc06f889d114621ac3098109011e4e9405b83eb25ea03145c85315a62a2feaa70c8ef27b9537e3038654a5cf4b9c0845233a4661482a6ec2710c5a0e1c5c483a106f60e245e98bcd25d22f62a6cc18d06b116de2db94d8a9b72b749c38ae8a9b31a949fe5315836e4b146a44dd5846e1dd498a8dd48c87))))) (q (q (q (ReplayFast.packedGroup 6 0x4a4573877b0eb618eca3c91d128c61d9c9bc823f0a4e227441b8d83276e467c10c824706aa3784183863b28f20e241bd93f5277e26c26c1c23f0ef6149c45088e306b61aec86f8073106609dc98d86e68c6718cc6db435985f62f32181c1290c7651e41ac91a7048e3784346937906061d6c8e8946302921dfc900889f236235240db823503c622843e98d831b2247740ce837b020e2b1a6f0cb8905f62ab26c8c1290c7651e41ac91a704321d9c1aa875b0b920ca437c4d8389660d625f2c1b70fd10d66094863b28f20e84094875b0c7651e48e89463098604a457383030c7651e49bc823f17ca4edc1ad86bb1b220d625f2c12915ce0c0c31d94790ece06341aa8389062a4fd434590250e0626c65e684cb85f62b1a1acc38927e90c0e5e882fb159904a6084812906b20c0c25c862d1e6a18b40788d830c5a30bc3be89d513b2477c11f84ab18422f945f4835b1bc10c0e0948359060618b49dc8c08860718b409482d706b20404181881f023a03c408484cb1362360e9438b44936318b46178c1918423cd40ba86370c5a30442898615047e1df45f28be906b6360c7b589b097cb18b44ea89d917ca477a265c62d0252132c813c4b51689132e316812918320d6408489d513b2477c318876709963cd694c8c289b0705cc35d83931b52239c46f87d7105a22c40cf8e67028a370a265cc2f0efa08fc2658be902e60d6c35d8f6b1b2226c65cc838d18610d66316812902121d6c1ac8d83136137862938c271141360e3168d83096e30a26c1c4b90c5a2b5411e89d513b2477c617877d0a4622842558c211b062fa41ad8c269b071d5460443599b060d626d4c7750d161b8a6c1c62d025226fe1d08c0886b3042409483590c5a27544ec89bf23bd308e0a48521246206721acc6370c5a30446148ad501c2185461782410efa149c44e886b0852228441789d513b2477c3ad876706b226c65a28875a3a230221acc3c3185e0b5c0c8939d098612648e3939b17d206341ac8d2090d3005401180d6884b1dbc3b6915302d504a621284bd02511a3612991a68bf3113470d45d383a60e3a094c425253204a21b2d3d7283d04a6212812907423d3a094c4251b0643fc6118d830ece042431a863110ea302c601865f17ba2f7c56489b10c6e2ffc212862d0c2a0d940a48b8f0c1a04a4606869d09f6365a094c6b917be17e44d8836501c208f43bd868b0bf61b8c09488e7020e2234434841d08ce4eca1b2c3930d7205d4070823d0ef6144c0cf92ed0f9e1a34416886b110e22c43d38e671b52109c9d985d306ca0f146f04d8387421092613c8e30dd21a049c04c23895e10921acc67d06b1232e3b1876708921a7c33f44c787660ebc4e38d21134d109621284c7180d17e62d285f91195304e140835926c20c7c6cd4beb809205aa48dc6810cfd132e04a8281031a4d841ac831f1b36045a212c109084a132c26086310c6a26fca8c44cb884a131c48d84ca8e53149444f88d90efe17ec2c086df0e512f963b3865f85020c641a944cb8ece042431a86310996197c080877f0a1a0b5c59c8c0b05fe300c9c7881f0d722f743fe811d203205ec1c987630c2a1d9c450889d111620bc458849d093e10d46c3834b060e04ac33f8dc30d3a303232fc7490cbd132e31b876718162ffc59c938f17ba1aec1c9877f0a1a1d8c30a8ac918060904070934902f614941f588a1113a222c45887a7093a06cc265843517c713a4602491b898e109425a8b38884b131c21286310c6a04243ad87670b9221d434c86f890eb26cc32fc9b70aa910962638c0b123608fc29288a111c621d48ee84c717be18dc16b86150cbe08fc29288a111c620bc445889d0efe2f7c751850d17ba10941c990270d764dec73383fb27024cf424f88b10b4a526c0928661100223144138dc30d29246e263887512362f7e6a08c0a9237131c605823f0a4a2284471861505ae18dc26388750932197c212cc0b17ba0d6c212465f8202197a3eac17321be409c3ea937a8cbf06443bf82ff17ba3cd440f90df245a4dea212c23f0efe14346058bff17ba1aec86f839302e614948138ea31142227412c91c700b600bc471886b116236a4212807b26f61b8c32f85d312361ebc2d285a3115521d614081090ece4c9c1a9826305da0c6418a91df00464b32268c265076619f42aa44c78c6218d408484d1098e21d4a8a89bf8b9221ba43ad1a7048e085c9dc875b23a218c431a863702121d8c30a877f137e2ceca8c8a9b165217249fe86810d2e19c45a49349279e0fac43a49bfa34e08d4084852711421f4c3aa91dd234e091c11a86310c6a172425c93fd1b322d0434c807323be26fc0ce814912e12d069fe8b3f86660a82437c69927f9131e26886370eaa1d6c8e884c71686303c5f38c2b23ba21bc3bd86bb0726144c3ad91d116861854070823d070e0e241bd8b97185a2fdc472c703036e4732263c4d10c6e1d543ad91d10c2a14343bf84c718462d1c6098beb02ea08fc1c986c10a4e228444e888b1162127421a88e5282e2b5a472c50d0ec6185407093490f4e0fac26581b309d2309a263d2a90efe134431b87550eb64744263850d0ec6185459d8b3515362cfc1c9817b0d76090407085272692228444e83eb111622c43d3849d099606cc21a887589d22d02263c77f09a218dc3aa875b047e149c45088e3233e) (ReplayFast.packedGroup 6 0x1d9c1818ad515862ab4315839506f60e245658ac715b203ac0db87030a4e451444e8173265a2b12181c75b233e091c10c8235038604246c8835b06062e2c1bd8dbd17b50c0e3be83030ece48441aa837b0632482c4b889af1b7b4a942914d9183861df43ad919f046a091c181821902121d9c6c8897112da482c29188a111c63534a888b8a9b23070c3be875b233e08d412383030432143409481091b2236f41bd838917fa2f645f68391036e037c0b991db0a4536f63b3921106aa0e2418c89e9241536460e1877d0eb6467c11a82470606086408485271142227447188371b220dec6de8d4d8efa35326ded2a517b536463b3921106aa0c1c9df837b135e0c6490546fdaa22482a181d47b17310b7e0b98f6a83870b7c0e18de11e9d0b7e6f082df038612ec59c42df9bc2070c59c84c105be3784a098de10252302c16f81c30dfa0c0a6c1c24b0ede1d8c3b6875b23d60a34034817f254608cc0d880b9036626d60a081da8dfb301c59c871b0efe092ca2e838328b62fbc11481b70362050490743dd896a300a16fcde1180e070c59c84c1025237846008c0d0efe14340e18b3928ba185460582df171e057c80c91e9113a060c1c08c0317de1ae49f042df82520c0c6f081c328ba2ce4345877f0a1a092c3b787630eda1d6c30a87672402227441b82df17ba0e4c35d9207256622c42d08bef0e020a7c60291eb051a074c6de42df83020b7a0e1c1c3097a0f741c686fc8fa3153431c46fd9bc23034603823f07ba1dfc293889f11b20e045f7870303861d6c3b385c90df21a042fd872087bb0f7425c81c287bb37846038b8f18021dfc900889f236222843e98149047e0c0c6a481e1041202e40ce8073022d0b7e87f835483870c0c31d812905be15142a5863901e6070c128931883873784605877b05be1854603850d047e0f740eb8523113a070c6a08319070206a45f78c030d724f846c841c39bc2301c31d83dd02120b7c4d886150386071460685fb04f350ec2d094a0838b1d8c3ad84fd0d361d120e1c1291bc2302c603827917ba08fc31d83dd0a4622844718303048a1dec16f85450a9618e407985530aa21dbc600933d1806063428d81c50386020c08d43dd82523784605863b06060b7c2a2854b0c7203cc3b383dd1a820c641aa821926310f766f08b8f18161dec16f876704f22f7418c8d8306aa30040b68f6a85bf0f746f08c0b17be2f7413c8c0705be49fc6f08c0b07ba2f7c5ee8279180e12dc6f08c0b07ba2f7c5ee8279180e0b7c60685fb021218ec4d886bb07261dec30a86b118021a2c6d48ec12266237c45884ef0e02301216fcde118160f745ef8bdd04f2301c35d81730c7604245c782df181a26c46ed81090c7626c411b877b180205240cf915b0fa21a048d88d9709da07740dc8c0485bf09e460386bb02e612dc11b877b18021a2c0a4915a84f309e46069413025209e4606838317de06dc11f817307261dec419914505be2f3a13cc23f0a1a1aec0b983930ef604a430a85231d4620cc450889d04b220bc47193e11162399c5e786e30dfa1bfc09282790d1226d46a35025847e143435d817307261dec29388a1113a1f4c41793e11162067c733939b0dfa050c017831300b601ec33388289c5b176430548838e0640921eec883096e0f746f08c0b110638b48e3c38d181938b6094838117de301c11f877b0a4e22742868615179e4f8471686b9180538b64db8767242204243b787630eda1d6c71685d523d6155431794f287bb220c25b83dc9bb71ab4a0f43dd825237845c7823718161dec441830302121d8c3ad86150ece301c2869211179e26dc1ca91c7181a1ab41c18bef0956300c35c8ddb07ba1d126edc9b70bb2376c2aa8597012a0a7a8e3c767242214343bd81090ede1d8c3b6875b0c2a149c44e883721fe06a41a98355180647ac11086b90aaa4f842f1837917dd360e11b91c7181a1ab4286877b0c2a0e0c5f783910956300c35c8d8307bb13c4293889d07ba30126c1c63b0212360a908c26104ca0d4a8e3c1290a1a08dc3bd83030ec618543b38527114222743e9883721fe06a41aa8c0302da088410c82290d7206849f0807317de044c1bc85e31b0943fe1838315277e2fba6c1c9b11b2d220e0848d831bc2220c87f912f871a1ac287fc1d718163004601863b021243fc60389b11b221a2c2fd913309de11648978c049107360c6f08c031816300418181090eb62e3c0a491c70d021ac487f8c0704a211c421b8c0509da14b2238d3b308e2220c44451c7825237846008b8f029218ec3b18c0b1b06300c35c877b02121d6c8e38c07179e0e549668c0d070626c490852cd936e26cc3b787630eda1d6c30a87670e36493c1c78c05062a074c1a9837923d6178c2aa52b3a7c249de38188ef0e49493e288924f0e0248c644988c2a4232fbc3a2921109da3012916c3310541471e6c190ff832214742614f35836613a26c1cd831bc212bc6034de1860636de3ad94169b070c0c09481090ede1d8c3b6875b0c2a1d9c3bf823f282e302c6008d83171e149c44e889f10d623642ea81a904c247ac18a8317179e26dc5f785550c5e17845ff92b30786348422f8fe1181a17ec34587030e4136467628c0c9b071d6c1819417180208fc3bf81492402227c8d881a9062a48545f749b18bb21832181c303097226c425b83029363)) (q (ReplayFast.packedGroup 6 0x1d9c1fd891b27012bc6078811b022e08646094aa7a5520d1a4e8c149241d0d1e31686370eb627441a38cc3199e2c8c5c2919f0eaa03841238c8717920e4c0b9837b0712326c66f81b70ef245121a3c9d10d1a18b431b81290ec61d6c30a877d1d6e0d1c5538b5b16ea1aec5b7919f042e091c59880c310ea4d2421c88a107d62e0444584e9086a114ca698b7e868f3adc4e8862d068e434c63e43479d6e1df44e8868d0a1a18b4094875b0c2a467c1238afd15e22af41c986bb06b605cc7b58b1706f60e241a38afb27a22c9257ec75b233e091c11f877d0c5a0dec1c490d3175a533c6388c8910ea0b0c8b549d182520bf458d94af155208fc1bd838915fa27445934b1b82520bf43ad8b1b1542467c11a837b07122a7c4e88aaa96373adc09482fd16362bb4869c35b17c52c6e11f8eb702520bf4869835b06f60e2458d50d3847e3adc09482fd06f60e245f18b1b95d62bcc4e8c5fd27510d1e35d882f184e0d1c4e88b1a9d6f1d9c32f868c968325641ad8a0e8d1b1a3404a81090e92477c011801501e2046ca6f81169247148c35c8eb68d1b18b409481090eb61a345a091df22b6434c49182fd142e0d6c4b2492392460d6c48950d3802a008c094862d09921d6c8cf8247019e18c4084837b07120aec71690d2a2b72a4417e89449683098c13082ef0436467c59fca4d05fa24b2346c62d0ece1d540e191df0993293c17e892e8387098c130826526a904a60848129038617143b3875b0df2189c32a86a30c21070e09484c1038612e409441c3838604a43ad80950b921d9c59f86f88387070c60c8b4502522b5411e8c090b9212cc61081750d1a30a48d382471732308c0398b4085bf060495081b106560a82094c2df097604a21eec16101ad0c0e39e8610825304a425f82de8253132460584c9180e0b7c18184c9180204a408483dc9e6f055c0d84d8984c2097c14b43dd8efa1434314862b0c4e1d8c30a8767179e26cc4db8bff072a1554a878bdd0d763cdc1ee8b8f0702057c6c48bef15924d2443a83eb113a22c49f08707181a3f8460243dd8ece26cc3148627136e1554a878bdd179e18ac5ff80eb072a1df48ad8c0d07062fbc0db914502f60f728adc6bb0efa18542868bcf072a480444e88b1102a228444587630d164acc3808bef180a0c740e9837905460ae405a82e709d20d0421a8453093a300a79bc767136618a431389b70aaa543c286861522b60e048e3868b1e6d456e3b389b30c52189c4db85552a1e2f743be8b8f2402228461383dc9bc3114c33f48758482149a264d4fb05bd0c0e16f81c306050c660af8d8886071d6c43a42df85be0c0c59c42df85be0c0c60542df85be12dc18c82df0386042430a876709920d6c4df83a117ba26cc4db8c010c560e049058bff17de5444289818d18061ae493f8c0d1a831dd434592b28993378418c8d410c560e041c6812918021854606868b17fe144c2648f378eea2f3c5f78bdd072a1c0c35d91f089931a2c09481090c2a2ffc28990c90d6219cc0d48775179e300c2648bee9bc30e1c18c4d4183862f961c38c0888e315142a5863886330b7c25b8303025204243b187671e6e18ac2388de11a8248445e789b7171e2ffc905839501d608dc289869d063254440d4867f02da300c21a838327662fbc5f2888ea1ff144c75c87072461378618184711e6e18ac0948c01171e05246f08237179e2ffc5ee839501d6144c0b9819f0f9e52e43d34de18ece48446008109046e05243b18767136e482c34e9511063205b40c6867f033e300c21a8de09d832ffc1f68c0488e30c0c79b862b025204243b186150ece3b046a08bcf136626dc5c78c01181a0e5490581490d161dd4a8883190442063460186b9249e11c46028435071e13a432d83789d830c0c5c783031e6e3b046068c01029243fa760c767242208dc0848c0d18021dd40a4868b25da26dc6018ec1241543fe3ba82370d163d3c5ee4f37838630220dac6bb02e60e543ba8237105a1e9c458939b1cce06d479b4f4f82e61aec8ad430387420b7e1818b390606302c18182df180d13561f681c10e0e462c26a8435060e37da6f0d17127650b7e6f0838d05bd2b2e1d983af1a42271a16fcde10606070c0848f4f17be1df411f8c09171e0b7c56588a10a4d3d3e0e181090ece48443be87630ece30244db8b8f24161a7418c867f086a480445081a911164ecc6014ec1831a54426f0c3030386042460486271a9936f60d484c29b2308a408d43038eb6505c1814d4d8c224a4a2e7d46b270113261ca87030d72173a181c30309922b225f1c23f0a46480c6a644c98606302c59c8c07047e148c45088e309922f7c6a68bdc899304a459c8c07047e070c604862b17fe148c44e877d0c2a4d241f580e10a1a04243b1876724222f3c4db8395241654440b68221031a1e9c60183fb086a13245f1491b886a246a374c6e929492b2e41789b3136e2f749058173184e399c60189d1860e232a16fcc0105be2f72181c75b06062b5c6158241233e091c5cd837b07122fec95294e88607070c09481090eb618543b3830318522b4c5e989cd13a22d0c315823d072a482c6078513233e08641238b9706f60e245fb8c2d036e1dd4381951117ce05cc35d87a286071d6c3be919f046a091c1818a9b16520deca248b3686071d6c8cf8247046a1df428681c30252) (q (ReplayFast.packedGroup 6 0x2ba431d94790eb6185413c8833233e091c557427982520be417e8ae90bfa042431d8e2d0c2a09e20e2c62d11ca07145b781c511ca0b5409482fd16da4a6455041c5838a4a642fc41c58b9e071447282d50c5a330c65e81290c5a2cfc264810906ca1d9c094862d02122cfc26491df0dd22c2c65580c7095e32c40ba87dd071a2ee23eec1490fb9173e2fc92990bf212dc2e746e98cbe50122e7c6370c5a07144728ca10a2633140848129167e13248ef8cc30bf218543b38cab0dd2173c2578cb08b9f1a2c3ba86b90cbe0e04a0285cf19211ba631681c511ca32ac662810902522cfc26491df19861d9c5dc865f280a2a9c63e45f9838a239416a862d197907162fc9299038911360a4947c838b17e43a4844d0252239416a86370212292c64f91df29da1ba49eb81c51b2e2edc2788237196e06e41f685ff0192077c8a3841a8dd353b408485f90252239416a8cbf0c6e327c078844d0c621d8c2ff80950dd2091408991ab1fc232dc1f6820122251ba604a8ca90e92292c8ef86310ece2edc0a480c90dd22bc463d46e986b605cc3ee45f9889a04a417e88e505aa18b408484c9167e2c242fc836593620d922fcc8e502520bf4a57862d02122cfc26491df05aa2c2431b8b01089a18c42fc8ab509f653b46cb86711d0e2c1c20285ff279519ce31689b08bf304a417e8b03021218b459f84c923be1dec31b8b010c621d9c11b814929da17e46cb84ed27c62c1c2028f6c8bf317e434086731e9e4bb45768b05050253622fcc35b0cbe2bb2226c44d0dd2042409482d511ca4a642fc47d587da442a2fcc2450e9203c431b8763197e292c64f8cc10ef6477c2fe87d50bf232dc38083ed260218dc64f8513149609143a480f10c2a02e406680cb292a31ec1c986bb1162218c20d47d5997e292c122874901e232a404a8113019a032ca4a8c7b0d760d6c6d48abf11c11ba609482fd11ca0b5458484b711ca113409482fd16062c3c2fe86371602144c084862d167e13248ef94af0ef618543b3927d11de197c1c08aed29d62bd2226c12911ca0b54084844d0e921ba425b86370ec61d9c65f8a4b193e33043bd91df0a2617f434f865f18f61f543818701191e2c5c65b47d58d760e4c30a88b10fa91ba609482d511ca113494c8cbf176e33044be8ca8889b0424316812905fa239431b87630c2a1d9ca5784c9167e2c045878ab50ef6477c289897d29621a7c32f8aed07261aec1ad838f063a19fc465844d160a1ba4583497d8ef62602472d2a911ca0b54316897d07422e0a4bec8e505aa04a417e83a11549239631682d511ca25f41d08cda92fb4aa409482fd11ca0b541d08b1e91cb0e1c954838912fa0b541d088e495fb1dd44c04aa78eea2a9a472c62d0c6e18545e38ccd19ba2c743aa82370a261dd40708c8507261aec0b9837b11ca3262553c23702921a2c7a7497da55225f24c0c68b288d25f63aa877b02520bf416a86370c2a0e845888aef07120dec28986bb16422be49f085fd29c11f5647787268d1b0e8449f434780961bda16ac62d05aa0d1c5538b6e868f0b543168aa719862a9c16a868d0c5a1d9c32f94050ece1a3432f8aa705aa0d1c080862d05ae31f411f85231142238c3be87d48fff4e649cb42d5868e0b543ff92a916e11ffe3ff8129154e0b5411f877f071a2eec1c18c9312370324a5d47ff82522a9c16a86150d1a0d1c04a823f0efe1d8c66385fd0ffe2eec752938d11464a0c65d88cd0e06191464985a1063a074c14f82eb06f11ffe1c0938719251bfe16682bf1f290b563bf81290c2a2bf416a8aa716b21aec37f891b0ffe2dca48dc77f0a1a17f44198b2d07022d7c9f094e0906717f43bf8ea52916228c36f93448dff0d1c09482d5154e025457e877f01e21a3437f87ff871a1ffc5964811864a0a823ffc23b0a4e227c8d880c90706515c5af46ff96b21dfc3b1876716e61bfc59682450226032c06686bb0aa61544286876d0c2a147c450889d184e4f845b494b716bd1bfe2fe823b29164e3494194870d022dac3818b67162e2d7a16acaa715fa0d1c34682d506b6025437f838d17521ffc63a89d1036e0e0c63647ff8d3a0d6c11f8523113e46c444e877f0252143430a838318da1ffca1d82cf28ad1ffe1c887630c2a1d9c2d086dd054222c419287070cfe113463c46ff86b608fc30a872918fd0b561a382d702022bf455380950efe1a3416a838d0ffe1bfc5d447ff847e148c45088e30efe1f5237fc7ff047e148c44e88371142238c63a838318da06dc37f8307064a0dac150874d28e11ffe7b5820913a11bfe48d88cb18ed0b5604a8129047e148c44f88111142238c3bf80f10202197416b87630c2a2c6c37f8245022602e43ff8c7f21be20cc9bd85ff04ee38fc9b082a305a91ffe11f8523114220bc44e877f0a1a17f41de938d287625f41c986bb02e6437c4198e6711623a8c6aa81250ffe370a4becc7518f217e627985f88dff08fc29188a111c620bc44e877f0a1a2ea44c0897d177a0e4c35d817326f6399c45893e11d46168c2d281250dfe351a58dc23f0a462284417877f163631fc0b98c271cce3dac65a8307119632ba58dc23f0a46227c46c877f0c2a17f4a4583bd271a1a049ee8b1b204a437a58dc7630ece31d463c8c6d162f113418e867e95fb0d1c34686310ece0254578491b847e148c45088e30ec6) (ReplayFast.packedGroup 6 0x1ae435d8cb118fa0e040d48c91060e462a0f1c83302520b5413c875b036a505c66181c502122ee42648cbd03c632ac2238cc50d5a0e0c64882a51362365c06484f126d632e2223c129197a078c655877d046e1d8c0ec85271922228444f888b10ca23642368cb903a6111c27483eb0192180420d4447886a111c9d98cb083c7078c66283830d0a32420f1c77d2402227c8d88149046e1a2c6ea82cf03c51326094875b282e2ee411b810904a213244d88ddb019233143ba8601266632e4275852c899304a43ad9417177232ac57e8cc502522ee465580c9029208dc1c181e3099232443ec82a5036e20dc37e836d124a1c1c7c884ed197125f69be828c927f189c308483388a60e3422981b5021220cc04a85c7022e21a4150827301ae005c12f86ad0c5218ac25583d707d211d44be483388a606d40848833127e097c04a85c7022e195498b83e910d2130c250920b0d3a25f61928df6927f06d4494c0950b8e0a82492c04911cb035c470c01f02d520ce419845291973e4c7cb86df1f1d20ce0da93d90e864a4a3eec0950e53085c98946e986b62a9a2fcc26304ca2914a478a1c85ab07142fc827905aa2e9c1c38c528cd31dd429342d58bf209e40e282d518d60e2462942d584f207142fc8c6902520b5457e84b718bd0b5613c81c50bf231a416a8c528bf306d46db81c518aa114c0da81c5106608dc3158129189203242fc8c5127b213dc2768c4b189e05240dc81db0fb2224475c86e88bf3032411b8523113e46c41c19457188106d60e28129036a13541c485f9036a04a417b81c509aa2aac1c38a99036a04a42fc82f71552071433484d483b34ed40ec883f059e1f84a2b46698eea18040ec837b153d17e60e281b5025213542fc83a116a517e654e812909aa0e241208b570bf2539c59545f981863a9444f91b128ae0dec5a644d595420bdc5a741d9a76a1eac9ee41b5838a09e40ec84d5036a114ca5544d5825209a4229c627021235320ecc1c5025204243b18615071209a4315844d0bf219a462481d92a121df443a9349113e46c41c18c4107d6031c1f68c4f1fc2515c5d041d98c563124070823d018e20cc4f889f324160e0c62083910d3a18ac62485130ec618540eb81b701aa1ca4625814903b21f6441b886b11221e9c26a842702ea313c1f58c4d09da114c270472989ee3dca334c5f9038a0e2456f45f9825207141c4844d05ee17e4584838315ea132415286690252075c06a80c90dfa2c0c27b8f328dfb03240a48f051e660cc43a18f168bf304a417b838315ea17e4334c38d156917e611f80c929aa148a226cc5505ee2c320dac3a107120b543ad81b5089a505c315812905ee0e54084875b0c2a1d9c590893f127a2c443ba920b0a260e1c1bd8abb233e2be410c93b50e06544441c8aef0d76230a226c1b504f207143ad9417298906d609482d505ee09e40e281090eb606d4226837b282e1d6c1c3877d047e14341ca86150ece245456089171566482c381919f0432544455886bb06b6521c4598ab7184e12ac55c444d870e505ca6041b585aa09e40e2875b282e1df411f812905ee04243ad85f906f606d41ad919f043211345798aeb22d24ed2226c7672a220d54908920b060e25244959169277d06d61bd862b0efa04a417b83950c2a11340da8b1315fe2bcc07581b702e645120dac77d047e14341ca85271142227441788e3106e4ed4492892915d62bdc35d935d01d622c437186690d1206d22fcc12905ee2c94293889d06f620dc9da8afa8b9f06e48a2446d8efa10e41679350884b0ecc9e28a8485ab0e2416a43659f060b0c7c642d58eb6505c13c81c5025204243ad876705aa0d6c8cf8219048e0d945cf94c112ea25cc37e43658eb6467c10c8217046a04a40848365084a30ec56d877d01860dec92e81b718691096313876f0ec61db43ad876724220d541ab91eb09a2544490583b1124213a406189fb087227fa16ac279038a0b54212846d070e2e92236c38717c62e7a212c2d50252185411b84250c560dec2e78ae318ce316461d8c450eea1c0c28980e1072611b22e7c2370a1a1df42e78ae915b62b7438183930d76478429345cf8efa08dc06194bb17c630d2212cc6517c630f216ac75b084a0b54226c387089910960eb8425089b04a4084875b0ece0dec264919f242208641aa9511064a39fc9058023019e3c6a212c23702520d966328ae50efa030c293837b113e516462342d5974e091c8cf4279838a04a417c827906ca0b5462a85f9084a20cc09482f9021218ec4d88ddb189617fc3bd8615046e0524064872903b61f7c46686450b421b7c04a844d05420cdc89444258bf212dc16a812905f2071413c83650bf217fc084863b13620944212927f1741109662581d7029203247d88f550092173c21245f98252071417c82d518aa18ec1b2810918a21f7462586ad071a26c42fc8ba08fbb04a417c87dd10670e345d047dd93a21ca60db86e9870631022fccd9709e253fa2e7c0ed01ad0d960e2827902521d6c1b2941725ed0d961b284b705aa04a417c81c50eb609e41b28c570ef6312ca7194471742094404a92510a590b563ad81c505a913262f182b686cb042431d8e2d038a04a417c861506ca314462b823f0e5217f486343658eb60b56a0b82798c7651e4573827907424de213cc63b28f20e2409482f905fa)))) (q (q (ReplayFast.packedGroup 6 0x1dbc1288ddb0a5a13b408d851b106603bc2578b030b420e0c16a86390bc646ec05c8767124a035c1398297088e0d54183847108b22a7c30a8abb190a1f7c4094baf8efe382a577c23b25912b7e5e792f517fd2b0612f827300512aae024833892370d6c639481397721dec5554685829208dc1ad8f4e85a70b4c62288131d8a3004605868517dd204e5538813198620f63bf8c8890272a9c48d877d19110b4e5538c8f176e31446038b6d197a32a40db80c90bfe0a94986881305a510e61c1838d154e2b0463b891b0ef6149c44e88a3112223346448ec517de30143838439107a192a560ccb7191e2edc6288c0703721c1c06482a5266120f620988ea903320f440c8e22954f2b7c553491b997a2b04578891a8fbf1dec5778237175e06e40ef87d90fbe20dc466918b0c8e17fc5f74abb994232e48ff8abb07da3f0a5d7cca7189e30146468149054a17fc7ca4aab8c2a2ec45d08baf176a2aac5d94c85995a32ec6428cb3193310dc88d4c978026008406b4c898bfe495a643c2a51c45321666185ff181531de65f8c0b197653e45dd4b419682294a447cfd108ca3ee2420c841111d2aee5b78abb177131c60dc8d4884e30e341384c6784ea1832138c27125290a6e7a086df1e8909c663385d90c6e46ac316860d04e209d42bb856d012a0a6c17592990c6e18d43b1872929ba0fa4a1284a109d2140483d4c67871a319c30386510bb21d9c04a82a11552045c139886901ae30f400b8447053d31a67cd8f9e98b3172462c4c678bb2183413a856d28a531663ad87671881314e130825f0539246e6048bb912363242626c77f24ad2ec64bf8633176131165968b6d16722d7c11d80c92591310635186f8987b48447174c3ba42206342ea95111c550f760d8883307b9118627384608fc71c0c0db87278fc61c9a575c1cd15d530d620890bc984f120c7324c13812e0a7a5f1c1b7174b09045d24bc988264f725e3c68b27852ef675d8bada68e14825d2c0c524b92e7e7a881071ddd2e161f68f66970312dc2834b7f80c209fa5bac5fb27b92dc611b8ab488af0904291445188a2115c26147bf8f7e149a491c77d12452da61f3829696b704f422f4b5982be47a2586cb0d15420d6c5764b4f8ef2391259fc4f925c121d64528874964f085c2964b239a0a01f2590c01300420342173c0eb05cd2c7e2ba86088a9315242a7863895ef0ebc57b4b1b896e0f0258bc355088e0a5a589c13302d52c462bb83e8961717ec8994b038e522aa408b876f096e0944a1084af0236146c76380ef16030fa42ca83d695fb10447de4aeb95d613a257ccefb0c823bf257bc3b10fa22bce079842c95e31df465e4aef969e2da45b28b5f16d62aae1ca8aaa95d7139c227850880e303bc0384ae780ba241256fc23b047e2cb256dcdcb27492b0665e823f16dd2afe10c9422953f14e454f4abb829232aa55cd1d9053d2ace7e08fcd081e3eda555c6b921fd2aa610c8d90954f2db411b8bb6953f14ec31c49d1837206dc64b46a98d52365a4c0c40f21791f462a387d0888f1dbc3b1876d0eb6111a441c5e1081120ce3b7876d0fb7029c05282328dfb438476f458f8bc60ae2236c3e9096a0f5a16fc0b10465078e0da84bf036a04a40f1875b23a20b7c134861508da0bf4a578b090efa12d42c785a10bfe4b522c7c097097618dc14f82a1243239941f4446d8ece06d40f181290eb6474416f8269271e18dc3b18615198632f463e8b0b19421df428683930d76090407084bb10ea4d24450889d07d6222c25a8cb102f612743d384351e6a47fa16fc1b5097e0b7a223d1eb05190b7e0da809104961d6c8e8876705be11b49c7818124220d544f9844688db0b7c0da80910eb64744236922918a111b60da82df012248a423644d1a2763cdc01444c986661d12236c1b50122078c3ad91d1025218546298c5513e627c43bd8319174208ec900889f114646c44668d83053e16842ff864488a708eca2742df836a024412581e30eb64744094876705f2293452782df03020d54223c1b10262046c08b804927810b7e0da82d708a61d6c8e881e302520be46618cbd0efa14345278a4d072a31f416f86bb198a0c645dc81d904763244223852288a7178ca8144478eb647445268a4f06322ee404887630c2a227444f88b123621c046c18cb9052e074c18fc32506f10b7e09482f903c61d6c0da91d118fa1d6c0da91d103c604a417c8cc3197a1df425a809105f21d6c8e8824b196205ec1c6838317721f6c64842d58b1e165c14f42798d724aca0f1c62d0eb606d48e8812902121dbc3b1876d0ece114c0f1827925120b544f9950f22c10b5631386290ece4a84268830704ee18ac3b787630eda185417b8b01125e03ac8b0831f15ea0a9417388171072462c1b48b07036e3a1c55a42798c5218b408480970b8e0a8414f8273051a01bc1f484bb0781078e0da8767049602440f185c705bd078e314862d0122489c077828d038b171c14f41b5825207140f188330eb606d4a0b8e8083c7078c1c681b503c620cc09482d504f21d6ca0b8cc3072a04246628775088e0e0464884b7197a08fc300866924764f72223c75b282e330c6628e2d19561a2c2238cbd11060e04648444799863314655868b0eea1d8c300846d19721c04390844711dd11b62778e1b282244ca223c8370eea185428787011162) (ReplayFast.packedGroup 6 0x401c5bc85fd0eee4aa45a8861d06f6084c5b050078f1e505a16fc2b5015a0b7a7a0c2fb0c3a383a72fc77f231e48d2580c239259d2a7e54f8b009b4f369c7bc4e5b86323482713c4372765381e1d68c3f234937a60958f4099cf04ac6738f409ba7157c1354da7a1da10548944d95a1d210548924d658bba102a69cc5c50ca916fe2d985bf0aa933be677823299fb153c2a08610986b3d4461a90ae99db10548074c8f8a9e15043044c3f8a9a14fc3044b4b862e0d421ccd20b0ca50c466479045200e0b147b0422b8456396c6f48311059e0b0c6d38d38862337a4713802b07320e6c1ce8397179e2f74188833d056e0ad4703854b19d908ae61f8cfd1bd24fec1888dd3005608ac10e839b073a397c16082bf07e2365470383311aca06c47138197067a2d2a72fc39d1bd24fec1888397179d30fe6f493fb0622374c1ce8397187e0a546ca82bf179d30fe6f493fb0622374c015839b073a30fc1608bcb1cb2389c19291469cb300ac13b8298987f00ac13b829907e2381c72c802b0ebe0e6c3b5839d0666389c37c8e5f067a1b7c61f5147867a381a188c02b05b2374a13fc589067a16ac45b87fd023a09fc0038310a227096c04d879480c309640304d138092344a885c12708d243fe3308442a1c3037c3f550cb8432467a85ec893111142de9058658a163093c98c41d1847649720e6c1d103993e0e0208f82a0d31cfc3084fdf8e220ff42734c799fbe130a5b5cb6b06b631e27efc3cf1fbe10c2825c3df230d40962a085530d613f8e2b786b087fb0ec42ba83fc839b07340144fe1885610b43b38fdf845212a27e8c22309d13f0e38684e89f73074c9584b278f0a13b45938cce8e231c4438a85549f6718ac8a54fb181e610c27c8c5671f213eb6059840a9f53004c012816a91c3003c4704fa5894211cc26b8e730a9611627cfc09903ae033a1fec5dd0aa9028e289850f0146175c1fe4f9b895e0f5a7cbc01902d536ee6dd8f6a9f2b11fc3014f9188ca0eec9208f8d8a1e1444330843c9f0702ac0144f6d814a02ac8a54f6b8a261444a144f55a482143c2888127087d3d3e0998028879301741e44f4d89164872050c80701420ab40dd87949e8319ac1884f2f8fe23cba79bc85b0f2e1fec797c8b71cee17fc03c449f8a4a4c3c24f4f1d849e4aaa6c6c39b0d921dc264fc62d1b211eb63c692651b1a45dc3d691c51cae327c6bb4f198d8e1be2782c78d0c5614b410d84309e0704243d64d0f8022343a780c0130042034a77acf0305193bce3c792ae88970ecc22592169dbf0dd49a94ecf836e4d3497146798cb63b3c20446758cf219d43b84ed39ad2196c767c0f505e51eae3d5836c8cdf17b48bb466d8cde19b43b84eb78472030c0ef4e7f8e021c82733c15902ca485a362c6c50d861552722c5c725b538fe30d864a8b7b18ac2d8c78d0cb102062d885bd235d01fe1e7937480030204000807e9b1b03c46c6440d8bba1032717c5990ee1019e9ef8029242e019c17a4e2b807609bc705d15d029537de33884589bb73004a588caa9987302ca578cc29bab41ac845846b1f41372e29c94449b8741ac84184671f4136de2ed860a9b571d8c3ab86529b2f388c97a887310350f361e68e969b2317146c1c7890cb105562b58467024e4fba0a7c1550006053a322c3ed0c361ddc2fd87010c8a2344421887309a6353610584269a931dfc3bc8cc49a8f11ac58b4d159e820b148184d0585f64da266dc2f924e1165e2f18596902707f44094b71847a2dc2578c77b15e1333e3868f4c999b1b34a88465f8d9a197a660c35b26b932de3868fe08bab1b4c2ea4cb58a264caa659c5871a2932863ba8daa8f3f05cc3cf4c9f8082327a5d7cbaf0a49327e93f80d69937431c7a88415215d323631b83b1191a220a644c48703fa24925dbcbb719123ddc162900e991f323c16882c91fc5323e79782c71e3929ae5398a7f086e29aa646c02123bd31a62348f5a8fbf1f7c6348fa499132edc8254c85829231de1f684371f8531ce23d8e6498b334842614c4588ea0f022cbc59725e12ede5db82c7251d2ede78f82c91fc92ed68008f55058a40fa5d9cf19058e3f7a5d8c4a1027d2d6e90d8d6880c301848ea4b179b6215ac01f92c29607402403c900c96033ea47d984651f592bde093846721092aee23c8b12953f2a7c235846721952a7e85b846921612306030825901464752419c8331d9e3b4c2328ed4906720cc23584671e0120ce77a84691de5204e024847f16251f7e7d2846908d641a23e8c0111181190e33086948c7341fc163902e8c6308ec96340a7814e035a2c7c62f232e2bca264c2eb0b1d10e62b2803122f609ba1eec03d08d6468218cc67d16b509c601d8ece836b06d41389292836b06d40489229036a190c048824b0fa2152418c811715520f72169c23b107906d604a81b48597524c1668f770596524a0dacc59071a13240da82d30c6e18c41388101022e1ca49be91ab08720f8c98844398c6e10e431c84ab09062c0231cc1b50ec6130c24c850109d212841f48e651dce3fbc838907d0062532a21cc4390541132694c82d3812a31641c682d288731d8c3ad84c885ab2f7c59c42d385aa2aa408b81e30eb6505c13887630ece4df4169874506520ccc58b42d38c2a0b4c278843885a70e0c30a82d285ab2aa4394811715ee078c3ad941704e2)) (q (ReplayFast.packedGroup 6 0x3ee4a7b893a90e30e1c48b823b0efe149c44f91b1123a225c49583b307623ee449d81b910e12e162fe93dc912f0324a2b4871819234ea433c77d0a3d218e4318a8b0efe2a42431c77b0efa2a2242ec5fb20fd1d2e2fe8bb48cdf103c883464f92ee34844c545c387620ecc6bd44218e0645ea074c0e90c5a2172074c0fd147224bc1d883b301d2287c7dc8a4707da170c43184208b87008c00a80d288430ec47b3441ba5c20342074c0e9149603f451c841b10e6295a20dc41b01d2292c49780fd14722174011801507621c0c970898301a208e40628bad1ed21f641f688370c9e138c523441b81d2292c49780fd147221744398a5724ae0e4407e8a3901c2144c1d783b107661c0c20d8983036e2eb43ec883711221e9c75c816d148e193c27487610952290c0ba925088371c0c3c680fd1472038471f84f9148e28fc1f68eb9112e2244433887111de109c3a5866f246d03a649780fd1472154429f83ad075e0ec41d98241170a3cec5238fb9143e03a420d8a570ef21c0c293889f236223646c684210b86294c5d6898309e628fc358868b0e42103c86d4bad818a49822e1c85d0b86217449782410836295c3bc8527113e23641d983b11e76291c7dc8bad143d363649780fd1472090420d8a570ef2149c44f88d9113a0ecc1d88f3b148e3ee450f885d0a264f843638a530b862eb63c493dd0bda48aa363c3af07661aec35c8a0f1a42290a20dc3b307623cec5238fb9143e0e4428b892f048203f451c885d01c2144c1ce87831d0e1c344c18771036e106c529877d231e26da20dcd8d0d8e283c521817b25c903a6497824101fa28e407080e90e962eb421340e9925e03f451c8b8501c20904074923b083617b479d8a4710ba149c44e889f10d646c42138751240a295c3c19176a40b0ecc1d88fb9143e49844c184f31ab228fc3ab922b0b42170c9028a52a47703f451c892f01c209045c280e91e76291c1d683b1076602e40628983196e13cc6ac8a57147e1bec3bc8527113e236491b85ed234948de1d883b3082e1c847f9c46522093cee497824101fa28e407083ed1e7617b4074841b10c7031c4db40e990c6219c43588a301d2109a79dc0fd14720fb4497824110ba038479d8527113a227c435889110ca109c75c89b71fe61d3c50f8a5711d641961c289829e771dcc3be922b0b86294a5c2c0fd147224bc011801507624eec523920713060344a6b485d949e24bc42e82fd136d21ce4978023002a0ec493f8b271306034452380c51709217691b80fd1472293c30d892f075a0ec491d885d24ae21cc468864b0bf6295c8328f3b09f62a8a79dc92f00460eb400a898301a2031479d487381c21f04439810b24f603141f6924f13052176070924110ba042c92bc23d24a312fc4ac524f948e38fe277920690bb0384208841524f6217471f52418c361eec3e0886b11a249ec207864aa4771dec91cc4bd14a548de49780fd1472293c1d683b114961dfc93985ed262148c61209238a453184c451923481fb18dc07e521f943e1c047dc8a4681fb0ebc1d880fd0865487615291daa43718ac21552078392138a8ffc92f136e0bdc4f951f1875a0ec447e51dba6124af4711514f81fa453a8eac6c906aa08648d351c78bf631320e3c243038d47162ba9160a32f19d422f518f836e03240e841a38346080a8c5d0ed230f3f3c233911ca2f708ec94151718bb2176c3b8516b82e60d6c9c551698fb654027fbc62d1fed45868ef85550bbe0bca8aec7570cfd456e1c1860ea28f135c28150a58bb2177c93546a1a67e220c32d82f0880703dc20146978d2e1a842aa50a384360bca850cffd059a431a84fce5726b1427699f865a9b2b36547ba509b8f1242da797c5df1e5d426672b80d2a12f03cc07684089ff7198c1894ff98caa078c3088ff78f0619627d3ce5701ad2d9e1098b669e6f1d643b386589e5f488c15b80ad05e9100e201914a9ddb03c417a4d3d81e63eca301d347246917d62ef8d9a84ff198c13f457f8252194a2abc6d329b10c6626b831889b709348a640bd817a105484942578bca136c20540bd8bea0e9c05e841321463e9c84e923709221254a1585570a7a15fc85490a50c063fe42c390a104ae0b4433083e51dda39dc79787f3115622e469e45f587b24262180c5610cc217d432140bd817a120c85140bd88260c04008801f078214ec05e843522c10c068ae914708263cdc05ed1471cca00d48ad83d91ff2428484c825705a239dc1d5812700ba0c043f880bd0f293cde73291e709423cdc851904507c6427a79bc55923ce126479b904521363fea79bc5591fee3cdc84b509ba1363cde79b93f2a2bb451c732854b0a7a0f04007915ca2c3428c84e8e7321414576209915b1ff242741688e7708120f643f8841f21321e5c69a515b87c642928a3c3e51dd9411626b845e9e9f0a0417a448189ae1202779c51925f12df625186d4901f19dc19146bf8aea183235ec8370e0606dc97193e127ba458c69d86bd0d7e203a5bcc57905412dde3308127243d15ee2bd83c0967b010c7a74b2f872605cc3f444d387da149c98584d29547103c835421384262a8c5be8b79167a0e1c59783a124d22dda5bec21315460e1c5978b3d01863bcc5a882f725952dd617b80df02152d863bb8b748427084c1c48b7c84272cf48038b7904260be49548b508427) (q (ReplayFast.packedGroup 6 0xe1c0454a1f94e2348450a4a0f9c76227a4f9d343278608fc4a54983929211bc534495985f603a404589531b26281a304c6450c11160630d8580925f036c21648eb818a36ca442c3ed23351fae06287ea844f089c3b848738d920d4a436c7fd09f51116288850f08891f5612092e68f871de492e45c3836a49aa2dcc3b107661d5c3c384e1150913f671f80d089f716345bf44f19436348453b44298bda2eca045c08b085211be1d783b115e510a627d8a4b0a1a022c2dc8a5701d227cc1ca83b31472188c07584fd148e3a1c2e184f1136e260c51f81b3042e08ec29088a1113a227c442886b0f4e46c421484270f86290c0ba849b02f625645078093229a05040ed841108dd1f0e1d783b31a4212d45e444fd89f628e452585b914ae03a44f983ed1d7653c4436886b143e224c44e906511d61d1c90044fb811616e452b8027002a0ebc1d883b30d1a291c25b84bf095e28fc579927f12b205ac5218a39190a260a045c4fb1496022c2dc8a570046005493f80d089f7022c05c80e90f86293c4f98db3125d022e49785b914ae022c52584fd0faa13ec52944fd8116292c27e80e90f8644d479f44fd8b72295c3468a4701d21f0c89a89f3125e037c27d8983047206e4945408b8f86293c49780e913e621cc6d9892f0b72295c1d9808b148e3a1c529408b925e13f426280e913e61f0c527892f0a3a16e452b850101160e1450f44fd8b72295c27e8a53818a260a439c92f048203a44f987c3149e187489a91f10bda31323e1c8730f8526de1d883b31f8521ce49788731496090407489f3136e2ef452349b78b72295c12083b107663ee47438a1f1306031496448738b72295c322887314711f5607483ad076247fc6e845b98b7218044db47c38c8a28e2363c3af085516e636385b90b76292a363c5b914961de4363923c8b7332642dc89831c7e291c38d8a53149e30fc2fd87d5149e1ddc07489f3075a0ebc1d891a515e602e449791350f851f5661f83b10faa28e2529c5b91306350427c8a3f1c7e291c38d85510a7e0ec41d9864514720fb425784bd1486294c35884370d16444264cc5b9130638fc52382051a8213e451f8c990c8a28e41f69279112a12fc25784bd111625645218e2714a532662dc89831a8213e451f8e3f148e1c6c1d783b10766293c61f85fb0faa28e47f08c99148535062dc89830e364b845278c3f0bf644825e4ca0f02e62562363c3b107661c0c90f45b9979248e45e4871b0b7230fc3228a391a9e355c49793d909d628fc1d983b11f72287c07489f30c46144c3638d409aaf0ecc1d88bc90e3616e461f86451472353c7dc8a1f0bda08e406288f90eea48e25e4c71b0b7230fc1d783b124362f222dcc3af0b7235ec5e48d571d1a293a5e4ca4b04761de407489f307620ecc51c8527113a227c43591b111b23aec97a8a471f72287c5e492609af716e4525823b0ef2075c38d8023075a00541d883b3125e034447e85270a0a227c7dc91b1175a287a6abc0e913e60ebc1d88d0515e624ba6a7ca4701d227cc5c0c3ed25f6466a2dcc1d70e36008c1d68015076216e4527878d234a03449ec86550cae008c00a83b1075a46940688b810ec60ec41d984e907ce1ca2322c3af0762486a2dcc0e913e60ebc1d88d05125e16e45798a388b7303a44f9861d0eee0ec41d9851324ea291c7dc8a1f16c223bc6bd93e081d303f407485b90c8a4aa451c898314ae144c6a78a4f0c361ddc6ab8a1f0e0617ec5b088ef22f64f845258d7b8d8e48e26abc64501d216e49548a571a9e293c07e8a3913060ec41d98fb924ea291a6a7c5b901d2191495489830f5a292c11d92650546295c1d883b3273e287c7dc8a47293a26da3d6c62d0f59191607492a91a9e291c2e187430c89353e322874301fa28e43ecc3b127751a9e04a83e88d1b13b42e146458b72008c1d680150762035c8d245b981d24aa44db80fd1472008c2a683b10766191415d8fb9070a291c52b87010d1a18b43d68a4b0c020fb43bc85b88d1b03a49548a57136e03f451c824501e214fc2a68a4f0c1617f4346820126011a361d893ca8c8b03a495489b701e249941778645048a14fc2a6820102260a3c5db87430c15191607492a907620ecc93587631ab2291c3ad876724ca293c4db80fd147214fc2a681b514ae182c2fe86450d1a078c844468d8d1a1be2322c5a10c891a3636b83ad075e0ecc3538333066a28fc7c590f30dea44046e6913081d303a43ec868c934f033c5db468d8d1a18b4011854d134d1a361c4868d070e266c4ca83a1132245f44b849a79d6a0dec10d8d56929f0e1c4bb4897848e469a3ecc0e9112e1a3411c80fd0aa214fc2a68547075e0ecc3ec89bb13d2144c0708755134e0e4c1d095151d4a22744548d45165e1e9c4a7816d02f647444e38759095135161d883b3037206dc4e58fb9135d1f663ec878f0a7e15342e392529a7725847dc89548fb31a3406181d70046005406780fd0a7e153430587550fb20bf42ff8f428fb3030c1d883b314c62a5450b87d914fe3ee41d08a2f15121c0c9b3917b05864e7a3ecc39301c2144c11c81b903be1f648d887a7113e05cc6a2896525ae2a225dac1d70a09225e1c480e890e3490c6a7468d8d1a21c44a1878f0046153444b82bb2492086c8cf4897912e227c1c3891706fe3a944a44897870e245c48e83b30762) (ReplayFast.packedGroup 6 0x27ba21dc389011510963c39416882f0ebc1d986b9148d0c0678d830087f3090472f4301a05a3fa41628f38842308fc33441db81e23d3a002c4bb01ce001425b8a39132106fe288850f14e106f61d88e0682df0ec41d98d3a81cf075c071c53f0a9a0eb41d88611001321a48d24005875a0ec41d9851d0b72038c00281d700123ee42828497028205bc0de808a8013002407180050b721de411d8527113e46c40738141242a078406489ae81cf03a43bc823b0a4e227c46c889d10d6075c28e83ad07620ecc24b8505037e35144d7899f01ce49749ee8b61123a104c4ec8d3d25ea26ea0dfc23b0ef20ec41d9928501921bec79a925c837b1de411d8527113e46c490a8a3e833f0ebc1d98a111a4229620b7c779024708ec293889f236231c2073c23b0a4e22a4286899f072a037c8a28b2f02ea131a004c0e3000a16e43bc823b0a4e227c8d881d70a3a0eb41d883b30012244c5d680c512aa3ee44b08505037226d424b4009801211bc4ad40098ef208ec293889f11b246c444e889110d620dc1d883b3110a25847dc895524c24b8c9ee8b610546104c4b292f524ca254a002c0e30ef216e41d683b3000a252c0b3849709e62584380800912b6147c44e88911d720e044aa400992ce14342a8853f0a9a151c1d783b101fa254c1ca84ab08de257448986b90482149c091889c800b038c2dc83ad076600144cb8167092e13cc5408009095629d2004c23f0ef2149c44e886b0e0205d407387510ea6002453284d307da3532004c23f0a1a03f42378a07128a037c3d381c10011039e3bc85270e02227428683af0762039c53280fd140e0e54091c8b10c2a10aa073c7790a4e22744488eb900130e045184005800a1f4c4509472800b08fc07187790b72118c1d183ad075e0ec41d980e71a4206fc0ed8167092e13cc29388a1113a238c44880050d6a1adc35c890d14e20024372868902de4e2c0cf802f02461f143e487971156212c1f983bb27e24352091c15322ca06f491f40098d721d3411f87790a4e227c46c86d90e4218045654005847e1de429388a111c6222c1d783b31a420eb41d886e702460014004890f121a05d475393d32716054c3e287c90f2e212c69a88f307da42b2091c779047e149c45088e30dc61a2434186e7113a224444583a304221d3c2c2816f2716067c0178301276629c491f84cd02460fcc9228152860300bc2c2812722ca1f143cb88771156110430f8d3527a505be1d1820902ea05bc538923f24f211041f993d484231de411f85271142238c37386e3113a224444588a50a1a0fe42128301034208440ba8416884b08fc3bc8527113a14340cf8ea70422105ea348a7087f34ecc5388701247e083445a4301805e1a0c450888b114a0e8c1d683b1024e45943e287c90f2e21dc42590ff088223cc38093d3116a017469a8e4907f21e520edc23f0ef20eb41d7864f131605d49c580730a4e228447193c70dcd06fe11f80e30b7214fc011854d01d2022c1c38975037e245ca0b878f132a0dec4bd82bd12e2182c15282f90bfa40ca0dfc975004615341bd897b057a25c41528e5f05ee265481a86df0b8e40c2073c0e706b6253c5a040e7847e1de4286846307460eb41d783b3037e125c29388a1113a238c073889122d606844bb890b02da0824108817502de13cc5098a1509521c0493c923f0d6622c41f981db0dc61b9c2c284410d124f520dfc14102ce067c0b9897681cf08fc3bc850d074620bc07381db037e05cc35d8cc10fea4e6c0cf86e304ba04942ad858900b600bc8b287c50ffa047445585271b8a09f444e862127c106fe3bc80e703b6222c11f84630746242c293889f10ca06fc093802f02a61f143e487cb10ee212c46d844127a634a4a85858720261a241808cb3082d076e33286830dc506fe7538a4281cf20bc445823f2766039c0cf81731485039e11f87790a1a118c1d683b3028200bc24b8527113a22a40ed812302a61f1408e81bf01ce0704521827d8d7633047fd86e2837f0e8c1d883b31f7213cc4bd890912ee06fc742939a83b72244017846307620ecc91f80e71f7213cc4bd864f12ee4f843738cc1165e4e6c1708585024a015c13e81530f96200a073c4ab14e1038e4b48a97047e1df40718527113a076c4cd84f3150a039c4cd81c1070228d20edc3b10766076c0dc81b7150a3ee451a41db92d208fc54b877d0a4e2274073c96909c608fc28680e7033b03a450540e7872a1e9c06f80eb1305038e4b484e3152e1df411f89110b7214341d183ad075e0ecc24b814102ce266ca3988a1113e1f4c44591b111ce076c212819f033a0d6c01680e91436282c690839514ee173c9d980e301be039c21d933889c70ebc1d9817502e613c2212c8e7075e0ec41d98a85084a138c2708a350442088c3b086fb0ec60e44254843301d229dc53487a31415239e0d981b909c62a122dcca3913e62a5c4b48681133612143be823f0a1a0ebc1d980e90116282c1ca8a4f11ce292c1ad8a1b1a4229dc0ba9473113a16e42e780db01be03ac4a48a69217e505a2dcc395150a16e427194170366252406f87a6949f1df4452920094971df41d783b30dc634a4523c6bb09e127ce51c848501161a044f94a438956284a327c3af07661ae435d864e8f4705d435c86230f4527ce1d883b313e61bec381870109c228fe1bd8a269473)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ada089c3ad07620ecc88790ef08223dea004c0e7057a081400483630e7e0ee2004c009057a039c1d683b30e821f7c0898753000a009c00a83b6822705040e8877b003a0014013801507661a3474389b7145625ec0b581b3042e088c48380b9018a24ac0d6811280130af4004841707660ec47dc80e7000a154429f83ad0d62141c3ef81fd0379105e07380050aa214fc1c186b107730eb41d9908b2106119483543b78a020e8e25f816a86c70eb41d89089154641da15ec01d040a0af417c80e901160dfc4f742bd870626ba102c1bf03a2039c00285510a7e0ec41d986b1187e08147dc84ff057a0d8c2ff89e886c70eb41d985b8857b1a2c58542058aa214fc00286b103a21dec073801d075a0ec45158a350d1617ec88b90f72266067427f86fb0db106fe1d0808a801314fc2a683ad07620e14306800881cf00140738a6f003a28941bf808a81cf06fc38d80e6837f001400e8a250702262200ec0050f5a007451c8988833b103c50785ba81c73e047b790e308263d8a00ec1d1087606740df80e306c6009c2a883230d1614fc00286b1003a008c2a683a3075a151c1d783b1076603a415e828d040a445489690f5220642ac826902b0cd604ac1db83b90b1a175c46042058a7e15341d683b1040218448d241bf833a074434585510a7e001421d86b1004e0eb400a83b3037e105c90391fd02d612fc1024417882e06fc1d783b31a4206740e887750e061eb41c884c51c7e262c28886c71162185429487a3255a2652262c3af07663484002843b0a12130c0c0809716b1105e0e887ad1472193a0dfc33b033a074434585510a7e001421d86b1075a06fc35c84c521da0ec4886853f0a9a0fb4207819f0c1244a20dfc19d03a21a2c2a8853f000a10ec358854d075a0ec40df911521ea103c3089132837f0ebc1d98d21033a07442a8853f000a10ec3588507037e08040de41bf837e1dd438183910c8a105c52d86c71162188c35346c78d161dd493b44178d161dd420b8a591d7222444779506882f1c0c1d683b1076610dc47f90f12222224420788ef0e4108163d681d1033a264400289890d161dd43818417178e1c9410287aa882f1eb40748975054a25c2103c4fd217a23fa0cec43b075e0ecc3f38d2114ee07440028a6f033a2a1410388ff086e2a3c44a888b27661f620cec43b0f5a266c1d783b30fce348453b851110d2074420b83911c7e1b1c5478a690efa06723f3c43b0f5a266c46d8a8f1c7e2a140e88391000a29bc4348a1b111a29a420b8eb9112a222c3f3488d8a1e105c1d783b1076603f43228a0b152a239c3bd88b5111a13f47f08a7691b710ec3d6899b10d2074420b800514de0e441d783b10a1a1df44848a85040e29dc46d889d11621854485842b14d1242e1038a7711b652d444e490983a21df4286843b0f5a266c434841707221b1c534819d8a3e2274458862303391b1e21d87ad13360ec41d98d590ec61b1a473c6230c3a29a43228a948fcf13f43f348db8a4608fc25a896890d30ec41d986fb0e0e356454247e7895e29da3ecc4bf12d11eb60eb843b01c509e628882788f331e6403e47a3875e0ec430a861b0856261a35bcf590d6e3dc2372c7432349173e2e786a781d227ea2e7c24108ae031c451861316e913f621b94d289e30eb41d786a6898b0ebc1d986b90d76287a0e8c3b109fa2a2c27881d1098a2a4480c889d113e224446c85cf14622d8437245cf898a13f400283b107663ee43d184ff0b9d1e8e1c281d08dcb2a5c65b8a811d7211bc53244c583a213f454583b1076613145408fb91d0e28c454b87790b76227c46c93dd03a20ecc2628a811d0e2a5c2a8853f0a9a151c30089e0898b13f40e88005098a1b9427f87538716022a372c3af09e23a343ec8a6483a313c427e8005075e0ec43a985011502074474693bb14c907464cb8753150206e437284fd03a22a2a3a9c3b107663ee43a941d190c607423a9ca310dca13f45458aef132d1b964cb85510a7e15342a380c913c113c64a2854d0a7e15442a389e109fa2a2c12085211146184c0638b7509e11b661d883b309d2358427046b5a692104c9844621a29234ca27ec6210c8a29940028a6d07620ecc2578a7509fa38fc54083ed086e441227ec621000a29b42578a75097e259c3228a65004e00541d883b3132e05ac0a484fd0d1a31dc54044fd8c42001425f8967132e08dc27e93d907620ecc2838fb9146206dc310864514ca1eb450380eb072a144c0028a6d097e12bc4b38a750ccb1f9c93644fd8c4219145328023002a0ec41d986b50cca44141f68411150213f47b846b58c421914532894500460eb400a83b121ba0fb45408e3f132e03440628f588ccb18840028a6d0aa2009c29f801508ca119c25f84af14ea10dc540868d1cba1ac40b58fce8c430014536855100460eb400a83b1076618843328a9724fe265c35a894501a203148d28f711eb23a6c35bc4651ef11ad63328a970d1a2a040028a6d075e0ec41d98af314ca0fb48828437095e29d2332ca91000a29b42a8853f075a0ecc38d85fb0d6230fc89490eb08ca446a310c023002a173c3c2927f24b2265c06894d71289173e00285510a7e1ac4548800514da0eb41d98a97187e17ec2dcd12b21e6119489944f181d2281a271c78723a1134e11f8ea2899b171c1f4400588760012263c391072a) (ReplayFast.packedGroup 6 0x86c8cf8a4883771b04103419d84c609840b182ef27be086c06d875b0c2a45d43a4855304be1504646819d164214b40dd84f7037d06ee0b1874904c2098c8ba93df0eb60bbc10d85530a8232340ce852d1642036c30a825f037613b40dfcc8f176e27544b689190252234c4f241bb802615041e081630e920984131917527be1d6c177821b0aa632340ce852d16421b94283419f8a1e06e411c87ea833b1d6c2a0801324fe14b464784f9078208048d2416382c627c20ccc54f0a82183412f82631e022eda0b1c99d033a25440dd8a0507120e1c5048973046e058c44f8669074227f20b1c1bb140a0e245048775033227b4381838712e6067c4f5819d12a20d6c0b1825f107223649718723058e0b0c7f441bba772247c12f8261004628040cf89eb04ca1504010854f002606ec1c483871412182c4b980cf0bfa030c793833d1e9506ee12f8261004628049dc85410042153c131801307120e1c504860b019e1d2a0cfc26504c20d4c1a88759219506761328261033a48244f5419d9b260e1c4b9819913da0e245048703140a093475a8a010ef6058c12f85410a9e09844ce860b0bfa1c8c4778837277e06747ee833d20010676502824d1d6a28043bd8163033227b41c48a090e0626742fe872311de20dc2a0854f0c160e1c0ce899d033227b41308973277e4b8c19e82bf203d0676131903f057e41820b1c163070e25ca0b1c163071228220b1c19913da097c1308163033e254411b81bb0282267490a87e111ee06740118a0083771a04132825f0671067e6c98162833b1ddc5c241638d02099412f8a050d1627d40ce895102c60ce20cec237140a1dd40cc89ed0e0606dc132825f067205044ce86010e4d06661be837f133a097c1318c97032b33f45db40eb83a603aa0b7c24909f2080a0a2c2a50c3a4954323407b8cc616342b38033074a016c12c833d09f6200c400914110b2199c41388ad1d7e387403d8d07061e187c1f780e1033206540dd8cb482271bb4379877080c3163403040eb84ca098c38c837881d3159c1dd40238b8a0a6200ac6c109f9001600a80eb0009005600284c1000a17241d683af07d200540df89631226154429f854d0a8e01cc01189650c8a256c07087d5018e5462011c241000a1b5c1d783b10efe48d44ac88a30046184c4ad892f0219039e3c485c50df1005600285c9002a0eb41d783e8802b025400a408b8f023102013c5c9053d008e070935a803b3fbc6e69066802b03a4002811300e60074011808b0f16467c1d082350436091c44d8015096612e40b784c700e600141d783b1096612e42168027028a24ac49b891701ce06dc2888664828b0bdc4ff89f9028a25d2013c9f705ee24d200ac0730046153415d8191000a009c00a84b3097205ac0b7819f033a27dc49a8a25037b030c1528f28833f25d44bd82a5205d06760a48f9c82df154429f854d0a8e271ca8a89c312e205160ba8c22822700141d683af0b920fa207ec32523a903ae2e484f081cf24840758932803b0dec0454009886e1274104923e800b001407383ad07620ecc86e91050012119c88683351f8100261d683b107663fcc86e400581ce00740e880050aa2009c29f83ad002a0ec41d980fd00123ee43468e3f0d6228d434590ed223a119c1d18fce801303f4004864501ce074400285510a7e044c35881450d1605bc0118015033a4f6420d419d875a0ecc28381fd231505be1d682050379051654283ed14d1044e00e80090c8a0e0c51383ed144503f600e83b1076603f47dc8a2b02260ecc1d88fb9003a3a1c4bd823b136e06cc0e8877d0a3e227c8d883b307623ee44bd89af0192077a089c1d1003a0ecc1d880fd1f7228ac3be80e7000a154429f83ad0d621b6451a86fb0d16067487640fd8012191400e8005022603f45118a5b028a07443be80e7000a154429f83ad02de1ac4534868b0e02067487a416f803a0e0c51141458702140207ec3ed075e03f400483ad028a24ec04984cc828b0fb40e885cf139503f6004801d0c8a03f44ad83ed02dd03f60e880090c8a044c07380fd028a0fb4a48819e828b00141d783b318b22852089ca7b07da297a07ec1d106b61aec004863b01ce00741d683af07661df428f94ef1142051441788e304fa1fd437188250ab611a423588b900f24362004c0e7003a074400283b1076600245178fb914fe044c4318a8901fa29ac1d683af07620ecc7f08a6307da437428f9203075e0ecc6908a170d7612d44b2817306b648cc37140fd83a2039c004801d145e03f41b180050aa214fc15e83b787061ac21b1c68b070a2a5215ec3b32239044e07e83b3076200740048a2f1f72039c0e880050aa214fc0898a6b24fe1ac454a868b2239044e0048113057a298a089c00907660ec400e8a2f1f7229fc00283ed02260ecc1d8910481fb00241d983b1003a28bc7dc8a7f03a200144ca81b901fa2a241b18a6307da12bc5358a73099e225444584bf276625921b1c00907660ec400e8a2f1f7200142378995004600541d980d11286031415e8a6b1ee10af61d783b107663f82089c4af14d503f600483b3076200745178fb914fe26540dc80e703a2001401183ad002a14743be92010a02227443580fd14063aec531846f01a2250c08980c51eba119c48340fd87660ec47dc8a7f01fa4eec5314205882243b20dec3ad0766)) (q (ReplayFast.packedGroup 6 0x3ae31d81991231006e0b182d7004618ec2a48021003603fc0758195126224f44938919036e14540b1861d05f2336c15289471b2e388c3c283eb102e205441c88c706da1d1c37d8707125a192c49c839704a617b427684e10ee21d142518344832b03ac0118239032a067c06186a6833f065401181631a0a27920cac02301d608e40b180df05f6031408587bb102a473c1c481bf136503ae0ca80eb13ca0dfc4d940eb832a067c11c816301d6030c5ba87bb10d60e0c5338ebb1505067e4a3837f125906560758023032a058c6828022832b1ddc0b1893912321c042fe88c91205008e0cf802303a606541028a4912fe09040b181bd04fa030c5ba861311463a9452a8a1d0e1e17e20dec1bd136508160cf802303a606540b18205139a28a44c780c301d608e45ba8a790f7a06e41c2d1b11d6d081601081d30026033c0b1819f0046097c1318241040a25b44bc82f701d60dfc4c6899908524e32102c24102c6081413e80c316ea184c4518ea5070a0e24519438581d60dfc541427d935603ac4e44205837a0dec4d541bd8482058c061887116e9067e011892706f624b2011c1d3033e065412f802104c6004c06781bd0046106c48c402382c60e54132825f04c2037c17b896d137227344d98239036e144c011867b13ba25343be947322be09f20dec02103a6004c067819502c6155c1c281bd040a27344c782a510324ed2102c163040a0a94974896c840b058c71182051035155e0e9819502c62454498893d123208ec0db82a51c46206c40b88a510724b643a38526870b074c0ca8163070a29744e6898f054a08e40618e23257a2dd21c2c02103a6004c0678385146e26cc0b182a523b6030c4bf438582c60e240de89990e2227920dec16304c626140de89b883a70e1c0e942058ef221d20e9c205033e065449681d30593058c51b8a55070a28744d982a51b2e388c1f58817196e20e49b98a4483a7058c1648a490a1a1de451b81df141a188c0e942c9949209040b18a370aae287407589b3148a460c9c6889d114620543098e2305924c222abc6570aae294232bc1630c46077c3bc850d072a1aec47d881d190e26ca2abc77904821714293825f04c2228c30994cd231108161c382051365074e0b1839504ca09842ab81d31482294435c91e108ad067e0ca81631282067c4c9874b02c62984543865715261de4526837d13aa28b41528e2310ea206a32bc38b1499067e4a08195150e29840cf8657152629340b1837f13aa28b4388c0c32439195e9b380c313a9067e4a0874b02c506560b18195033e250432b87110e970bdc4ea4711952625044c9823902c61c4453e80eb145a1c0c0db89d501864b64a728b748e2325044c981b90e0229340b1837b13aa28b406192d9233a20fa32bc19f128206544c9823914c2058c4ea82f701862dd43dd88151c460a941c18a2c833f0654388826304be008400980cf033e2edc4b689190cae031479e419f8042004c06786570f1a09942a782630e5e1d0c204852d266e2c9c10b8379033e24b40b18263018e3cc40dfc2a51439067e0b18395123225b44e480df037e067a32bc0210026033c3c6825f04c6106c094865729a226ca393c20512311c460ca88dd0e4e0e3c07587108e4f23740b1872705ee26ca393c19511ba008400980cf04be098c8178fef1e7a0b144d947218d16052476a471182c624544988947170224e2372ccfd23491b662a080131635065612f82631e021b6493f81948db3153c010840913663c042a08013071633f458d91a48d8f336c49346c599b628a2353c16316ea4afc3e08a3311a2240a2f4c0b50bd20ae207dc0fb005116be1208bc6813b00fc04e8d0887971fb41e54443824e110a173c62305cd16b6a3384fa8a5f16bc29785ac8b2b16547174005800a426a34bc00522c11a3600291c48cd3001434b4665800a4d02327c005167916fe00285be8c8b00147ef4639800a3e0a319c0050e210e660028398839b00140e6461f800a42da033c00500cd182600291b68baf001497f4081800a02022e7c0050d8916e60028e668b1f001495a458d800a30f22aac005187515460028ac08a9b001456d44d1800a13422a3c0050c6514fe00293c08a0f00149d244fd800a463227cc00523bd13c600291c2899f001490544cd800a4012263c00511e1131600291c8896300148d7449d800a44f2237c0052275061e0028186810700140414029800a00a221dc0050aa9106e20d82bf25b9106e7f282c11e3d105e1c489e4844f1d8c32c4225844a089a201c23b0f850fbe2af9022830b06145a543ed81523b7a1dcc62f08050ece00282d702c6485a1d8c39328ed0ebe12087be875b08dc61143a3847e32821b5c25d0f3d0d8e2c78fb083b31de40ec43458ce222fa187c2370cd10b1e9239424857b18e47f741c183824b42154d095017a3d1a13ec9c51152155c59789a2841303cc8a541bf84ca09840b681bf02e605ec4a684b11389081e50e81b712fd08160b182f71259077e37d87010e0617e20e1c36b03860db20e9c26504c221ca0e1c2a90689067612f802104c6004c4d3416382c64f7c3b381c304c60984177821b0eb606748cf8a0c833b058c0ce81d304c2097c14b8d99012e01cc4ab90df0b9229420e9d3df04c609840e8c2ef04364dfa0dfc351134506760ce816304c2098c9ef82ef0eb6) (ReplayFast.packedGroup 6 0xf8c0ff8ce08043001c10f814d0062074c68487f90cce008410281911c3a0b22102c75d0ed208b2010c14d1b6a145c28a8e91000e13fc38d821f0eba1da4010846b040a0644116c5f923dd081668487f90cce15ac0188e91045a38743cd8d530fca35aa0e9c5170a2a3a4400384ff0e36087c71a814d0062146473081d30ad209bc3fc87f70cce231434886d70dbe130c74b819107be38747234007843e38d40a68e9108c6121c2418db51ace39840cb814d08c636d47488569279a08b4003820500ba4fbc74b8e0d07b612446b540218cc2008210fce9109263a442478e91029a145428b821f1b6a118c8ab421f829a38d46b38343032e087a0a6c14d1b490f361c6850086af3a4457b8e8b1c4238dc75086571c2501e63f988b900f10b2673d8e610ad608b2118c46b1b6908b60188d50843f3a5c1e685c51d0505360a6821f08e63a420a6c14d1c723a4428b851509a60534721821f08c619842418e290ace121c20b80e91096231434a871b0d32358a0a6c14d052208b467884d31a3e087c2318e91090611cc24383df082e33fc6888ceb1a06049c330856701d2421421483dc845b087c748822d090e35d2116c1970b4e053414882310eda0bd43b4822d06ae0b242ab821f08c63a4424184730c060b542e38e811bf637ac09385f38ace36ba2d3c14d052208c43b682f50ed208b41ab82c90aae087c2698e0509720b542e38e80829b087c23184d31d223a5c45d814d0dbe120c23986a4829b22ec26987690eba1be474b8557043e118c11685a7032e00bc2f9832506aa38945ae8125067a05440a687c70f62362a2f9c8bb0b4e065c0178e970ab61edc97e814c8b4f3a5c02a84d304ea087c2318d1f0ab617cc0a683a719ea192c67c825d0cc6345c2d388d50c7619044558ddd1a35192e74b84d31a3e156c02a821f08c60c1c32586611a2e1a9e8a188d68be73a5c2698d1f0ab6015445d87690eba1be416482750aae087c231822d04ee09641ab82d50d4e192c1d586611a2e169c46a88ab0b9617cca218d1a8d4f198c19e91f322a2345a352cd1f1cc23abc0938dec8aaf087c748848723e9087e11685150a32087c30185570362130a2abc6031d22145428b855723dd180e26987690eba17e62e486f88aaf057c28044d38bf2155c2698e968aaf3a4424285a11176349c3018e910aae123c71445578b42349c45d86030aae3a4471086a51cca394a352c5a11176049c0cb8205005e3a4428a851700fa1ed43e4814b03ae392a2abc5a11176349c30185571d21180e10f822d036201547488e210a2a146401e855d0bf21a9468884670c06130a352c03d043e08b40d880550a2a146410284c30dae478c45e8667109a01f4479819708ce38e234cc127109e1f345da815280a7014ca0d46578ace387a325c5190a2e33e469b8d108c431ea427d45c5a2f21712301c6d726420eea2fcc4851d211716018805b00f9155e2478cfe8aa7041c5614549803e0aea1a1c3431d21138657a8b0703762c121a1c4850685134e1a184931d2110a6423835b10d9105e20b803d006633aa20bcd67005e33fa1c5c33d1bd10da62b48eb2868b01643cc4343845a087c37a91ef07ce06c21a0c65d0cc2198c8f68e16867f228c309802285c705d426942c98eba087c8cf427d8a9614f430642538e7e183a103c5770c19081602d805d0299077e0068d8e83a719843318e531c6e38220e0c4ed24b106fea0182810cbe09cc13a818509f21992004c8f7108623d44458008837b1b04a69419f8d4a1a6421d419d9b22171443784ce833307d437b410b8c424fca075c19716ed00862b5803f08ca349200dc01b0042251c1c4892c8043006c010801303320e241c1838d019e067c085816301be0e54132826104c603ac103897f143a030c152819d1a5a3cac7918215068605b41a88a0c833f08e44bf41998036066411c819e8333006c0cc8a3306f629520ccc01b13ca042c0cc81b7033f26641c38a548333058c15280df04c606746ec8163072a0994130821502da06641a88a18833309841318199067e0d0c80b419d82c60a9440d883f05c61d3c96c419982c60e54132826104c60da480a883f042a0d0481b410b82c60bdc075c4171365006e0b1801b01d60bec17b89d5021626ca075c0eb070e1c9a075c71b123233f40ce401b803603ac4a0871b02c615042a782631232182c2fe819d20660e04152892681d7042c496401b8e36006c07581bd033233f43c6915881d71c6c67e801b01d61e3c8ac40eb82c603ac6828387033d06f64d98a4903be18041209282833f06641bd816312da336c4bc4199833226ca0cac0c326c5042e982801a81d706644ea40238482042a00dc023003603ac30180eb004606540cf92630036058c3bf802511a24d3c2098db2833f058c5338a3707160dfc4dc8985160228820cac0230036067c0b1892d032a245475288a3119a240c48c419f8046006c0b182fb0c3a09048e34025914a48d200dc01b004626cc31d81988037009400d8023033e058c546898f06fa1b144e6419f804a00842a784091e021b64372402582c603ac01182fb00360b5c31d85490aa600940cf839707160dfc3c3898f130a25b44bc851503820a944c68d970e1a13b41f5877109c2128c25b91e6833f03ac00d897f0e36058c01182fb059103ae0758022832b058c1be86c71231))) (q (q (ReplayFast.packedGroup 6 0xdd40a9843b0b9e154409b867e9177196c47e417d8e22066c14f82e905060a1416b8163037e09d4393832506620b241ce811511361e6c25f91f7096a1e4c0be8551055e0e3c121820282fb007c0be8edf027e06e421486d4915b12ec3cf8871096e21ca44dd0cf059e3d4a08ac275064a0cc416b8163073a4a6408a8abf244a1e4c1c782b1055e10ec2a88429027d06ee6488cb1037632e244ad0b308d64342388c19b05ae058c13a872704e61c42446d0a3233d1e8e3d1888c911f3b2c1608ee0911b3e4c1608f108f47232c36f82c11e291b4681e82c11ea518d678382c11f1d0b260cd82c905ae058c147863485930a7c14282d702c60b240cd83310af20e7419282730da2218c25c87a305e6152c2ee85db0966088c11483b3027e11648b684e68da3066c1398325053e0a0414282d702c60b2419886d105e6088c11483b3027e183c1ce872f0e7206e42148b7c8da3066c2bc8d6c8d9b1b44366843a90d30f948d241af835e0bc237fc633039a139a1b2c6ff06c90b2e15d854b0645066e434819b059521a6a2982a1012e21a444681f505320a0c1408041073a12cc68780d3031e11022f2c5e50371223616b81630212427a434c19b10d20b2a43acb0f05fa3312439d0b510df21bc65e486d809a4e8a0d1c2430345071e16b816305d20abc0e348598646007c911419b833620c61f282a08faf3cbc17841a18bbe10ea0cdc2a110da066c14c8281050a0b5c0b182c9012e022404a84b90fae469c44b838906f6086c17985df033e06823ebc60f071a0e0c25984bd04aa106c1ce82e910b2488c0a9801f031d08b617482d702c60e741578381004200a412a81d30671066e1508073012a022404b886d05320a1414094610335068691092230a7a007c47094c88337078c16b8163073a1e7c3cd83010bbe0ba41168277198621c49cd882d11be20c43eb86bb02e6078c0d08ddb03360ce401092232816007c24b848f0e8612dc3c9419b8282059c5b8819a834336a40d08b71047a0e34587487195da0bf463e486f85fa2c22436c2a1012a023c16b816305924262434c2a1011e02540f1909890c70b5c0b1839d0bbe0bac3d1434383720de41a186d486830d040f881e70ddd21661b980b12445210e42182fd197a0ef46624843961e0ef45844825844608a41d98bb1237920761c6860e90331cbc39c81b8902f36fc307480f86b62db2219c21b045210cc0d84803843a08bc08d47ed815a03fa3a3c7471d011c26308870908751fae3c4819f0fcf173c37c47e5834a06ac0a947db9e5a3d4213fc6df0ab609fa3eccc6b174e311c2108c64880706dc20147d5957a2bec58e8b2503b22b923e7cabd15f62c742108b248f93121c49247c3809646023e0d1e523491dc626a819d03c6113432c835b0eb20d4c3b847bf814e045231ac2c905e21ea41c18f2e859318d416447ada86e4d623b8c77116191eae63f835b16e51ea62bc92208f470814305479f95420bf45b7479b8cee0bf4586477185ee30da1a7c27700560d0c1a784c5087516de28285090c6616da3b6ccbd177253e465c47478cee4c0c17c87468ed309dc0158153093a105a084c1090e4d1d7657c819728f91d4e32a8e810cee1d2e17c94a118aa1d1e1ad8c368e4f078c43784f88e2b1d843ab86f88e23395c38341f783ee07b40a9470f89821b52383c0d325d6035a036c0a900da4a72346c4a124310b263b3875b0212078c2ec8e2d0cd21be2116c39d0aea1a34372860a80db02a411681ef00da0b22377c18f02a50c0e2ba8302840b173c10241c788de071a372c73308451b66852860c8d8f171c74c46c5812a09a2353c4b307ad1a962b68d6c835f010495d41a7834e06bc0a946998bae054a098c13100511a460e684e48233087411781188cef501c5b744df8ad2408a15ed4890579106e94f80b908363fbc162902e844b137c11241cf8c66139a0e5c1cf039600a233ac56d28110f6e1ed937c8cdb09d4308464b84364ae2219c15702c20eca1ffc3ff0e2a3f44219460380da01a40a945f9844646e489b862f086117162ad941c88ff11fc69f45a788fa37da2cac55b227d0d860008361106a1ed22abc567245d1466235884523a603a228bc88f1fb1145605881528a171c0c9a144fd8812101c2f284e4898f15b42638db684d715941354007800e1652089c0070225134e00391688347001c0d144c5800e45c224dc007232d071e00381c68927001c6774491800e1bba16fc00705bd123e003880e8883001c3ed4429800e19d2211c0070cd9105e0038ef487b7001c6e34357800e39ba1a1c0070ced0d0600393708593001c27e4233800e4e22031c00700c508b60039154843f001c8f54205800e13120e9c00722a506e6003877082a7001c119414d8eea541202fc55b0d4e1a4a02ac48b1cc900861b783151afd001e0a68e9100be1b5c25c80071d1638846a98e371d4200846ba400780be1b5c00383e71d2e01541f08e6b029a37348f18da5117a22ec42684672025017e0a6800707ce3a5c2ae83e11cd633940398e910a2a14642858d311aea00f41ab81910986118c242847307763a847458847109e212c33081270f2e21dc3e688c5088243fc0a98d170c86126c0dc823703421f3c44887a72336017c21188ce829b393c1f28007800e3432010c34107b9001e10f8e910a2a145c00385010042) (ReplayFast.packedGroup 6 0x50d410d831e8337019c0cd80a9056a0a840258f208693472c22c431fa9ea150c20b419b80ce045c1344109871e142428284731f71033e364808a80cf033c0cd924904363ad403340db812e10ca033c067012e033c7fb80cf033645d414080670212492407a80db24ca18b464f80730b62023c0698301161a0d241608779018e0eba165c51708d647f2033c0cf1fee033c0cd924904460b5c0b18067071e16e4408822922ea01a407a82a10aa204fc1398433019e18b42d882d702c6066c9248067071e16e407a821b0446499464f80d3040611cc261845509fd019e06786550596033c0cd9175050a492407a82230c5a0b5c0b1808f00ce13c418d837885970a84067819b22ea0a14924822305ae058c2bc831f0bb61c4c21d419b83363fdc06742c99de61b3c21d419b819e18b496d819a845b21040de4217961e2c1c9c68b088337033c32a819b042d008601082ca842f033c32a82c9042e023c067862d0b62025c044809528060a641428d770a7a15d419c822d10b10d263d58cc68593033c1ce8299042e02241748097050a023c31685b1012a0cd4116838f03fe01b49974217819e3fdc06782170ca90b0663d880f197d085e150819b84ea35da0b7c23f154104562148496819f066c08a8109019e0b5c0b18331064a09d413983870e4e06fc1c6926b05e20bcc43a8277050a088c07a864b02de209425c83c107d105be3cf8cc30e221e6c43886bb02e60d2441688df1b52376c069816e82130b5c0b1828f02120bc209dc66927f9033e08a82c903360b5c0b18331064a09d41398727066606fc93582f105e60a1410d80f50766033c09d8389234e03d406783a1044608a41d9813f042e11d41118229076604fc32588250986126422a836105820b3c827904720a23b8c81f855b02150d862818f7f05863cca10bc82507d1042e36f810a82770bcc32582f3044608a409f82f104ee49ac16b8163073a04ec25984b9042e0e3c37d808b040a47ec25884291ca217aa10bc32106f21c6422c413b8f3e1e6c3888635096e376c0a494a11771045608a83870276304c08a813b23a21d5c3ac824d06f6066c139833305ae058c13a8325051e0a1414184d1056610ec33f8c45042d0aee89486df2249085e99d846c827704541bd91e52552066c13986f7059204ec434829e8277066c147811506f60e8495482730dee0e241988755059204ec15d848306c23dcc16782170192031c54c835b15610d86a508f53059e031c3e742bb827639940cd42179dfa041c3e7875d06c104ee141819b022a0dec8f283a106660e2413a832506620b5c0b1813b234e1e2c78c821704321be42e786c30566154409f84b90ec22bac22c413b85d20a0c142819b022a0dec8f283a1255209cc37b833305ae058c13a872707120c94198875505920e7409d801f056602c421d82bb05ae058c26186cb11fa140c3198de085770aec2db8496857710a4224839f0ddd04ee1748283050a066c08a837b23ca0e8495482730dee0b5c0b182750e4e0e2419283310eaa0b241ce8edf0aa20aec2a5813b11fa4e54282413b826e04ec0a9813f073e2df40dc44e180964aea158c6a123490456164819b05ae058c13a8727022a0e0c1c691e505620a3c77687ad10d10ac608a82d702c6066c0df82750e4e09cc164829f04ee0a1417484b1056213dc25d819b059209d413982d702c61c9c0df8115053e09dc174828509620ac427b838d0dee0e0c8f2839d09c20f0447e873b037210a4251870e89c30ac46ed819b059209d413982d702c61c9c0df8115053e09dc14182e9050a12c427b838d0dee0e0c1999395098212d466187db09c20bf40618bb889c3138443845a988ce11ac7be44f7871a0ccc198839d0b521bec3a28473090613da37dc7810f0a1c4227bc49709ee12e438845a98dee1bec39d817d037216a42518429108708cc8f345a98dee376c3cf83c10b511c463cf8cc310e621c237dc74511361e043cd45a990662a7c0cb852b059e3ef47e984651fb514ae7848f1508ca3c3a1bac73b03710ac60cd8115071a09d416b81630e4e063e0c7811683772bf47e241999e123c4c2078f0a831f09cc7d3417d83f214ac12a414d85ae058c72b819909a1045616b8163033606fc19982750e4e09cc1928331059204541478095012e4cfca26866505ea21d4114813f029a05f40c784b907ca12f428483810f81063e661879b1eae1a2c6ed844f08f639542d4417d8402427a0a6d33f07ca4aec45d411585ae058c0cd81bf04ea1c9c139839d053e0a0c174871102fa045443a814d098212e43cf8ddb097a12cc43782b11a9208fc1c085d703f2149c8f28153113e063c46c801f04663b7c6ac887103760bf49bb8b06829b066c16b816304ea1c9c388817d022a0a7c13b81bf198622b40cd82d702c609d4393871102fa04546618875037e0ccc1648ddb0d16053425f879b1ead05360cd82d702c609d4393871102fa04546ed8cc310ea0a7c1418285037e09cc1ce879310de0dd42848243070213448f282b3087610a4433889f11b2053442186fb1ab1210e345814d227232521baccc30f3e1e6c4214115853e0ba414182852532489408a84b90a1105f6388819b053e09cc13a82c902fa130425c84bd022e0ac41c091e5078223f2158c2e905060a141998275064a0b5c0b1839d071e095415882af06e6)) (q (ReplayFast.packedGroup 6 0xc941c0838d030a04fc6cd83610f2621d43cd84290a860ef436a844b1bb50b3627880671d32091e1d084f100ce3a640ecc38700ce3a641bd838905f9045621181148337091c75a416383360a5a042c0852535024694380ef01da058c325406780ce10941278eb500a64ee40f182cd03b2024404a8abf0c1e0e5c198837b05be3c5a17cc77d0eea3372166c067012201240fd92a9064e014c198824f072e505c3ac80950f7e0a5c0cd8aa906a90246048929483b346141498eec81230b34029809100ce4ee40f18eed052646b2048c09500ce10941278eb506ca02441be860f27ee5222048c36500ce505c3b983a1084a093c75a80b903b24fdc048860f06e107660338425049e3ad4307806706ca0a5ca0b8759049e0e5c02987291552066c1aa836f291102460ec809105f22d4c5ab8b4d04764eb21b2c46d00cd02460ec82f91655019e03394fd00ce02441b28331052e09dc01581fb0092092c0d282ce86cb019c166c0910c96489a0cdc593082d058e0b084d080cf02540338116814f1314306406780ce014c2b684f10db20254053805300ce15b42788163052e09dc263802b136212420b1c4f100ce02e4029856d02c6078c2da83df0e523ec4754860f0e721d0c92c81cf071a0eba053c4f100ce014c14a87290c1e1ce43a1838d033649640534155832e0552033c095022e025402985c900cd042614894370aa1019e033929900a60f8c03381e31dda0a041488e5724d613c42d092eb0e0e2a9c02483df26ea196c08490a10cee17fc160858116c9042685086771dee17fc0cb8fcc80cf014c2e484f10b7e1ca44018aa900a6042412882970b26105c1b280671b0a14ec2a584b705990d960298e81199a170425b82cd073e065c1b281fb12490b369fb85b906de0edc555410989e23a042df880302124c0c57882cd1d02014c2d082bd28e60fb49fb88a111c61b9c359838306c1042602983e3057a4fdc2f485b907020e0c77b80490212173e0cb8fc88b7f13c402982910b92014c2b9804b0b720c940b181e30b7e1d1c02585b9294d16fe1a88353093a1d8436680ab0bd516e60548f2127ed166e175829686e30e7c033819706c90d0e1b7838306e20c543c983428a0f1b4c2a644f78e261c5c2df44f18b8e014a26ac15b005111d63898378889b42bc36f90ec85ef1314305416382c60be452642cd997a0be462842c3819618220eccb3116c62d545c181d9170d0afe38c948e81171e1c30740538116195402942178f06194a029c44d01161954029406780ce40fc15f900080cf0b34a56405380a6019c362838706f6014c03386c507420b0c17e408b81160e2410b808b0e7e1ce4161801b00ce09a430386050fcd085e045838903c6022c39c82c300ce1964134408b8c1e0bdc16180670c1e078c96d85b100a6025c0478227003611d4045841b051e15e4192866d0ee217741f28c348117542426a823f0bda4f8ca4b946d09ce022c10b447580ce183c96d85b10bd24dbc2ef82b70cda0e04084932e889b014c03383890d890bde3c48474859f110406b42c3812a014a045c2f70482315ca4e8c4e80a7022c32a808b00a60e242784053853e09dc015808b00a61e0c397821f0586006c30282a10af21fac7fc4053854209cc2bc8333053e48b440884f70586006c0458067033a078c22686590eb219b46bb82cf0a0e0fa473280530976135444781970da1141e03794390a0e06a41dc921889ef0a8419984f727fa078a27bc0670586022c2d895090036204414f82a1009613dc05c85ed1b220fa422683b51cca12ec26a9473083b227c432841c89ef01bca1c81a924324a5c7b687590a0d0b0e0458655022e0b0c1c682450116019c06580cd03d633dc67e82a1064a0a7c13b8769005608a407791d90eb211d623a865889e31e3c96d84759e0624fa161c08b08ea0b0c258c783036a196223ac11700ce022c949838310224dbc150804b0cda51942ed83788587401c1c742278eae089a045c08b070e0b0c23a808b00ce0e241bd860f074213c417ec2fd0c0212c2278c37b072e093c55f941705be1d64a548f1685fb526417e82f915d10b0e0458389058611d408b42cf8f4618d2161c06701160a7c1bd8ebd074211d425882cf05863cc2258c4b10faa0bdc3ec44b185fa0be45578ae915ba1084571447588ea523404544758542022c236c04b049e0e5c554844127610d860f187930371022e03382690116045a0cdc70d0e86319c2ee84e6814f0d843b6408b80ce0a8413a80a704be0a7c0458289096220440d480cf00960e3406b80ab04d21f4429f937d036a02e40cd8aa91eda046c666921904a210ec1f485eb00a61bfc1d7c3af06c30be423694ff18a1022e053838d26fa019c150827504d206d414f827700560a342a1859b0c1a022c1b080670542012c134825f0fa214fc0cd92270ea640ec16190ce88db0be45d040a78542019c1348811245a0a7c13b802b014e091406581eb2556180c2a8847503524864236447580ce48b413482a1014e0a7c0f582770056091430180cb0aa22044a1c846d95520fa409f844988ea3992053c06705420a7c13a881104d2183c199804b04be02e40cd838f014e0de43b087570e2e1c4c38c86f908760a243e8853f00ce09a408d922704a23a043a583afa93e4c0a1cfc6fd059a3b5a1bad43907d10d863988374863f) (q (ReplayFast.packedGroup 6 0x1334190839e876711f4a08439f87660bba19fc33f0a3d05960b2839e8dc71df4371452b9066041c29547118e220fa2437c033007a3b32434c4a108b921661d982f2908302bc6b4483d8c3a22d217cc2f90ef21dfc66f40fb81ee03ea416c069086120968738b172015208621880f71ac90da69f4836886e72d6c6f141f388b2479c1b991ca83d307cc0f481529023329c6258c8b29e232721d5c3a507564392407c00d1f2d1ffe1ca90e08fd700e478f47e38bba3eb2319cd650a02163a2a4cbc301862c521bbc5e706ee152424745a98c6613a2295c52b0b5231a47b147d9a15e119486045af8e0616ba0cac2410329145623791e8815b02b428a40eb8dbe156c07547d586b631b21b2c3b906c91f3e7b884671e191f0e1ad8c748f7f008459c47898f1204a432c47ad9fde1eae6da90668f4722547d7479f95362b5c56990d315891e6e5d48b2d06b62eea205c0af081502de1a983510d9a08a42ee80b68ee302bc0a940c9818e032455a476d971e03145644769890e14223aec23915491b8646f86e081a31104068442388463f8a2f5c5eb215d1d4e06480c7156d1d2e0fe80d4844b08940a94323973e4172003c1b9000e1b5209ac135064513560b484d48e93008482e47478786127a39dc54704111cc630e8c4c8e4f151c2154717890a1422367c54b0d9d1c4e5cb81b717ed1c4621792188e1f073427444a983f63ea209cc18707c212a209ac13502711c1e029860e814f029c30746ff87c234822cfc6290b3d0bfe41082fe83771dac3af86f8833306640dd8413082a3ed237ec55f25de09b224dce730a964112112c22509351bee2f0840a8c13400c6768f1e8bcb1e0437c430186021822225c787089511c623884228bc317842f246f789ae116a379d10d08223de236cc6d90bd11bbe9ba8f5e8ddb491c8f2914e8dcf130c0d483191a411b669ba865a8da31bb437984c5163d1b3e29e860a8d9713e417a45b9846e16e2053c5750e66029a362c1b5103101b6a1a806c81d711a407546978ca61a5a359c02110790c7e174831e8b8b00f42e24519807a1462169c02105a519969ef86648aff00842bf45558da61552350c02127cd18be0108dac899b194c26642ff80420bfa182c02106090be63bd82f887ff18bc1ff41c18f0a070233fc03f275d194e3a4801a88bf135c23d853b0816007c29e845e8c6b023c0448095003600a210fc277043d0516010814484b71dec9d340a184b6028230fc477282118267cc905b1fd2351c83145d38ba60d82094c0210251180e833907508223cf22f5c981218d173e8578fab08d64322173c2e7113912761aa9211093916fe3ca8db88b7305243f1458fa20e3dcc20890e68b033cf4833841520fd0b9e40a886b05ce4bd415183eb0bd515167fe8b17215d14e6908858e827304e40a9452d882a34ba28bc7890df10b2e8fe82cb2426145a24dc233093513c63bc8a0f0a4d13462e78ef8898f386430f43af8f1219646cc83ae85930b240dc44b186720e0c19144938166101a236c0cb019a00a2228c6e9182d112e38681b887db222c0de43bd82b2059401443b782c2055c01443438bae0d0a1d7c6270c52067c9fe4221a78a117415f421f8056087a05bc221016e12721b8c01f01660dc21cfc5d709250dfe2ba86b086fb07347d64373803e35a2002c7891e6e00142ba86f886e3018c3774365802e0f5a162cf451fea0b1481a4361871e0c541bc434383960e3a166c5390a8a1ac2075c02f01d50ac6100925e80c30e9c03042698b221b520ecc72f0bb61842029d29503b2499404a892904be012c2e3946510062aa432a83db0af22044258866d19ee152c02987590c3d091e12f827309a1076694a929326de02542ef85c705423fdc336405395720a82010c05307ce014c2e482cd056200840f1843305e504262208dc880cf0dfc910402180ce042402985c903c60ac4179821b233e1e1c278860f0041022e045919e821313c403383a103b1019e02985c903c6091c27880670b4209a43cf8cc305620bcc178821b04ee0424140879b10e20c049f189010ee614b2123c06700a60a4415885c903c60bc412386c68563008402984f10d4906be2b68610829b0f9c32540f9864e4752010c0530b92008425f8021074203e40a682cd09e2019c02987ff0f360a045b4414d81f2078c166805305220bd407a83e3056103e6010806701f24f8c99b40f989e2019c02982cd07ce078c07c829705021e6c85040f98522012c0d7402181f2053478b802106c2014a0d7d2bb05e10536033948d0043053404b814d01f2008478b84f103c60b341ce8053052e164c17485c1096a12ec1f191a523ca0dcc1a183650fca0ce20a6c4f101f20b34029810916d1008607c81e3059a13c40338053035e025c72b8dc9073a0a5c219859305020a0c179814d0022008419c856f09760d946cd854b225e03521b2c383076e1e4c21141af81f2078c16684f100ce04240d782968213019c13b82810e2103e603382cd00a60a4407c810903c60bc41b0c37b23ca0bf61f191a482130e1c3e140f980a60a5419882cd03c60a4417a864b09e2042416681e300a60a4417a80f901ea08a4178944d0ae60cc41928551027e16d41f1845123f24692084c06710de330c02982950662078c14882f50c961e7c07a82f11dbe03e4114944d073a006c02587c30212) (ReplayFast.packedGroup 6 0x14ca1e827d04c212ac1f48c53053a15e4323838d26fa0f5a130c4ab03b202541f4826100a609f40ec92192986191a0ecc095022e076404a880283b3014c33980950e860a5c1988273071a51943e8856d07c6076424b46b58122014c16086770f361dfc9d08b6b197519ce3a1846305220f8c83d80211049191e029873a840f177410345d9846e2ce20a2c5fd0ef6187438185d90dba05122ecc7030ef64f8446388ef0c8e1b7c39141ab8e7a12141818e1919ee176474d81138aea06ac08945db9042378a0d5c5db0e11034604881ab034a034231bc46b0aad185e1f781970c2d18a62b4803104dd185e8bc80008c2b010c0d68aba8c27157c02e89148bcb1b242f245f5a8c23a622e1d3e30e861c1a2d5c77f174915fe93391ce884f03ec93740818e8a020421344939212054a213c7150e89104e2b4941904dd0fde8dd849304050c86093802f0b0e1e5c43b8617115634d422183f701ca109a0f3c61b0c3a316a0cfc579033e19cc3eb419f8af2067c0228325070607143d481e6833f15e419085df070619b20bbc19f02ee0cfe1c185f4833f012c2bc819f1cae183c02980d2833f18b47164177809615e42e18d0f0ce62162050c0a102ee2e5a073c6050c0e147a050cb8f01ce02842718b2881cf2e740738b9b01422ca425d8b9301422ca40488aad04822f1c381891d171d039e19f80a181ce104c5cd819f0d924ca4050419f97162e3c0b98413173605dc5cb8615173216ac5ce8779047e14342598b950d82149424f889d078602841bd8629171a4e4c5c840a182ee2e5c11f86151732067c556852511462334309889d102a22a420985ab173a1de44b7896b171221c430e80a11e81067e0bb8b970afe067c5cd46298dda0dec5c7461588262e6c0738d90882705dc20945ab87122e3a21bc791282d05de1d08b8e81cf039c0bb84c1173505de07384bf02ee2e5a073c12901ce2e647628b9d0c1e2172106c6b90e0210dc9d988891116224c459820d247d039e59480e711ba2e3a050c0a1269d039e5cb841301ce2e6a209c19f172d0cfe2608b2882ef05dc594819f88262e3a0bbc33f171d039e4b681771732189c314819f01cd05de36b823f025218540bb8aad238e06d45ce457fa7722e3a0bbc23f0efe04a430a896f12d648d4626889d114622a440a8613119a19340508b890c6e1ad45c840a18ab208fc286839501be162c8e78023021a016c2c485d1005a026c2d588b70ffa1e54050935702ee1fa2073c76701cd0cfe048857f17320e2419f8b9c8aff024448f83891739104e1c48b9d08262e64029833e88270e245ce9473113e23643be85fb12410cfe3be8aad0482149c44f88d9124215fc2f6877d0482149c45088e30f1e19ec594833f171248ac2d087f50eaa2e2a19fc2410a4e227443580df067e104c97a9297172115fe2f6878f0b8e15fa490d3dd1239247e3bc8aad0482149c44f88d916c224761bd8b8c8d7f177435f42ad8ba20ab248dc33d19d12466a428b428ee310ac21882290ee1245e148829503890ba6174806c922b00c4591482da87220b41464913809a3e9a488c75922b9179e3be89108573179c15c49118efe30ba487c021180d243612892908e7718342ee873a87ab11ec1e041878122014c9c14071830e0f54038490b80422e3a484c4a5108511860108091167107664d8860f04fa18340ec88190bba128c2304903805e1eda47fc3a700ba4ce247ec5610ab2423a47dc0211801234e44888d291eb01542c646338a0218cc8c948f19936210461a409388264422048c0930121239e7d590af08ce4302125ce5b0351058e0b182a08123092c6c48090800f1cac399800691bf346472040b38166102246dc277005645348fb84168f43159c3d042d38c3a0b4a299c63d0a65235e46b823d16111d7611b875c91af05bc5b647ff847a1ffa469cbef17fe3ae460248cf9a2a3fc2465cff11b6a41b2464d06f1b6a3fd2460c0211815007683e801d20e10dce3a1907a83e707cc1b948bf82523d3c74c48ad915a2b5a45dc1291d320e740dc48ad80422f5c617416f848205ba44dced30bba50cc20440ff97b22e245e6842117a5029605280fe90eb21d484546e9959a2ab45628ad915ae1ba454d407980f209b23f6ceff1ef2041c840474d85420a64044821f05191b462448e648b530f9c0e240f781ee46d2166c2cd282216a2282c505039a16da365c2e90fd9178e3688e6c87b70f6c0ef44ed9236328a0cac0210329112ea1784ec863f194c36541bf8ca606fa17cc51d05f10bb61cb844a84cb088c18f42638bc60bb2098c2650261068613181a08d7b1de435e41c38e9a070a1e5c3a7079500160028654869f09941a746458aea191244ac0531b7d185e30b86191155223e2da843a90eb41ac7d0851920ad21a60108bd915b20bec618447988f221a2367cdcb0d9e1a5a439c3e1106521c60108b8905f62e62419c3df054120c60628acc8fc700bc6c5846b238203a23ecd09d0bd10bb617694f48ee31f8c3b88d648f0b0a042ea45958dbe1652366c5450a731f64864428ba6be0a2c3b385388c732da414c458d87c620c22a3c44d21d1147e366858c899b16d4144829c88eb50e414e41f181f6151c8a541e7899a0bbc111847480c707c40f38062844b1294251822489db006c6b8863888fb180c83d84ed1ac90e7e3c292588643))))) (q (q (q (ReplayFast.packedGroup 6 0x210a248c02b0bc111c60158470814f00ac053448f8056206222fc02b0d890b2601582c8822b00ac08a42cf80560b3a1a0c02b0681113e01587e4834f00ac0d3444180561b92102c02b04090f6e01583da885300ac26941a38056068a20ec02b09890b7e01582de882f00ac24743f7805611021cec02b08510e6e015851a86af00ac1ab4233805608ca0e9c02b03a506e601581b882a700ac0a943978056124a1c5c28f033d0dd627c926a85ef00ac24842bd8d3a1aac21d427b8056090c34c4265870e0282130c02b06ae087c14f425da3f216742f4425988e64112117c02b0ada1bc437585b3098a19a417b421d8cde4482109d3750bd209820ddc087036103be062841d0a4103b63a988310141027e1ca883c80cb0cc412f804b0a7e088c1148325027e112402580ed276208a4192806505220d441988333021e03bc71985cf1f563bbc86390912192027c85740ef821e0514048802705a90196087829f00ca043c078837480cb097c025853f01de043c07980ed030a0a242838064828b03c407980210376097c0258145043a03b410985072431084e0768d1301e2043c01081bb04be012c29f8145043a0a4418b833b0666084c115d07d0b0e41c2109c2910426172c115825d20a908ae1178ee720fe41c482e90811f3a23f4115422fa11a423c24d8fa320e6416447e91f3074e20aa115c1970dbe240a109cd850425087601583330522086c1118265082e50e42c18325042741f483f907120ba41548409039205e23f42e883a71a960e920a2c1bb0666043c14f83e30376043c14f802104b2051419881ba828b043c10e81bb04be012c29f8185044608a4076829f004e1684010813f028a084c25b844f08e64ec4079821b01721ad41fb9310842703b404884c30742079c8b98dd483cf32b43e18b66828b088c114813f004203cc078809100a612ac2578455045637540a28cd919aa079c22f8b7a828b00841158dd51bea03c40488053017205141608af116d64e8443a414580420244029842504260dec1ad8c6f190230e40a28c82845702e41008503084a1ad210ec32503770af407885e900421634988411980561cf42f1405f89da2d92015c22f043a4c64015876f0ebe0e741cb92ad1d3100ae6f3802b1bfe0f8c08c402b8376379419481bb1bca0c9c6ad940d1bf200ac2c48e030dbe1984234805e837700ac11581bb04fe380a115d31d005506ee9f581199be608ac2d087650ebe1dac1cb81191a0222ea08cc11901720e2c13d9401045616840dd8e3082331d943af876b072e161408c88ba83770e5c1ce8091004200ac1cd852d05aa06ec5e7832d05b2373a2c2c22b0b423402115cdf3045616141ce83970b5209ec05c81190d8d16a62c28df30eca1d7c3b58397052a245c40188ba8a5b0e5c010802b07360cf45ee422b8b0a0e2c2d48d2f0a5a38042e3822b082237f46f787430ce914b611585850b520e2c29645a9871604643b2875f0ed60e5c45d802b04ee16a22c2ce591bfe0084015827707360e5c71e829f066606ec04b82d48a3319c475843dd8942011a1d2c6df1a650db60838f7685c30e9402e85be803f128400f409f8ac2198c017877d0c6e0f7438f871d108e027c42440e580964e8a00fc4730dee007c7d2409f8a32195c11b811d249606dc8f98663024a0974235803d074a03941b685d11156015c3c785850761015e02b809f0f29039635d839302e6049412e803d074a20ec41f8839105e238c10a88c319c61fd407285850c7a173417086248f2302ec03a800a8f1f2cbc47487f485f30be4293477d8f4203a224dd08f0cc6416222fc23f175d0f0630e82e48023117c23d83c1001e004424d46018aca220443b87fb11aa180413640af815e03ec20440938126442420790e9223e1df40268e9309060f941ec878f1f9607f406888e48f1f3bec87d805d0aca375c8624643815245ca300c6010c851df688f877d2212103c874477d984e40323aec19702951d5e0cb8000830f061c04880532709024e0498f7486ef1d5c1bb47458c5a4c1a0b7c16f11ad1b2e11d875c80d301a4365470180a61c0235ec50d0d7905960af81648e7710543e742c3848a0b0a084c38b02110dde3b1837682471dfc09142db836e1ddc1ca914505b64e7a391c20b17491a6e11f9182873336ac029801b0f061d1434d83988e1315b42ee85c70c191c162e0888e8e034a5419fc33f0c1d1b7635681d88d8315dc6ce467f8cfe40342ae90028cff157c2b590e88b3b4cfc2ce93748ce70ce4a59940a80f300fc2af802100f118c62ee8ff88aaf0a3c3d4819f07123a6224bc041292d10b63a187830b8e1964215c12920f50d3e0d4834f0ba90fc690c835284b3416c12c9062831306241a843bf890e23821c5c38b066236821c5c1fb0716024406a438b81720efc1f8822b1a121fe442687f1023a07ec19a80490cfe00ac2318b1302d6237c08f842b21520e2c756442b807e00ac232891b1c290efe1f2802b04ee0f8c14f430b80a6302214ec70506164c92131c5dd0605096614a8ee50066159c1d283311f3211ac2ab8847109e1f34148901b04b2016c67d81010646012c1929053024a21147cf879484c310ac131842c840f4a540ecc261071a1d0c1c484b70706014c1df9465040e496c05c81d9097241ec487890b0c62447c89190c30dbe2742130c1d9012a) (ReplayFast.packedGroup 6 0xf842ee86110af206bc67b80b303f2034472e84d709e63cdc6c183e1012e18e463c86e71135062e2ee81af044d04de2ee8611035e2de2059c5dd0c56194420288830cb602cc8d588410856135c36080830c2215e45bc86510252069c1f0813702a707fc1df41378fbe232c464801d0dbe0c02087d3371cba12dc2578221071d03462628de2810715d4834407f8dae14743cf40479eea19047bb401188ee011a001c01107be000c7344011800639a474a818b07b2393403f8da30abe38cc087801101a23a2428c81d91ae6047c0cb86171c56040404140d182a635cc09b8d09075203420ecc47707b9062e685800307c239a20a9c4671eaa23ca051c1330092024458984a903ca07bc236853f0316054a041c1d71ae101fe199801080070764001810f00223934744807f0a7615d474e840f1cfa509c747407f80063a240ec8e4d00fe025400d810f00223a3c1198e9d0146020a119c01b0355028e100810e80ff00440018e8908ee19c40ec8e4d0786043c68583e907921bd442a941110be028c74e840f1cfa02ac74784d700fe3942051c0110e661cac1ab8709034239f40518dd8844b12242bd400383b2000c72641d98022043ca078e8e8007000c233822503b20342112cd73026f00441978e108007000c4238797026d000e287851103b210fc21e80030a620eea0ecc87910a604de7b581d907ce3a52087cd43021e004420a8e9d1d1e10441318e7c822313bc0e482490405043e0878e4d00224fac68584891ae639941f183d91b463a54734855f00ba375c719410f8022125472640d18cd604ac222407f89461cd424d4011844a3a7c6a18e8f002201fc744810f1c9a11ac6b9804903fa0342087ce9f044a350c747801100fe3a242318ec718e615c46d18e950a260f941ec8d0b1b8239a2068c0d1102501fe231846508d239346b9804d03fa034447240119d1e08946a18e9f00fe393402680111d123e3443d885f0c8608046ec80a31cf239f2008ce8f044a350c03f8e4d009a144c28785110a1a004423d83d50a82043c6658cd319a21154213410f80fe393474782251a8611ec2898511021e12bc664410f88f6459c257827b23ce116426c813704a20e6a03fce8f1d3e01fc74e82251a86043c6d181111d1208cc100840f1cfa509c2a58d7104b108ce2078e7d09ae46ec00f8362822300fc3008f8c821f08946a18e8f00fe0ac474e4083881e39f4055844b021e044411980828563012c20782b11cf9089603f8e9d082a393474783e307ca309c74a8d0b1b460f641128dbb1cd108961688e7680ff3a7c03f84931c9a350c01c8f911d12104473e85dd044a35cc74784d71f2a007c202840b236a09f2112c0391f223a242088e7d0c6e11ac4238797067e3a541f383df04490cfe01c833f1cd2007c74744939d3e143c1f183e507b23a546858e691ed6216c42b87fb10fa3d346b98e832216368c2248e8881d3159c07491a1109214d48a1433f81d245bc7b542259cd207661e48d0a80ff0cfc296860f03b237d403f833f0bba14b484b94311d3e183c2c2850d004239340e08c17121e093c13e860f012208941c68924844b11ac23285831aba35e439b8129044a124a03fc33f0c1e14b42c28e7d00fe39322c2c1d9262d01fe29680911d3e01fc232846b1d1e3a244098d7280ff01fc6ec80a310a2211c430887d1d3e14b40488f8d1d123a3c40986371ae5160e2358d7c8a5b205c19fcdf5067e1e3409492ac867f37d4010850d02523914603407f9bea4dbc03f8745067d01fe9b780210a2614442868c0f00fe307a1e4c5130a220f2228dc02104d9140e320807888b311648f384ef1ae104d609a902089f3123c30743fb87c6326a13dcd2308b103b646d81c4811b00ec705826c810f024400d808d010e09ea061c4f918ba312c0678ae107f62d4411e8521113e46c40768ba317a2030ca2b837b188503b644b80ec89f312f407643fb898203b2190c1e3255903b619080cf189623740cd838917a20354076850900423cfa190cc4b18be31843bd80cf15c20e1c5d1838906f62f4411c8c631886030c9d64145828a046a161c02908aa1a42102c2c3244904ee09d820485c71ddc47c40cf85c613e425e82e309f24ee46258321019e32740488b6700a632ac654823f0c361aca067c02101222d9c654823f00a632ac1fd86b30bfe14943a888a3119a19242d080cf18ea05cc03f8ca50e8e4dd21fdc053195632bc2fe8021248e1c0483f432185c613e49dc8c00863f00842fe8c4c85c70b8c02992a918be2f441c383a1084a2e8c62e8c6306f617f42108c4285c70b8c62542ef81e20a0432f81bf1dda0bbc18f80950ae6166a171c503194a02540298cab01e228f451d86d701222d9c080929919520c8411f81750d721dec292849f25a6228444e805d11c621ac171432183ce0a0432f8e63063d0b8e0ba86b9047e127c1fd877b2702248c17192d30cc2169401783212901140e0488b6725321e1465490d318e913e665692a918c113b609482f31d31134e7e786df1f4504d67928415205100ae015813486e300ac1b840d180560342031c02b00c502b601580ac835700ac0d541138056044a262c02b0ee1001e015800682c700ac0b14225805608920b2c02b02c907a601581e8884700ac21141f7805607da1bbc02b06ed126e01586fa858700ac16144938056)) (q (ReplayFast.packedGroup 6 0x41e40ec905d027a07d2117d0671dce00cc035d067045e3e746da8fef20ba0a1c840832d20aa04946f68ee7051e01ac80e42878dbe03a2117d0670aba0eec6da884b1fde2314195833720aa42043318d1720b908ae84083e720ce41e423381271dce17cc82e401d85423fbc8338d09045e42043f88797003a1b5c3d5846320f6119c83c83e10ce241c41158e9b2622160472884d701561264203841f078d00761f0801c845f419c23587ac84233b9c017819704220a847f7822f20ce34243fc866707be08f670e9070845f3604108c2111dce065c0179055024a399423181510f8e1ec46c5822587b241c2108cee703eb415483381970cae0ccc840406ba0aa049419e81f51dce00bc0cb805b00d61ebc03e41f5a0aa0cf409282111fde00ec674908127d60cf48338d0903ea1fc2108c29520fa4154108827f210108462d0827706660a620fac7fd09f60f8483841eb8e7a08bc2428e6c8357153c2a0860c818f031406380a08167024402980b28343186c30e8c48831b173c0c6419b812a191c1e78b10814f183c36480a70bc906363a48544829700fc4374131807a00ec76d410f87ca043a075cf9d20ba41f4773908101d641e2087c04d044a0f8c6c08055016f309c22480b681ef0b0416a86b30ced02de7e490c322323be488f80eb224502ce16882d50f3619dc16982c0811f10cc17a405f80be324a039c4f705ed01ae3fe811d10fe4d5a020cf0d1f6e10547e640358baa0a241a74005800a066c2e38053071a01041c081bf006a2b24039806b11821efc5e78395181a2fbc3ba87030caa0c842f692df0f1a301c27882110dbe1b6c44e904905ba062a035c19b006a014c564806b00e708f459c406b8b8e01ac94985ed033600d41c68381181a2fbc3818073180e13c436f907c80e73cdc3c685bd1d561074760840520e901ae0cd8005181600d62e3865501ee0084035810f0b8e023c0208381037e4b7c039833b00a6006c0eb829b016609cc13a8331064a134c05b90a9006a0a3c0928eeb032e052c3e2811d061a0a943f68a9c821f171c020806b070206fc96f808f00420cec029801b03ae1b7c087829b119e09cc13a8331064a134c82c80b7006a04948f9828f10523ba43e5875c821f171c010808f0dbe080484340f78402008483d408f8b8e0104002806b0702043c14c8287054206fc029801b011e175c098818d0a0e1bfc25080f700a60682098c2a1011e0a6414381bf00a6006c79b854d02620d3443980f700a6006c150808f0bae06860fa865525be106a098c33902ce07fc97084c2821f171c020838d00d609cc13a8331064a062409881a1021e0a3c79b8352834306a41eb859907e104c6029801b1e6e19542a683b90c21043e0108f9d1dce420483e9071032e00bc2ad87b681a71e34029801b098e1952039d0310dbe40d202fc7d516bd01062e38655044e0e34020875b0c5a189c336874c8083066c0298005161a0b5406385c70042006c95687730f1a05bc160805f1e7a077c7b68d0f0052154402082a080d7171c035865480bf017c01080c725824c22035c19b000a034c16a802100a62c3408785c700360e342ba8cf71c3218441fe81a1018e01cc923805300361c9c79e83b91f6620b40358d0f0aa20a62039c38d00a63864002837f0336034c58682d5021e171c02f92ad167e1dcc160833300420a8403992f281a7034c0b3810f0b8e0cbc00281a90635034e2e3865501a60ca42e3805300363cdc1aa81ab1bbd034e2e383330542014c02080d3021e171c19985b103d608041c08299051200140cd838d0caa014c00d85751c32184432283b920f600844608c071592115c469889c821f0c0c09892e1021d04c6029801b0d3e1abc267410f8c5a00143b1875b0b8e0cfc08783030c5a00140f187630eb6066c2e3838d0e9a079c2be8273282204c2087c5c7000a189c1c6810f06fe195219fc337065e36f43a643038c4e171c1818654821f14f434f810e800b0e3469c8e190b8e014c00d8004863716c4261430182ea531a0c4c28703110b46a0a8c54842f171c21682170d520e62162c70124d5055682e8ee71f3a419c0aa907883eb07d421442b1885a3862138c03104e109ee1b6907e843b0874873426b9ae22faa131cce704d5096688d900f218e3f3487581551df9092624684c28447014c00d84ce813f049c04640038006027a106c0030419088600187fe842b000c2994203800647320fcc003076107be00193e083cb000c10a41c980061e9a0d7c0030fd1068e00188b48317000c458417d83f62eda09bd05d1f3a08ac773907127e235bc6c541318af6370a087c55509850346098849c810f090c1018ddf0446021c8fb40818f020202059c021058902be0be8053026e125c059801b07c2176c05781c901a20f4c200843104360ef410140d1816604dc1f085db015e07242ee805302fa034436c84970c2215e40d783eb1082068c96d924902de19643b9841b180e149c44e886b15bd034636c8f0501a102be029813707c21b640be85dd035e02cc00d92db012e02bc10d8255086203460878404815f02242ee808f06fa0e3c04b83e10db238640688719057e174c9e2813d0c6a02bc1b884ab072d05f609b85dd00a606bc059801b09ba062c1f086d903ca4b6c04b808f071e0d840be8379063618d40578371095e12ac28441e5826e) (q (ReplayFast.packedGroup 6 0xde43b08763044e13e2068c0d1090e010c04483e70856059c0ad832710b2059410b83891d3241ea0b2c01b0c1e3914113838f06860de2068c331010601b41f083e7096e084c03492db28c1020e24593f880db01b49b6838b099218e2036c06d05d60e2c31c406d835a177c15b806d096e0e04470406d8bbe0adc0d683e104260f941f380a9016a1d8c3ad876706620dbc31c874d0b2e06a4041851702ca130a034c1ad02d21d64044863900d201b406880b502a5034600d80430052193c06881d302720d0412a41698bbe06b40b492231b3647940a9c1530b1d05a6956915a82cb121c2c74161862a0d420aec1951d4a082c1c2889e82ab08ec2fe831f0e9e45ea0a2c145022d03e63a0839e80e701749e640678bf60b8a028c0531039013e3a1839e8027464ca04858e801f010c02481170026010c02782a1052e09dc2e3800f1d320a0406785c70b42008425f85c90f7e330c07d89008027010c02782a10b8e004c00782971d320a04067890f04ee168401085c91986179c48081610f7d004e0218049022d003e0248051001e19ec0ae92d723a21e1c3078012801f04a4027804307420a842e3806701f2003c0b484c30da613e2009c7692325003e1d0800f0f0e0144024919303fe1da2007c12900ce03e41d08013001e00348cf821900e606e436984d5098501ce3b0832706a9019e021804f05420a5c2c981290026003c006828d00ce469c10d807305e5019e03387870ee60034021804f052e0a842c9828d010209dc2e383a100420124009800f02820dec1c384d501421ba4365832312320be490688a1036e20bc59b8bdb27362fea033c00d0086013c14b82a10b260a342e38129001e467c10d82f300ce0dec02880490f81019e8cc8067244504f601088ac8233105c19c4037823200fc01b8f5882331fac801410b9c36203c34840f180a64ee461740cf80422f72040c12903b63bb40408095058a49ac14280cf0122008421282d50216046407882a10b821a748fc85ea81e30e3407841198216033c08c81378d5a399208cc12903b6020404a80910042033c21282d5071a0b14150891307f5042e09481db0102024401080cf084a0b541c682c502160fec72b8fe70102024409481db0042033c21282d51dda042c14882c507f60e349358fa7009217aca5991e481e30254078410b8252025415080cf071a063a078c0e5022d02060678129058a194c04a85c905421a8c0408c27025249ac7768285019e02542e4878109660a8435186f90d8609d48fc8710819f4aa404a811725d604a40ed80cf004203c45ef926b058a244c07285eb10e61b62078d2a908c1033e04893b900422ce425c80ce80e701cc9a982f6819f04a4776828301e2076c32980cf021609140b280950409042e04a81292772194c067922d00e60e3a067c2d7019e04a4162809525d64a6401080a102924ee42848fd70b923f54320830a81f71dec60440eb8042303204ec5bb0bf6096a03dc021003901ae2c386fc803b007483d8473013a03ec2e383e320ce01ac8408481023246a2035c09d01f60f8c075806b00f6171c773907100ba3fbc00e907b08e64f340c888130b02180c33a85dd1ce60e3447040fb80f601ac15040eb80f601ac419407b813a0cdc09e807b07be03ec075407b827a419c04e8337210241740358ee71be241c40858291203a01ec0ec410ba0e2007483d8473013a0cdc840813d20ce159c0358ee700664174099907d0dbe042c3db849903221bdc4098602813b027400e907b08e63e74035905d04221174250907109323b9c0cb802f03ea1ebc09b8797052245fc80e409d80d63b9c00e907b08e63e7482e821108ba1284838805d032e3fbc2c6809d20cd04f6224801c824f1b7c69540fb809e097c83e8463003a03ec83d40eba0fa01ac117401d80d600740759081091a3e7482e8127065a0842093c01d01d64204246848900d605547f740eb803a049c0758fef027a122c26f8f9c827b03ac00e84630f5903ae340806b01d604f483e822b100903ae1f1806b003a122c34080ea824f1fe44268681003a0894093822b1f3a121c83d4127824e0072112c01d08c601ac773907d11e6419c093c48320f50076093823d050e41f48408fef0ad201ac773905d003a18a483387f311720e941124287a0f2049c840823d07c6419c2328cf31fdd08f64028127047a0f8c115423d80d641f4732813c824f41e4093823d066a3e742338e6520cd08f611e83351f3908f60358ee71fde00c482e8141032e05541f1907d07de1fe43338e1d0449049e0938f9d092a419c6da83371fdd049e83c812700d63b9c017905d032e05443e387b1047a41f46f68e1d044a419a11ec06b07be07d611e8ee680d70f9482e81f51f3a419c1f3907d00d6415414390810dbe4ada143c3e720ce0ccc00e406b87ce419c00e806b065a4202035d06703ea3e741f3907d007a11ac03541f587ca419c1f381f521020cdc00e41f587ce41f40fa828f203a417413f81d883eb0f9c1f29067003b0a841da801d20fa3fbc01f907b03fe185483c806b08ca0cd4840401d803a3e720ecc32b20a904f611785a107d2097c8338463027a3e7402783372102119483d907901f71284099845b09b21bdc23c90552102168482e827f203a1a3407d844f229605ac9fe84ef098504f62d083e91dce419c23584672102) (ReplayFast.packedGroup 6 0x14a437a84b70e82108c0f1801c807b06ac01e84b70032014c1f383df07c61bd42b792990092326c86185eb0a52012c0e086b1121a11c2025c3632375012601e8251003202441f386f5028a0b542b786f5007a12dc1f38d891552147c07c8d1c807b0f9c08b83df0dea00f4096801c807b1bd42b7803d090a01248d5806280931d0468e403d8ade1bd41f183df07ce00640d585b5020206d402f821d113246ac8dd854f0092439c1f38ef91f9200f41f18019043a02ac048810107ce00043dc87b1109e1fcc890856320460eec80584630522012c261806d0585017e02f821d113246ac8dd854f00921342051cef1032e3eda024c091091a092402480a30215017e242805f00c71d04031405f890a02e40488053235646ec3738d1d09ea19dc16081e707061e6c3bf814900be06dc48341b5a1863bbc2f590af2172431c8dd84d70ac6017467d88e708720cdc7fe41ab87ce46b400c90b1252a2aa4394824f233e0ca4032875906aa058a0aac155097a305c25e838702aa15240d3838919ae17f406a85090c1e3dfa0aac155034e364c1c381b5096606ec061875507120dec93481aa83771dfc5b3839501be0fe460a915f036e0dec5f941ab97e606ac60e41b5896602845e0923507f2228445180c3111623343aa838906f62eac5e292a70c5e0f0c30d86ed177d05565668387156e12f458a8389163205540d341ab8e0606dc752815522f6100c9cf889d113e26f44e08be10bde17dc73a88372362236435e8809277a186418488ae834f01ec08e41a18d760d6c371419b8b8e006440b85c70b6a006400d81eb07c6006400d860f057a17742c740bd9e9202f4853419595f2041c0234169862e04fa0b2c61b0efe4d2207fc021023a3a641c4838706f60e8443480a101fe4de421084ca8277374c6d893db1f75024e0388092825b078c7d840639ac2018c27f41198b8e45b207bc1b70e06080a059d127003a01c63208051804203c201ac4eb121a101a00cc01900a6094a00cc0530c1e01c400c8053035600d438a827d0c1e1d0c3c08f19016617741a4853b0bca50f404a8701084a04b415083311cca0b2c47d8dd100a20a7a059c0530c1e0e3404a80530c1e50f40d580350032179409d8579022e09f40b287d1096100d6029860f084a06d41628743073e00d402b827d0122130c00c819b071a117c55381a10da603dc861403580a6183c0da82c5084a1d0c1cf8091098600841c6845f0da602cc82f40198e0e06d400c82f70ec2123a00cc7070e7e1c1c0b4874300e200d41cf81b5012a014c8c8820907c6014c8c88383071a06d43ac8761058a16441c480910e52139c00c83310986128c165881080330a5c1468019101e04620b4c45f0e0d00d638387390e0e06d42b6803500e21c1c3a1839f0122130a08ec9bf001704740058c29181207640e98b44817f46cc90a4057823a002c0ec8b45029208dc6178c09137e30a40dd8522801704740eb8195184207645a2817501e2002c02b8ad5018e4934617835b18122fa41bd875517f22f540db822080af015c6148c092772047460481d9168a08dc0ca8c21185e179c35c8523113a4aa41c4837b1e3a2f546188bf91822188c0f74057886e3022005cc19096e07645a2811d046e0654610817513ae274c6148c09034e30c475287791d4e228444e889f028e050c3e9883711b24a04005816907221c0c28593bf25c606dc8a2916327ca015c46a400b846e3a9445087d32502227c432889d1122238c4458ea70286051c3bc86b907461a0c34493b327a6542c02e858703b6110c440887d0016212c29b80bf07760fd420c41dba33622141f983ca83b33024132809115aa03c425f8c29034e056c6184195a04e30241c38c090742069c6188c290142076460c84ad185e0c3c44e88371142238c41787d30ef206545f4939b0fea4c7c8b54195832a06a20ecc0a103a7069c61882370d3605240ddc89f236248540b441a787123022078c0f1137e30a20c7d42d01e303c408ecbe5014103c60c78ad501022f540488b45047630240788425060a30c440f8ea5023a228444e889f105e20dc8d8837b17f24b8c90a850b277e0b640a1939b1a0d06561838315277e2fe20c7cc09071230c4974816882ff0eb408392c5208505a61bd8bf882cf03542c7406784720314033416581221b74492415b8ef21c8c9b24159875a083c91841538a860d92076c54b04d21242014c02905061992052c05301aa171c32a81770af2054c025805328de19643c180530caa525c00d8d0f03be33dc70c81f10bae029407680050402430a076c243034e03b20a9d2930c4e2254336400d801a0a2a09cc17f037504b6329837481cf00c428d40d1807e09c2041c33106663f3a028c05112f901c639f820680db003403840078882001a034c63f0429018e81282cc8087006c0418043035a01a41c6815900c607ec014860f015e054a034c1ad01a2020c021861502d609ac47083e7025e01a425e83af0c1e1d0c3d2863280d3010c0d680d102d604bc09683310c720f84470826b101e185400d808300da01a43a1872f0e721e9410f8139051a141c07384c31d3211f209cd375081a163a036c3e70662010c0d683a106f6130c91181390dfe1d643b08767111a1d32034c043035a03440b5812f06620f9c1f0808302b601b410980690b62183a0adc38f064e)))) (q (q (ReplayFast.packedGroup 6 0x1e0c057816680ff024c00e85c70542399424190c30042014c2bb85c70542399421682b10446034c25d80a5076a17b403f80a11c8a1b2c0108ac901de301a03fc07f0009024e2e383e900df029c04983e107be02cc67b81c500de1a347cd86a701fe089c00e8b790c62357a07fc09307be0f841ec8b790c22177415080a50b1d02ce1f094db0389029e1f0904b0eb207141e883cf07be024c029801b16f20a846bb8611058e054ca1c82730a99024e3c1929701260f840e240938c0a1e0c3038053003601bc4af92190592129c316851f088d01ae1f4803f012a1e2403585ed071603fa035c3e9007e02543c484b9004200c4078833128fa024c035815481270084078947d1bb601ae2358333016644a201fc3e90f12025401080310dae03c401f944b1b621fcc45c806b082a01c404984971ee901ae87e93ed224900fe09483e90f12025400d802100621b5c0218299007e01ac804900d27da22f4426943d0b8a044c808406b82520fa43c48089012a006c01080311a8e183ca1e80a7071a044c14680d50de64dd4769403f9f963e247df803f00d5041e35d81a281f7175422e934b23cd03e600882a081db04048058ae721f1039e0188019012a09642b181010d9a039c0cb83df1f122b9c7df40e7820200042f887b91f1240444278636816f00c408090b90b9e5152051c0fb1815027e023801c811b23d4018408b84c63dc2040caf90039012604d93231ce900ee39480d902c500c601880ed21d6006400e8129006201246c18021031e02dc01d828f1de203b48758081003a00845648049003a02dc01d828f215e00846c9812b1535012600e803b006203b487590e9004200640248ad706661132024c03101da43ac0248019003a008408e80b700760a3c7788081820e0bec7ac81770215012600e80b700760a3c77880310252008402992db014a039a01dc03b006203b487582a1012a010a01dd003003a008404080a1006243a47db803b011a012404586d710e643a469590d6811700847db87bf0292300446080a308990126024803101da43ac75a808a8093027c00e8129006203b487582a121d2023402492db0dae113439f8e6d01471214873409f806243a48018fb7007634ac43990d68093086c04090af003a04a4010809504aa4c1c25e8048811b00c49c84081806242bc05b801d0042075c1c38081000a06440af8fb701f2400c33f80a3013e023487281250cfa424a07cc05300420a3c0528ef101cf50fc7ac40a3803a00c407690eb215e0204002815f1f6e06440948d91070e0e340eb8021200604ec3fc87cb029e118c1bf80f881030e3401880ed0c1e43aa018c01d0042171c08e8031010243ac2fd90e701460e3443482012529028e04090eb003a00842e3811d0bf600c407380a3252a0e2443440a381ce020487580b7215e0a4c06a8aa9084a061c12780a307ee344a073d0e7006202dc00e8293215e171c74c846101224a543e480a2810304648734031803a02dc1489003215e0a4c77880e70b8e0084040828107be4dd4018801121da1a947af82e91f6e028c476867321c9039e07386290aca43b40cd90ea8063007409482f30452086c8208145016e0a4c77883df21ae01741d3937501020b5c1489003006242bc2e380210fe2201c41181610146003c42c811f222604247ac4161804204743df8a9b16760e840b28b42828b064405b82931de20f7c86b805d0522400c00893cd21d904c615783b7002252ca05bc131016e2da209ac095052d04c614f8095003a4084098904105b204a417880ed21d617d4094802125b62f3a098c01d01da43ac14c829f02521c04797855706f6364419980f98a8e230205bc5c7052a15cc07c80b71ada43aa07ccef1215e408400e81290042410417882d901f2042c0488b3302570cc4051410b81720074010811d1d320e841c4838726f221a4050840306f62f3207cc01d00423d6494a8552816f03b414885ed016e0a5414885c7015203e415a82b906f642bc00e812900423a640488aa902c20bdc16a40f9a15e00740948eed011e0d1ca37838701461efa076c5ed003a43a432a8070816f1f648d24099a9424172043c0df05f648c203fc15f010d01b682f8fff217601e4866406387ca3d341f180b70b19015e02b9379027a01fc17d8b3321a62f2a030c1d105e1012645f82d4807b17ac0558c9a802704c47c3401187be00f400d801100261214024806300c21c5c280872d0e6a135c1ff8357057901861ef804926ea00f41c3806c809300440248013090a0182031c013090a0044030c56f0dea018a024c013090a004437a856f0092187c26b83cc8093004c3a083e3002200f42e3865b002608cc24283e707be1bd42b787170d62367c68e865d207246ac2049195017a02648df806100920b5c23883870f25018688d90fd025609ec47f4049a37e0eac0248f5921ae4104872805d1cea04ac9914049a37e0eac20a85631e623dc47b285d102560174030879d05c204d4404873b052205f41554013807a0f8c37a856f0092187c2e3860f002603e41ef83e300da03549ba80ec81f30f8c024856f0b8e004c01e948c81db087405585f909f9012601e83e3033636fc8c9401183360f8c024919301da02ac1d084af007a0f7c06a8d0f00da17e4008937509f903b602483e303360872036c6c70039017e14080ec8093) (ReplayFast.packedGroup 6 0x1a82000c095022e00cc0008043032e00ec01e8035003202446448ab2806b00d400e887328a600440218021007600f4055804b09ae344c073403b806a00f4018801d0042010c805856b10e603b201ac035000200cc01f801d0032010c0cb833128f900d6019809504e6045c554801d0042172401a824f070e0b3a000c01d006602540808461022e006412790b10086000403287b5007620d419d835c807b0f8ca2988f5006600fc04a8117003a006457c947d032e118403290b0806700cc00c90c70ac215648648011218900ce01980951dde00fc00e803d066200441ef83e3016d00ce7fe80470abe15ac01990c4808f02547778ffd020201ec482805d21720f7c01f801d007b0064a50403580a6047405c809105aa00d402380cb07ee028411a8251180e149401e889f028252fa023c0950e52024416a803513660f6c027803d812a00742688460806b26cc023803d006a07f40fb81ed019a03cc29f91bb09ae05a201ac09105de011c01e83eb179e014c08e8e790fa24df405080350aa217646038525113a21ac97a8bff012a0a8400e83df0259011e029811d0172032c1fb80a1046a09446038525113e00748d884610086065c0f0403d840202441778bcf199a26cc029811d012a1f449be80a101ae15442ec804d003213343ee803526220a8409a890f0252170438282770a4a08245ff85b70e160b9a01ac3a1012200d44d9809504a2036494a8047155202141fb801d008611840cb804f156600f4268404f877a1354492403d84a2025455483f7121a095c2f491bb038213bc2e94035812a09441d08053023a4a5402390c30bd600f408d890d20ba00d484b91bb294223ec2a581c109ae3f8c29c404780a6013c3074043812a0064021803f003a0f8c57c404380860254023824f0236045c00c80650075011e0218095007e024403d8eef05aa00642e480808087025400c803100f600fc0488efd1dee3be48ca85fb015608043e88d130142010c7688edd04622c5c77f81490e822d2201fc053034d00de8c3846508d63f1a019c3e3006100be80591231a8e3f2200fc0071ef200bc008800a800f00cc7648681005e18ec0038f1f003e01cc3148f650fe60f7c45c8f750fb614ba019c68107ce0152017cf51006600bc0038f1f0ad60ed401b804704de1fcc45c87f7106a00fc00f8f750fb64fb41af8f650676015423a403380f2001c78f80471ef2007c039803280ab001c78f8f750fb60152023c02f076a011c30786bf0e7a163a023c07b023a011c1f3809e808f01ec0088f751d92001c78f801f0c26011c7b2403f80da011c0178007076a00742e4803e80db007416b802f000e3c7c2b583b5006e007c01080471eca09b43f887f90ffa199c6c38f251c3a3b24149806f014d011e439800780da001c005c0050ca9001e005801d011201b408b800700fe04f2003c06d01123dd400e80711eee0a7c7a8800b025200bc1da83e9022e0084140804719860b543ed84b5000e183a023c06d1eea007403894611eed002e044802f076a01b400e83e9022e008400f84c1096612f43c48a9b00160bec0238b330af20a7c1428863058d022e002929281130f8400e8097004200bc036801f076a01ac5a3807f86661f6a036c29500223de41988f0d1ea200bc0368ec880f30f9c764406d8fc600ca00fc01f066201b200fcf0d1ee601e40088f7500da15f4242801f0dae06440178f5106b6065c764828f1e4a0f847b286210b5a119c24c8f710b4e130c1d984d909ae333a03cc06d003e3d443ed8197052a3b22036c06d1e3e007c36b8011054201be00e80111eea00bc1f08db51eca118c281807928823dda036c01f0fb60f9c00f8f510fb6171c1ad81911d92065c786806d1eee45b47b9406d803a003c0108f1f005e0ed42f6919303fe0c9c55d808b1e9100ce1ef8f64803f01b40088f75003e00bc7a88033051e3c942c491e3116e1ff41f08f6509f60cf41968f48806701ec036801f1e3e00bc0088f750aba0ed401b826d0fe622e49f6803280db007c1f38f75005e3de400f8f5100aa3c7c1478f250b2a09fc45e8f49109a18dc1958f0c80ab00bc6e6803387c23d9200fc191005e0ed4764803300aa3c7c7a881971e1a01b47ba8f73066a0c9c7bc80a71e9203a433186b70826007c758871b1c32468a036cf1f00223de431487f7118a00bc2b583b5064e3d249f284630d6e3dcc09981ff02d6003c00e40559d923d440cb83311e1900be7ac806d00fe3c7c02a802e80db00bc24a8f58805f3d64786802f00224fac7ba8ec901123c7c0378f6500ba01b2044cf591e1a1b44017cf59005e0f9476483e307b23d947bc8f750ab63d443ed93fe80ff3d641f18f7500fe0234786407f9eb200bc2d08267014e01be1ec8f5880db3d6401788a70ff2199c03e81971ea10116002860e805f00bc1f28ec8808715441928188800b01fc1f285c700de014c00d80430af20294022828f033a007479b8097011204a4190859f1ff24c1c3c185dd0b1e30d40028504808701fc029804300fe0f9404980370b8e19fc018806f0c7601b423183bb109236d445c8b0280db01b403f83e50b8e014c00e81290f120c8404b8233260e1e0c28480050319029e7a88f651eea3c7c0938f788127170c036c07f0b8e0f940378093012e00c431d800500d9024e03f83e50b8e014c00e87890642)) (q (ReplayFast.packedGroup 6 0x6fc01040058056018c01583e5000a0f841f3801f006200748d29193025201ac36c84150072182414782f11936003c03f8485057500e66ca8031003e105487e8587232601ec01c86fd19360e8415d8741070e1c5a015c00507c20f941f3802b00f600748d28129004201ac00b86d926ea06fc1798bdf11e100ae00e802126ea00aa002c3e5000a02e4039821c8057000425b802b000a0344022806f013e163a003c3e7000d027e39781f2809301241e0408b803a0e1c1c680ea80f3022c03c409b8116039a044c08b034d01460458050810b022c08e407f8116035203ec08b0165015e04588708043022c04240078662001a007c08b001600841d086e700ad001e03e8089001e0a5c2e483e3232600446d381ff001601fc00383a10ed1003e03e800f01120f8c064808d043901f61f1807c811300041d0804106620a5c00e807f811609dc2d080210112005c028807f00ee0a0448080ce80fb01f4064907a80fb02bc2c0405b82ea03da00dc02100160b52004c7750d720c0400d80091cfe221c31e86e08093016c2e8809b005a01f43cc87af100e22ac14e82ac803348d444f88d92362227441b88a90ef20e449ee93bf036e4984381939f01761c94331836b0032072406e80488127024c1c6838900da027c00f4093871a02841c18389098212e460080b7180e148444f91b116722fbc0a492148103025c12340778c76028a002c00501b1005e00587be801b005c006406f800a09f2020c4bd000100ae2578000805301dc3c8401b8eea0832005c01b001600a4094802b01b60bca015c4bf00420764014801b05ae000404b8c1308660a0c040802b2942010457c806f032a1d5c17f87b280df006c1508273005204a472b80cd10d900ae015809700360fa2015c097005210cc00d8c13050602048fb82a104e60a14a5184b5097600041ec83d70e224cec12e80b50126071c18e855100de464c1c19147027d00a600d939100520e84010867b023a035c27180a723a21dcc04b802b014202f4752889f23620dec19880ad1d8649840b680b080570e1c014c01b0016021200dc01b025200a4015806105e60a4c219402b803647443b984e3074200842e381d901ae029c1c3837b014202f4752889f236200ac05480ad24c202c40b680971d8502c60db839100420b6c8a28105007502b60108359008502a61268141035a0cc40ee81b302c500ae8e8875903020d5419380b08053006c1bd801b049a04a4015800f034a02b416f8157005100ae8f2801b0742000401580970522192c73880a905f900ae00d802b016347443ac84db05264a22015c0110672006c1d08001049a05348f2802b0a96366c17e401b8042171c0ec8129010a03b406980b305ea0a8c067827705260a441418011010247dc00d91e506720c1c339837709d20bdc03f86bb009a2fbc602928d107620fc41788a5069648d40bd945f180d006e07685c701a6021409482f505060a4400d4081801e057c22780b1025e020406581d481db171c06d808481d30e4c08340bd847608e40294023a452008a04acc2d17ee2d0c3bb85b880f3039c600406387420006002916d20f60084031800100f2118c002916d1049018e2c68001808a000409b8062800301e40228095000a02bc09487390e861cbc19881b9022a12ac1c48001010a087c14881bf0da902be1b98044812b12e403cc01d004201e40768095008a0e3405080af01d202f40028021071a02841c4808502fe05d40b98c030f0a2f72074c389180d02f61c487be812b03b40948021000a02541f383e127f201ac26180e90f0a1b4c125808505da011204ac02100a603b4027823f000a03c43bf80790252466405e80a10292480444f91b101de02546388034812b1c348cc87390e86077413081b3012a13942ee839d007903be03c8005004203c4029877f01da013c05e80a12402227c46c85ed0c16488402a85dd0b72010c0778035057e3ee422e927d0966012a077c079000a0084078805301da013c0a4812281db025c00280ed010a03bc2da8285053d03be002827d000a02148cc84330d2d03b68e88787008901e6002802101e201e40328c1701ce0bec60d80c30eaa2f848698b67012e138c8cc84330d9d0346002916c817b0e340224041a8fa007200cc39501be06ba003c6090e36464c8d2801903fe0c9c1c483831936479400382a906220b54026833b018e3d841318f5a800f342400383690179001e8d2919308d60104003801989ae3e5423f854b094a1374739840b03d2113c1df400788ca001c20a911a8027052c06880128003000400c40e980021e7a00dc01b0261015e000805681cf00040aa40d98002205a014c01b0051035e000937881ab000409e40d3800213b2066c01b0a29032e00d81ca819300043a540b98002125a05bc00102dd02ce00088be815f000436540ab80361c3a053c00110d10296000876c813f000406440958036073a049c00109c1024600d87e6811b0004a4b408980021b1a042c0011d31020600d81cc80ff000466140798002376a039c00127c501c600086a080df006c237406d80020352032c001159901560008ad880a70004569404f80022a6a026c0011591012e0008ad6808f0004562404380022b1a01fc00115fd00f600d843a80770004561403580022b42019c001159d006e000801a8033008400280f1033e) (q (ReplayFast.packedGroup 6 0x48e88759000601641c380a106f61d6c1268007027200340028081064a0ccc13a806f00e206c4011804703060a8c027803d122210d40058ea5273e22845ed83ed17e9002e03d8bf717ce307c11692e28007002400084e30322007a000c089001201ec0018389000230b45a48c330efe0042000c00900f6000c006838701420e241bd83250666002c00b805f0002004c5a1800f0b5e2cda000c00900020f8c148806101ca1f02009c00900f60e1c05080030016001c002806904ee004c00c8ea5216a005444e8bdb134a268403b8720803301ec2288be68027002403d83870142118c009808900f6019c5fb40178012022403d8777014202f41ca80df0c3a007c0128bf70e261c0c0fc8be70352307c35c805a802b01ec0448013166a018c59b401380f6022401c8bdb134a268400c4003801201ec044838701420e241bd8003185a01145fe4003801201ec044800d01fa09d48d3821b06660dec3c58387014202f4002802709721724259809b27fa02442e580030092008c15191e5009e00d42a8811f002605248ee80831d9e1a3c3438bf717e226b44d48bf508a605fc0ac861b01c22d3c1e280290fdd004e03d8b43273e2cda001c08900f6003417d80028023434c012805f17d9003e03d800901120e1c050838906f62d0c59b8b35003e018a006c00d00220172006c009070e001400388730b1a00b40368012801701ec04489db13be2fec6158019168d000e00483870142024c00f84b9010a23ac00483870136002461689cf0142052405e808506f6020c3898bf7012a1c7400140098012002c00e4009801e168403d8085001a005400e88c1004200ac00480eb013a243a006c07b002a0b5400e8021003601f4006818500a2154431c40158b92003e03d8085001e00bc004400f801e00540348277002e01ac04f801c802b01ec04280410131003e007800505420ccc25e80b7096612e40208005054209cc034807b010a1c5400b806b0092013403c8c070a4a22844458015003a043c0ca401580f6001c0028031019e300c00a81bd180a10d4055808d0a5500c6003807b0fbe10d45ee81bd180500be02b801c805b00dc01f8031005e00b43f18032803f0b5c00f401785ae005a01ac42f00690026004803480c3018401a4071811e00d2006c00d0069004e009947480df10cc01a406b837e00d2010c2d70041017e3aa803480b34e3c01a405785ae01c2028c0f50069013e159803480930a0c01a4047850a00d201fc0131fd500de0098f848067004c76c403180263fa2017c0131fe900b60098fec80470bcc01a401b80420a0400d4013800e099c002801301f20ce2009c01307c6099c02e4013800e0ca403d801304ce00c4039802e802700c403f856b04ce0014009807b04da2c5c3fc8463109a008c01b83192325008e0cc863701c5000e06f861d072a1ddc001810d0f761ef440a883703de072446c82e502e200b2001c0df0c3a0e543bb80750046206c41f88f700060b94016d1630385008e3f081e50326485200fc01f1b2602241bd80350c3a12d4005806f072a013c3bf8033007e01ec61289e31866279c02a86b901be090491a8023014648c444e82a7005a062c02c836702f2072201fcbfd07f200fa019c03500de013c005803300f626a44d6804317f6037c120802300921cc2019c03500f60144381877f0c3a015c1208033008e03a4452886680af187400591c680a3025c1268181229a2d640a0807b01423a9411d80be809f187425a84bb00f6305c6168c2b17ee307c345877704f10096012806a8093037c30e92351c1e021c44e85590b46205441b8049239d00d6028837b006a01ec599802b00be12fc5e94045836e16aa01ac0350056015a01ac07b008a00d45e94045811217ec0228777011616e41c3804e811701ec5e6407784820e440db8aef241e02ec06080a480bf00d402bc07b17b1013e03d80a0806b00d4027805180f62f3a027c387009e015c00e404f818a0574201815b00a22f3c1bd80ac808b12dc061403b848208fc027403580f600ea003c331000a001c150403398560904025401780420072004c02b00f6021405384bd095e12fc25b8005008a007c00e812900be005c57c808b0bf609ec032803300960024345803529060cd4088405f8056011405384bd095e0f8c1ef9193234a4dd437785290cf2017c1784017810a00ac05083a1037e01dc46080eb11f602a400b40a78742029c03640a9819e1a2c34240a7800a029c19980f8814f01ec25b84bf097a043c053820103f60b2c3d182d50cbe0a0407d40a7896e01ec60040098d160022052c1030392064c0908344803306dc3bb8018814715fc91a409f9182005c48790b5019d003e007801c80bb001415040598f32016402e849e80ff00ac022406f803a0e8400b401f803e00741c38016803f013c03680c7003d013e03d804e803300640a1920c80d70bec30e881b11a2162c32682770b4201a6002829e80c748d444f88d92362227441b82410efe1c0c93093dd242a4e7c9df916323ae03040928e750612203440587cb118a05443498039807242d200cd235113e46c41208019028e485201cc6bb072648d444f88d91142238c41787d3113a1dfc1ad8cc122d653bc0d087f50cc604942d28d55100223144138695062601a49ee402b871a01b41c4807b014a007a007c07b05aa) (ReplayFast.packedGroup 2 0x20e840044001801201ec00080031b26012c0298389070e01541bd80a1008602f43818bc709760192001c00900f600041bd838900860154044807b0002014c01d93aa8003002403d8001070e02841bd91d10ee6138c0018c2d17c62ff2001c00900f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35162 : (runProg 6 (evenMask 217) (s35162,get4 s35162 0) p35162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h40 h46 h84 h86 h88 h90 h92 h94 h100 h102 h104 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35162 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R Z7236 u92 92),(R u1 Z3 1)⟩,⟨(R u94 Z717 94),Z4358,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1912,(R (R Z5366 u32 32) u86 86),Z1912,Z1912⟩,⟨(R u38 Z2773 38),(R Z6394 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3706,(R (R (R Z7551 u40 40) u88 88) u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z948 84),Z4704,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2172,Z5635,Z2172,Z2172⟩,⟨Z2965,Z6618,Z2965,Z2965⟩⟩,⟨⟨Z353,Z3883,(R Z7792 u46 46),Z353⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z4851 u32 32),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R Z2396 u102 102),Z5994,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3127 63),Z6873,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4147 u32 32),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5048,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2593,Z6158,Z2593,Z2593⟩,⟨(R u127 Z3291 127),Z7036,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R (R Z7355 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z747 79),Z4482,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,(R Z5405 u86 86),Z1989,Z1989⟩,⟨(R u63 Z2821 63),Z6444,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3760,(R (R Z7612 u40 40) u104 104),(R u1 Z211 1)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),(R Z4740 u32 32),(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨(R u108 Z2217 108),(R Z5729 u32 32),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3002,(R (R Z6652 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z408 1),Z3992,(R (R (R Z7828 u40 40) u46 46) u104 104),(R u1 Z408 1)⟩,⟨Z1280,Z4900,Z1280,Z1280⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6030,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R Z3198 u46 46),Z6915,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4261 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5091 u32 32),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2647,(R (R Z6206 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3324,(R (R Z7091 u46 46) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R (R Z7446 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u15 Z767 15),(R Z4530 u32 32),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2107,(R Z5443 u32 32),Z2107,Z2107⟩,⟨Z2872,(R Z6490 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z258,Z3813,(R (R (R Z7667 u40 40) u92 92) u104 104),Z258⟩,⟨Z1079,Z4767,Z1079,Z1079⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5749 u32 32),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3037 63),Z6711,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,⟨Z1349,(R Z4947 u86 86),Z1349,Z1349⟩,⟨(R u113 Z2529 113),Z6070,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u94 Z3222 94),(R Z6956 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4287 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1763 u102 102),Z5172,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6264,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3397,(R (R Z7145 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R (R Z7510 u88 88) u92 92),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4638,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2135,Z5492,Z2135,Z2135⟩,⟨(R u49 Z2920 49),Z6568,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3859,Z7745,(R u15 Z309 15)⟩,⟨Z1148,Z4806,Z1148,Z1148⟩,⟨Z2342,Z5890,Z2342,Z2342⟩,⟨(R Z3092 u44 44),(R Z6789 u46 46),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u90 Z499 90),Z4104,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R (R Z1420 u20 20) u26 26) u32 32),Z4995,(R (R (R Z1420 u20 20) u26 26) u32 32),(R (R (R Z1420 u20 20) u26 26) u32 32)⟩,⟨(R u49 Z2546 49),(R Z6122 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3253 127),Z6999,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4308 u86 86),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5345 u86 86),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2738 113),Z6344,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3456,(R Z7190 u92 92),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R (R Z7258 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R u15 Z731 15),Z4366,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1920 u102 102),(R (R Z5370 u32 32) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2800 u102 102),Z6412,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3718,(R (R Z7562 u46 46) u88 88),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z952 84),Z4712,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z2176 108),Z5651,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2976,(R (R Z6631 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z375 u40 40),Z3902,(R (R Z7800 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1248,(R Z4855 u32 32),Z1248,Z1248⟩,⟨(R Z2400 u102 102),(R (R Z6002 u40 40) u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3151 127),Z6891,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4164,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5073 u86 86),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2598 49),Z6168,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3295 127),(R (R Z7046 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3560,(R (R Z7381 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z751 79),Z4498,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u40 40),(R Z5412 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),(R Z6456 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R (R Z7617 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1038,Z4749,Z1038,Z1038⟩,⟨Z2241,(R Z5734 u32 32),Z2241,Z2241⟩,⟨Z3008,Z6666,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z423 1),Z4003,(R (R Z7832 u40 40) u104 104),(R u1 Z423 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z4905 u86 86),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u108 Z2492 108),Z6040,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z6932 u88 88),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z602,(R Z4265 u86 86),Z602,Z602⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5116 u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6212,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3328,(R Z7108 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R (R Z7471 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),(R Z4538 u32 32),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2112,(R Z5456 u32 32),Z2112,Z2112⟩,⟨(R Z2882 u40 40),Z6537,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u38 Z267 38),Z3827,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u38 Z267 38)⟩,⟨Z1086,(R (R Z4788 u32 32) u86 86),Z1086,Z1086⟩,⟨Z2313,Z5817,Z2313,Z2313⟩,⟨(R u127 Z3051 127),(R (R Z6724 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z472,Z4048,Z472,Z472⟩,⟨Z1366,(R Z4951 u86 86),Z1366,Z1366⟩,⟨(R u113 Z2533 113),(R Z6088 u46 46),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3233 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4294 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1787 u36 36),Z5190,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6288,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3417,(R (R (R Z7154 u40 40) u46 46) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R Z7525 u88 88),(R u65 Z126 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4648,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2146,Z5506,Z2146,Z2146⟩,⟨(R u49 Z2930 49),(R (R Z6575 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3864,(R (R Z7751 u40 40) u104 104),(R u15 Z318 15)⟩,⟨Z1167,Z4812,Z1167,Z1167⟩,⟨Z2347,Z5958,Z2347,Z2347⟩,⟨(R Z3097 u44 44),(R Z6803 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u90 Z505 90),Z4120,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1468 u30 30),(R Z5006 u32 32),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2550 49),Z6134,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3258 127),(R Z7012 u46 46),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,(R Z4312 u86 86),Z704,Z704⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5349 u86 86),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2745 113),(R Z6362 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3463,(R (R Z7203 u88 88) u92 92),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R (R Z7277 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z736 15),Z4440,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u38 Z1931 38),(R Z5394 u86 86),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6423 u40 40) u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u84 Z184 84),Z3733,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u84 Z184 84)⟩,⟨(R u84 Z1000 84),Z4724,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2180,(R Z5660 u32 32),Z2180,Z2180⟩,⟨(R Z2987 u26 26),(R (R (R Z6640 u40 40) u46 46) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z390,Z3970,Z7807,Z390⟩,⟨(R Z1259 u26 26),Z4879,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6008,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3162 127),Z6898,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z565,Z4176,Z565,Z565⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5080 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z6182,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3300 127),(R Z7078 u46 46),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,(R Z7408 u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z755 79),Z4508,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2028 u104 104),(R Z5416 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2847 127),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3771,(R Z7646 u92 92),(R u65 Z237 65)⟩,⟨Z1064,Z4755,Z1064,Z1064⟩,⟨(R u108 Z2275 108),(R Z5740 u32 32),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3012,(R Z6690 u46 46),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z440 65),Z4018,(R Z7849 u46 46),(R u65 Z440 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4918,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u49 Z2511 49),(R Z6048 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3213 94),(R (R Z6939 u40 40) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4269 u32 32) u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5140 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2681 100),Z6226,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3352,(R Z7116 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7488,(R u65 Z70 65)⟩,⟨(R u79 Z793 79),(R Z4546 u32 32),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2119,(R Z5460 u32 32),Z2119,Z2119⟩,⟨Z2886,Z6546,Z2886,Z2886⟩⟩,⟨⟨(R Z295 u102 102),Z3831,(R (R Z7684 u46 46) u92 92),(R Z295 u102 102)⟩,⟨Z1095,(R Z4794 u86 86),Z1095,Z1095⟩,⟨(R Z2318 u46 46),Z5839,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3062 127),(R (R Z6741 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4062,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1388 u92 92),Z4959,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2537 113),Z6098,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3241 63),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4300 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1797 100),(R Z5320 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),(R Z6302 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3433,(R Z7159 u46 46),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R (R (R Z7532 u40 40) u88 88) u104 104),Z139⟩,⟨(R Z889 u26 26),Z4676,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5595,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u113 Z2946 113),(R Z6586 u46 46),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,Z7758,(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),Z4835,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2380,Z5968,Z2380,Z2380⟩,⟨Z3108,(R (R Z6841 u40 40) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z517 15),(R Z4128 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1480 94),(R Z5010 u32 32),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2570 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3263 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4326 u32 32),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u38 Z1875 38),(R Z5355 u86 86),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u38 Z2756 38),(R (R (R Z6373 u40 40) u88 88) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3488,(R Z7212 u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R (R Z7300 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z743 79),Z4466,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),(R Z5400 u86 86),(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨(R u63 Z2811 63),(R Z6434 u46 46),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z194,Z3739,(R (R Z7598 u40 40) u104 104),Z194⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z4733,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨Z2189,Z5702,Z2189,Z2189⟩,⟨(R u90 Z2995 90),(R (R Z6645 u40 40) u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z3986 u86 86),(R (R (R Z7819 u40 40) u46 46) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),Z4888,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6022,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3166 127),(R Z6903 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z582,Z4186,Z582,Z582⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5085 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6198,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3319,(R (R Z7083 u88 88) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R (R Z7416 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u15 Z760 15),(R Z4524 u32 32),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2086,Z5436,Z2086,Z2086⟩,⟨Z2855,(R Z6472 u92 92),Z2855,Z2855⟩⟩,⟨⟨Z247,Z3794,(R (R (R Z7653 u40 40) u92 92) u104 104),Z247⟩,⟨(R Z1072 u86 86),Z4762,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5744 u32 32),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3024 63),(R Z6700 u46 46),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4030,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z4941 u32 32) u86 86),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2525 113),Z6062,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3218 94),(R (R Z6947 u88 88) u92 92),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4282 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1730 38),(R Z5145 u32 32),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u100 Z2685 100),Z6244,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3359,(R Z7133 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R Z7498 u88 88),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4628,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2130,Z5484,Z2130,Z2130⟩,⟨(R (R Z2910 u88 88) u104 104),Z6558,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3847,Z7735,(R (R Z299 u86 86) u102 102)⟩,⟨Z1130,(R Z4798 u86 86),Z1130,Z1130⟩,⟨Z2328,Z5850,Z2328,Z2328⟩,⟨Z3073,(R Z6750 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u90 Z491 90),(R Z4080 u32 32),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1393,(R Z4980 u32 32),Z1393,Z1393⟩,⟨(R u49 Z2542 49),Z6110,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3249 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4304 u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5326 u86 86),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2727 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3451,(R Z7169 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3699,(R (R (R Z7546 u40 40) u88 88) u104 104),(R Z162 u20 20)⟩,⟨Z935,Z4694,Z935,Z935⟩,⟨(R u108 Z2166 108),(R Z5603 u32 32),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2955 113),Z6598,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R (R (R Z7778 u40 40) u46 46) u104 104),(R u79 Z343 79)⟩,⟨Z1186,Z4845,Z1186,Z1186⟩,⟨Z2387,Z5980,Z2387,Z2387⟩,⟨(R Z3119 u92 92),(R (R (R Z6865 u40 40) u46 46) u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z525 15),Z4142,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1499,Z5039,Z1499,Z1499⟩,⟨(R u113 Z2574 113),Z6147,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3267 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4348,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1886,(R Z5360 u86 86),Z1886,Z1886⟩,⟨(R u38 Z2765 38),(R Z6378 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3495,(R (R Z7220 u40 40) u104 104),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R (R Z7250 u40 40) u104 104),(R u1 Z5 1)⟩,⟨Z719,Z4360,Z719,Z719⟩,⟨Z1913,(R (R Z5367 u32 32) u86 86),Z1913,Z1913⟩,⟨Z2775,(R Z6398 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u84 Z173 84),Z3708,(R (R Z7553 u46 46) u88 88),(R u84 Z173 84)⟩,⟨(R u84 Z949 84),Z4706,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u108 Z2173 108),Z5637,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2966,Z6622,Z2966,Z2966⟩⟩,⟨⟨Z354,Z3884,(R Z7793 u46 46),Z354⟩,⟨(R Z1205 u20 20),(R Z4852 u32 32),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2397,Z5996,Z2397,Z2397⟩,⟨(R u63 Z3128 63),Z6884,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4148 u32 32),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5051,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2594,Z6162,Z2594,Z2594⟩,⟨(R u127 Z3292 127),Z7038,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,(R (R Z7363 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z748 79),Z4484,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1990,(R Z5406 u86 86),Z1990,Z1990⟩,⟨(R u63 Z2826 63),Z6446,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3761,(R (R (R Z7614 u40 40) u46 46) u104 104),(R u1 Z213 1)⟩,⟨Z1023,Z4744,Z1023,Z1023⟩,⟨(R u108 Z2218 108),(R Z5730 u32 32),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u90 Z3004 90),(R Z6658 u46 46),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z411 1),Z4000,(R (R (R Z7829 u40 40) u46 46) u104 104),(R u1 Z411 1)⟩,⟨Z1287,Z4901,Z1287,Z1287⟩,⟨(R (R Z2477 u44 44) u46 46),Z6032,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R Z3199 u30 30),Z6917,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z593,(R Z4262 u86 86),Z593,Z593⟩,⟨Z1659,Z5095,Z1659,Z1659⟩,⟨Z2652,(R (R Z6207 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3325,(R Z7092 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7450,(R u65 Z63 65)⟩,⟨(R u79 Z785 79),(R Z4532 u32 32),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2108,Z5447,Z2108,Z2108⟩,⟨Z2877,(R Z6492 u92 92),Z2877,Z2877⟩⟩,⟨⟨Z261,Z3820,(R (R (R (R Z7669 u40 40) u46 46) u92 92) u104 104),Z261⟩,⟨Z1080,(R Z4784 u86 86),Z1080,Z1080⟩,⟨(R u108 Z2291 108),(R Z5750 u32 32),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3045 127),Z6712,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z460,Z4040,Z460,Z460⟩,⟨Z1355,(R Z4948 u86 86),Z1355,Z1355⟩,⟨(R u113 Z2530 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u94 Z3223 94),(R Z6957 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4288 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,Z5174,Z1765,Z1765⟩,⟨(R u100 Z2690 100),(R (R Z6266 u40 40) u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3399,Z7146,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,(R (R Z7511 u88 88) u92 92),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4640,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2136,Z5493,Z2136,Z2136⟩,⟨(R u49 Z2921 49),Z6570,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3860,Z7747,(R u15 Z314 15)⟩,⟨Z1153,Z4809,Z1153,Z1153⟩,⟨Z2343,Z5918,Z2343,Z2343⟩,⟨(R Z3094 u44 44),Z6791,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 Z501 90),Z4108,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1447,Z4999,Z1447,Z1447⟩,⟨(R u49 Z2547 49),(R Z6124 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3254 127),Z7000,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z4309 u86 86),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5346 u86 86),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2739 113),Z6346,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3458,Z7192,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R (R (R Z7274 u40 40) u46 46) u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z732 15),Z4368,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1922 u102 102),(R (R Z5371 u32 32) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2801 u86 86),Z6414,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u84 Z179 84),Z3719,(R (R Z7563 u46 46) u88 88),(R u84 Z179 84)⟩,⟨Z960,Z4716,Z960,Z960⟩,⟨(R u108 Z2177 108),(R Z5656 u32 32),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2977,(R (R Z6632 u40 40) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R Z377 u40 40),Z3922,(R (R Z7801 u40 40) u104 104),(R Z377 u40 40)⟩,⟨Z1254,(R Z4856 u32 32),Z1254,Z1254⟩,⟨Z2401,(R (R Z6003 u40 40) u104 104),Z2401,Z2401⟩,⟨(R u127 Z3152 127),Z6893,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4168,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1542 94),(R Z5075 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2609 49),Z6172,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3297 127),(R Z7049 u46 46),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z35,Z3561,(R Z7394 u46 46),Z35⟩,⟨(R u79 Z752 79),Z4500,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2024 u104 104),(R Z5413 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6458 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R Z7629 u46 46),(R u65 Z227 65)⟩,⟨Z1046,Z4750,Z1046,Z1046⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5735 u32 32),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u90 Z3009 90),Z6668,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4004,(R Z7838 u46 46),(R u1 Z426 1)⟩,⟨(R u90 Z1322 90),Z4906,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2493 108),Z6042,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3208,Z6933,Z3208,Z3208⟩⟩,⟨⟨(R u108 Z604 108),(R Z4266 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5120,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6218 u46 46),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3335,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R (R Z7472 u40 40) u104 104),(R u65 Z67 65)⟩,⟨(R u79 Z789 79),(R Z4540 u32 32),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2113,(R Z5457 u32 32),Z2113,Z2113⟩,⟨(R Z2883 u40 40),(R (R Z6542 u40 40) u104 104),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z275,Z3828,(R Z7677 u92 92),Z275⟩,⟨Z1088,(R Z4791 u86 86),Z1088,Z1088⟩,⟨Z2315,Z5819,Z2315,Z2315⟩,⟨(R u127 Z3056 127),(R Z6727 u46 46),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4052,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1367,Z4953,Z1367,Z1367⟩,⟨(R u113 Z2534 113),Z6090,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3234 63),Z6969,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4296 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1788 u36 36),(R Z5314 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z6292,Z2700,Z2700⟩,⟨Z3418,(R (R Z7155 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R (R Z7527 u46 46) u88 88),(R u65 Z127 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z4664,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2156,Z5507,Z2156,Z2156⟩,⟨(R u49 Z2932 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R (R Z7752 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1168,Z4826,Z1168,Z1168⟩,⟨Z2375,Z5960,Z2375,Z2375⟩,⟨Z3099,(R Z6805 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z507,(R Z4125 u86 86),Z507,Z507⟩,⟨(R Z1470 u30 30),(R Z5007 u32 32),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2551 49),Z6136,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3259 127),Z7013,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4318,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1871,(R Z5350 u86 86),Z1871,Z1871⟩,⟨Z2750,(R Z6364 u88 88),Z2750,Z2750⟩,⟨Z3464,(R Z7205 u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R Z7279 u46 46),(R u65 Z22 65)⟩,⟨(R u15 Z738 15),Z4448,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u38 Z1934 38),(R Z5395 u86 86),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6424 u40 40) u104 104),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u100 Z185 100),Z3735,(R (R Z7590 u40 40) u104 104),(R u100 Z185 100)⟩,⟨(R u84 Z1006 84),Z4726,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2181,(R Z5661 u32 32),Z2181,Z2181⟩,⟨(R Z2989 u26 26),(R (R Z6642 u40 40) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z400 u88 88),Z3976,(R Z7813 u46 46),(R Z400 u88 88)⟩,⟨(R Z1260 u26 26),Z4882,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6014 u46 46),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3163 127),Z6899,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z567,Z4178,Z567,Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5081 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z6184,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3316,Z7079,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R Z7409 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z757 79),Z4510,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,(R Z5417 u86 86),Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3773,(R (R Z7648 u46 46) u92 92),(R u65 Z238 65)⟩,⟨Z1065,Z4756,Z1065,Z1065⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5741 u32 32),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3018,(R Z6694 u46 46),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),Z4020,(R Z7851 u46 46),(R u65 Z441 65)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z4937 u86 86),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u49 Z2514 49),Z6050,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3214,(R Z6942 u46 46),Z3214,Z3214⟩⟩,⟨⟨Z618,(R (R Z4270 u32 32) u86 86),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5142 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2682 84),Z6228,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3353,(R Z7117 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R (R Z7489 u88 88) u92 92),(R u65 Z71 65)⟩,⟨(R u79 Z794 79),(R Z4548 u32 32),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2121,(R Z5461 u32 32),Z2121,Z2121⟩,⟨(R Z2907 u88 88),Z6548,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3832,(R Z7687 u92 92),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1100 u30 30),(R Z4795 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2319 u46 46),Z5843,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3063 127),Z6742,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4064,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1389 u92 92),Z4962,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2538 113),Z6100,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3243 63),(R (R Z6978 u46 46) u92 92),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4301 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1798 100),(R Z5323 u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2717 49),Z6310,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3434,Z7161,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3686,(R Z7536 u88 88),Z141⟩,⟨(R u90 (R u84 Z904 84) 90),Z4684,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u108 Z2163 108),(R Z5600 u32 32),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2947 113),Z6590,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R Z7764 u46 46),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),Z4837,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2381,Z5970,Z2381,Z2381⟩,⟨(R u108 Z3109 108),Z6842,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4130,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1481 94),(R Z5011 u32 32),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2571 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3264,(R (R (R Z7018 u40 40) u46 46) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z710,(R Z4328 u32 32),Z710,Z710⟩,⟨(R u38 Z1879 38),(R Z5356 u86 86),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2757,(R (R (R Z6374 u40 40) u88 88) u104 104),Z2757,Z2757⟩,⟨Z3489,(R Z7213 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,(R (R Z7308 u88 88) u92 92),(R u65 Z26 65)⟩,⟨(R u79 Z744 79),Z4468,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z5401 u86 86),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u63 Z2814 63),(R Z6436 u46 46),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R Z7601 u46 46),(R u1 Z200 1)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z4735 u86 86),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2204,Z5705,Z2204,Z2204⟩,⟨Z2997,(R (R Z6646 u40 40) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z3987 u86 86),(R (R Z7821 u40 40) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1267 90),Z4891,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6024,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,(R Z6905 u92 92),Z3177,Z3177⟩⟩,⟨⟨Z586,Z4188,Z586,Z586⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5086 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6200,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3320,(R Z7085 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R (R (R Z7427 u40 40) u92 92) u104 104),(R u1 Z43 1)⟩,⟨(R u15 Z762 15),(R Z4525 u32 32),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2096,Z5439,Z2096,Z2096⟩,⟨Z2859,(R (R Z6478 u46 46) u92 92),Z2859,Z2859⟩⟩,⟨⟨Z249,Z3797,(R (R Z7656 u46 46) u92 92),Z249⟩,⟨(R Z1074 u86 86),Z4764,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z5745 u32 32),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3025 63),Z6702,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4032,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,(R Z4944 u86 86),Z1341,Z1341⟩,⟨(R u113 Z2526 113),Z6064,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3219 94),(R Z6949 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4284 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1736 u36 36),(R Z5146 u32 32),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u84 Z2686 84),(R Z6248 u92 92),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3392,Z7134,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R (R Z7502 u88 88) u92 92),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4632,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2131,Z5486,Z2131,Z2131⟩,⟨(R (R Z2911 u88 88) u104 104),Z6562,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z300,Z3848,Z7740,Z300⟩,⟨Z1132,Z4800,Z1132,Z1132⟩,⟨Z2329,Z5869,Z2329,Z2329⟩,⟨Z3075,Z6754,Z3075,Z3075⟩⟩,⟨⟨(R u90 Z495 90),Z4092,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1404,Z4988,Z1404,Z1404⟩,⟨(R u49 Z2543 49),(R Z6114 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3250 127),Z6995,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4305 u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u100 Z1847 100),(R Z5340 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2731 113),(R Z6334 u46 46),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3452,Z7172,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3701,(R (R (R (R Z7548 u40 40) u46 46) u88 88) u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z939 u20 20),Z4696,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2167,(R Z5604 u32 32),Z2167,Z2167⟩,⟨(R u113 Z2956 113),Z6600,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3880,(R (R Z7779 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1192,Z4846,Z1192,Z1192⟩,⟨Z2390,(R Z5982 u92 92),Z2390,Z2390⟩,⟨Z3124,(R (R Z6866 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4144,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5040,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2575 113),(R Z6154 u46 46),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3269 63),(R Z7023 u46 46),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4352,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1887,(R Z5361 u86 86),Z1887,Z1887⟩,⟨(R u38 Z2767 38),(R Z6380 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3496,(R Z7223 u46 46),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R Z7253 u46 46),(R u1 Z6 1)⟩,⟨(R u15 Z726 15),Z4362,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1918 u102 102),(R (R Z5368 u32 32) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2781,(R Z6400 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u100 Z174 100),Z3710,(R Z7556 u88 88),(R u100 Z174 100)⟩,⟨(R u84 Z950 84),Z4708,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z2174 108),Z5647,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2968,Z6626,Z2968,Z2968⟩⟩,⟨⟨Z356,Z3885,(R (R Z7797 u40 40) u104 104),Z356⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z4853 u32 32),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2398 u102 102),Z5998,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3137 63),Z6886,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4158,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1536 94),Z5054,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2595 49),Z6164,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3293 127),(R Z7039 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,(R (R Z7370 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z749 79),Z4488,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1998 u40 40),(R Z5407 u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2829,Z6448,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R (R Z7615 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1025,Z4747,Z1025,Z1025⟩,⟨(R u108 Z2219 108),(R Z5732 u32 32),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u90 Z3006 90),(R Z6660 u46 46),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4001,(R (R Z7830 u40 40) u104 104),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4902,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R (R Z2478 u40 40) u46 46),Z6034,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R (R Z3200 u30 30) u46 46),(R (R Z6925 u40 40) u104 104),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4263 u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5098,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2658,(R (R Z6208 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3326,(R Z7094 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7451,(R u65 Z64 65)⟩,⟨(R u79 Z786 79),(R Z4534 u32 32),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2109,Z5450,Z2109,Z2109⟩,⟨(R Z2880 u40 40),Z6534,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u38 Z262 38),Z3823,(R (R (R Z7670 u40 40) u92 92) u104 104),(R u38 Z262 38)⟩,⟨Z1082,(R Z4786 u86 86),Z1082,Z1082⟩,⟨Z2295,(R Z5751 u32 32),Z2295,Z2295⟩,⟨(R u127 Z3049 127),Z6713,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z463,Z4044,Z463,Z463⟩,⟨Z1356,(R Z4949 u86 86),Z1356,Z1356⟩,⟨(R u113 Z2531 113),Z6080,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3224,(R Z6958 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z646 79),(R Z4290 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1782,Z5177,Z1782,Z1782⟩,⟨(R u84 Z2691 84),(R (R Z6268 u40 40) u104 104),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3412,Z7150,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R Z7523 u88 88),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4644,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2144,Z5503,Z2144,Z2144⟩,⟨(R u49 Z2926 49),Z6572,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R (R Z7748 u40 40) u104 104),(R u15 Z315 15)⟩,⟨Z1154,Z4810,Z1154,Z1154⟩,⟨Z2344,(R (R Z5926 u40 40) u104 104),Z2344,Z2344⟩,⟨(R Z3095 u44 44),(R (R Z6794 u88 88) u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u90 Z502 90),Z4112,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1466,(R Z5004 u32 32),Z1466,Z1466⟩,⟨(R u49 Z2548 49),Z6130,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3256 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,(R Z4310 u86 86),Z702,Z702⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5347 u86 86),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2743 113),(R Z6350 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3460,(R (R Z7195 u40 40) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R (R Z7275 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z733 15),(R Z4426 u32 32),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1923,(R (R Z5372 u32 32) u86 86),Z1923,Z1923⟩,⟨(R (R Z2802 u86 86) u102 102),Z6416,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u84 Z181 84),Z3722,(R Z7564 u88 88),(R u84 Z181 84)⟩,⟨Z969,Z4718,Z969,Z969⟩,⟨(R u108 Z2178 108),(R Z5658 u32 32),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2979,(R (R (R Z6638 u40 40) u46 46) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z378 u40 40),Z3950,(R (R Z7802 u40 40) u104 104),(R Z378 u40 40)⟩,⟨(R Z1256 u26 26),(R Z4857 u32 32),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6004 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3153 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4170,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5076 u86 86),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2610 49),Z6174,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3298 127),Z7051,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R (R Z7399 u88 88) u92 92),(R u1 Z36 1)⟩,⟨(R u79 Z753 79),Z4502,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2025 u104 104),(R Z5414 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2841 127),(R Z6460 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R Z7644 u92 92),(R u65 Z232 65)⟩,⟨Z1048,(R Z4752 u86 86),Z1048,Z1048⟩,⟨(R u108 Z2271 108),(R Z5736 u32 32),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u90 Z3010 90),Z6670,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4006 u32 32),(R Z7839 u46 46),(R u65 Z434 65)⟩,⟨(R u90 Z1323 90),(R Z4910 u32 32),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2504 u104 104),Z6043,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3209,(R Z6934 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u108 Z606 108),(R Z4267 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5124,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6220 u46 46),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3341,(R Z7112 u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7485 u46 46),(R u65 Z68 65)⟩,⟨(R u79 Z790 79),(R Z4542 u32 32),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2115,(R Z5458 u32 32),Z2115,Z2115⟩,⟨(R Z2884 u40 40),(R (R Z6543 u40 40) u104 104),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z284,Z3829,(R (R Z7682 u46 46) u92 92),Z284⟩,⟨Z1089,(R Z4792 u86 86),Z1089,Z1089⟩,⟨(R Z2316 u46 46),Z5832,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3057 127),Z6731,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z481,(R Z4058 u86 86),Z481,Z481⟩,⟨Z1381,Z4954,Z1381,Z1381⟩,⟨(R u113 Z2535 113),Z6092,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3237 63),(R Z6972 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4298 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1789 u36 36),(R Z5315 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2701 49),(R Z6294 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3420,(R (R Z7156 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R Z7528 u88 88),(R u65 Z128 65)⟩,⟨(R Z887 u20 20),Z4668,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5587 u32 32),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u113 Z2940 113),Z6578,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R (R Z7753 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1171,(R Z4827 u32 32),Z1171,Z1171⟩,⟨Z2377,Z5962,Z2377,Z2377⟩,⟨(R u108 Z3100 108),(R (R Z6811 u40 40) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z512,(R Z4126 u86 86),Z512,Z512⟩,⟨(R Z1471 u30 30),(R Z5008 u32 32),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2568 113),Z6138,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3260 127),Z7014,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z706,Z4322,Z706,Z706⟩,⟨(R u38 Z1873 38),(R Z5351 u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2753,(R Z6366 u88 88),Z2753,Z2753⟩,⟨Z3465,(R Z7206 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z7294,(R u65 Z23 65)⟩,⟨(R u15 Z741 15),Z4452,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1943 38),(R Z5397 u86 86),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2806,Z6426,Z2806,Z2806⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3737,Z7595,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1012 84),Z4728,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2182,Z5699,Z2182,Z2182⟩,⟨(R Z2990 u26 26),(R (R Z6643 u40 40) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z401 u104 104),Z3978,(R Z7814 u46 46),(R Z401 u104 104)⟩,⟨(R u90 Z1262 90),Z4885,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6016 u46 46),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3164 127),Z6900,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z573,Z4180,Z573,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5082 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6194,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3317,Z7080,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R Z7410 u88 88),(R u1 Z40 1)⟩,⟨Z758,Z4512,Z758,Z758⟩,⟨Z2083,Z5431,Z2083,Z2083⟩,⟨(R u127 Z2850 127),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R Z7650 u92 92),(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),(R Z4757 u32 32),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5742 u32 32),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3019 63),(R Z6696 u46 46),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4024,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z4939 u86 86),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2515 49),(R Z6054 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3215,Z6943,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4271 u32 32) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1712,(R Z5143 u32 32),Z1712,Z1712⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6230,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3355,Z7129,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R (R (R Z7494 u40 40) u88 88) u104 104),Z88⟩,⟨Z810,(R Z4550 u32 32),Z810,Z810⟩,⟨Z2122,(R Z5462 u32 32),Z2122,Z2122⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6554 u46 46),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3842,Z7733,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1101 u30 30),(R Z4796 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2321,Z5848,Z2321,Z2321⟩,⟨Z3068,Z6747,Z3068,Z3068⟩⟩,⟨⟨(R Z485 u26 26),Z4076,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1390 u92 92),Z4963,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2540 113),Z6102,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3247 63),(R Z6980 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,(R Z4302 u86 86),Z669,Z669⟩,⟨(R u100 Z1800 100),(R Z5324 u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2718 49),Z6314,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3436,(R Z7167 u46 46),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z146,Z3688,(R (R (R Z7539 u40 40) u88 88) u104 104),Z146⟩,⟨(R u90 (R u84 Z905 84) 90),Z4688,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u108 Z2164 108),(R Z5601 u32 32),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2952 113),Z6594,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3876,(R Z7765 u46 46),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R Z4838 u32 32),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2384,(R Z5976 u88 88),Z2384,Z2384⟩,⟨(R u108 Z3111 108),Z6847,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4132,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1482 94),Z5033,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2572 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3265 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4342,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u38 Z1881 38),(R Z5357 u86 86),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u38 Z2761 38),(R (R (R Z6375 u40 40) u88 88) u104 104),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3491,(R Z7214 u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3543,(R (R (R Z7313 u40 40) u88 88) u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z745 79),(R Z4470 u32 32),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R Z5402 u86 86),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u63 Z2815 63),Z6438,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3758,(R (R Z7605 u40 40) u104 104),(R u1 Z201 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4736,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z2212 u44 44),(R Z5725 u32 32),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z2998 90),(R (R Z6647 u40 40) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z3988 u86 86),(R (R Z7822 u40 40) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1268 90),Z4898,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2454,Z6026,Z2454,Z2454⟩,⟨Z3182,Z6907,Z3182,Z3182⟩⟩,⟨⟨(R Z587 u44 44),(R Z4254 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5087 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6202,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3321,(R (R (R Z7088 u40 40) u88 88) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R (R Z7430 u46 46) u92 92),(R u1 Z44 1)⟩,⟨(R u15 Z763 15),(R Z4527 u32 32),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2104,Z5440,Z2104,Z2104⟩,⟨Z2860,(R Z6482 u92 92),Z2860,Z2860⟩⟩,⟨⟨(R u38 Z251 38),Z3799,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u38 Z251 38)⟩,⟨Z1075,Z4765,Z1075,Z1075⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5747 u32 32),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3031 63),Z6706,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4034,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,(R Z4945 u86 86),Z1343,Z1343⟩,⟨(R u113 Z2527 113),Z6066,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3220,(R (R (R Z6952 u40 40) u88 88) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z631 15),(R Z4285 u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u100 Z1752 100),(R Z5147 u32 32),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u100 Z2687 100),Z6256,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3393,Z7135,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R (R (R (R Z7505 u40 40) u88 88) u92 92) u104 104),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4634,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2133,Z5490,Z2133,Z2133⟩,⟨Z2912,Z6564,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z305 15),Z3854,(R (R Z7741 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1133,Z4801,Z1133,Z1133⟩,⟨Z2330,Z5870,Z2330,Z2330⟩,⟨Z3080,(R (R Z6757 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨Z496,Z4098,Z496,Z496⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),Z4989,(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,⟨(R u49 Z2544 49),(R Z6115 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3251 127),(R Z6997 u46 46),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4306 u86 86),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u100 Z1848 100),(R (R Z5341 u32 32) u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2732 113),Z6338,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3454,Z7186,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3703,(R (R (R Z7549 u40 40) u88 88) u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z4698,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2168,(R Z5605 u32 32),Z2168,Z2168⟩,⟨(R u113 Z2958 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R (R Z7780 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1198,Z4847,Z1198,Z1198⟩,⟨Z2393,Z5990,Z2393,Z2393⟩,⟨(R u63 Z3125 63),(R (R Z6867 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4145 u32 32),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1529 94),Z5041,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2576 113),(R Z6155 u46 46),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3270 63),Z7026,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z715,Z4354,Z715,Z715⟩,⟨Z1897,(R Z5362 u86 86),Z1897,Z1897⟩,⟨Z2768,(R (R Z6386 u46 46) u88 88),Z2768,Z2768⟩,⟨Z3498,(R (R (R Z7231 u40 40) u92 92) u104 104),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,Z7255,(R u1 Z9 1)⟩,⟨(R u15 Z727 15),Z4364,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1919 u102 102),(R (R Z5369 u32 32) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2790,Z6410,Z2790,Z2790⟩⟩,⟨⟨(R u84 Z175 84),Z3716,(R (R Z7561 u46 46) u88 88),(R u84 Z175 84)⟩,⟨(R u84 Z951 84),Z4710,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 Z2175 108),Z5650,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2971,Z6628,Z2971,Z2971⟩⟩,⟨⟨Z365,Z3886,(R (R (R Z7799 u40 40) u46 46) u104 104),Z365⟩,⟨Z1235,(R Z4854 u32 32),Z1235,Z1235⟩,⟨(R Z2399 u102 102),Z6000,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3140 63),(R Z6889 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4160,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5055,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2597 49),Z6166,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3294 127),Z7043,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,(R (R Z7380 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z750 79),Z4496,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2001 u40 40),(R Z5410 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),(R Z6454 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R (R Z7616 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1037,Z4748,Z1037,Z1037⟩,⟨(R u108 Z2224 108),(R Z5733 u32 32),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u90 Z3007 90),Z6662,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4002,(R (R Z7831 u40 40) u104 104),(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4903,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6036,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R (R Z3201 u30 30) u46 46),Z6930,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4264 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5099,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2669 u20 20),Z6210,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3327,(R (R Z7100 u40 40) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7459,(R u65 Z65 65)⟩,⟨(R u79 Z787 79),(R Z4536 u32 32),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2110,Z5451,Z2110,Z2110⟩,⟨Z2881,Z6536,Z2881,Z2881⟩⟩,⟨⟨(R u38 Z263 38),Z3826,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u38 Z263 38)⟩,⟨Z1083,(R Z4787 u86 86),Z1083,Z1083⟩,⟨Z2312,(R Z5752 u32 32),Z2312,Z2312⟩,⟨(R u127 Z3050 127),Z6714,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z470,Z4046,Z470,Z470⟩,⟨Z1364,(R Z4950 u86 86),Z1364,Z1364⟩,⟨(R u113 Z2532 113),(R Z6086 u46 46),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3232 63),Z6961,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4292 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1786 u36 36),Z5187,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6272,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3413,(R (R Z7152 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R (R (R Z7524 u40 40) u88 88) u104 104),(R u65 Z117 65)⟩,⟨Z864,Z4646,Z864,Z864⟩,⟨Z2145,Z5505,Z2145,Z2145⟩,⟨(R u49 Z2927 49),(R (R Z6574 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3863,(R (R (R Z7750 u40 40) u46 46) u104 104),(R u15 Z317 15)⟩,⟨Z1155,Z4811,Z1155,Z1155⟩,⟨Z2345,Z5954,Z2345,Z2345⟩,⟨(R Z3096 u44 44),(R (R (R Z6799 u40 40) u88 88) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z504 90),Z4116,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1467,(R Z5005 u32 32),Z1467,Z1467⟩,⟨(R u49 Z2549 49),Z6132,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3257 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4311 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5348 u86 86),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2744 113),(R (R Z6354 u88 88) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3462,Z7200,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R (R Z7276 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z735 15),(R Z4428 u32 32),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1930 38),(R Z5393 u86 86),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6418,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3724,(R Z7565 u88 88),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z999 84),Z4720,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2179,(R Z5659 u32 32),Z2179,Z2179⟩,⟨Z2982,(R (R (R Z6639 u40 40) u46 46) u104 104),Z2982,Z2982⟩⟩,⟨⟨Z380,Z3954,(R Z7804 u46 46),Z380⟩,⟨(R Z1257 u26 26),(R Z4858 u32 32),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6006,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3154 127),Z6895,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z562,Z4174,Z562,Z562⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5077 u32 32) u86 86),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2621 113),(R Z6178 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3299 127),(R Z7070 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R (R (R Z7404 u40 40) u88 88) u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z754 79),Z4504,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2027 u104 104),(R Z5415 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6462 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u65 Z233 65)⟩,⟨Z1063,Z4753,Z1063,Z1063⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5737 u32 32),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u90 Z3011 90),Z6672,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4008 u32 32),Z7842,(R u65 Z437 65)⟩,⟨(R u90 Z1324 90),Z4914,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2509 49),(R Z6046 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3212 94),Z6936,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4268 u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5127 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6222,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3351,(R (R Z7114 u46 46) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7486,(R u65 Z69 65)⟩,⟨(R u79 Z792 79),(R Z4544 u32 32),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2116,(R Z5459 u32 32),Z2116,Z2116⟩,⟨(R Z2885 u40 40),(R (R Z6544 u40 40) u104 104),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R Z294 u86 86),Z3830,(R (R Z7683 u46 46) u92 92),(R Z294 u86 86)⟩,⟨Z1092,(R Z4793 u86 86),Z1092,Z1092⟩,⟨(R Z2317 u46 46),Z5835,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3061 127),Z6738,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4060 u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1382,(R Z4955 u32 32),Z1382,Z1382⟩,⟨(R u113 Z2536 113),Z6096,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3238 63),(R Z6974 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4299 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1796 100),(R (R Z5316 u32 32) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),Z6298,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3432,(R (R Z7157 u40 40) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R Z7530 u88 88),(R u65 Z130 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4672,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R Z2158 u44 44) u46 46),Z5591,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u113 Z2943 113),Z6580,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3873,(R Z7755 u46 46),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),Z4834,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2378,Z5964,Z2378,Z2378⟩,⟨(R u108 Z3105 108),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4127 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1478 94),(R Z5009 u32 32),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2569 113),Z6140,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3261 127),Z7015,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,Z4324,Z708,Z708⟩,⟨(R u38 Z1874 38),(R (R Z5352 u32 32) u86 86),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2755,(R Z6370 u88 88),Z2755,Z2755⟩,⟨Z3467,(R (R (R Z7208 u40 40) u88 88) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R Z7295 u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z742 79),Z4460,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z5399 u86 86),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R u63 Z2808 63),Z6428,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3738,Z7597,(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z4732,(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z2187,Z5700,Z2187,Z2187⟩,⟨Z2992,(R (R Z6644 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3980,Z7817,(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1264 90),Z4886,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6018,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3165 127),Z6902,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,Z4184,Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5084 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),Z6196,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3318,Z7081,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z7411 u92 92),(R u1 Z41 1)⟩,⟨(R u15 Z759 15),(R Z4522 u32 32),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2084,(R Z5432 u32 32),Z2084,Z2084⟩,⟨(R u127 Z2852 127),(R Z6470 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z244,Z3793,(R Z7651 u92 92),Z244⟩,⟨(R Z1071 u86 86),Z4761,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5743 u32 32),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u63 Z3023 63),(R Z6698 u46 46),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4028,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1334 90),(R Z4940 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2524 49),(R Z6056 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3217,Z6944,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4272 u32 32) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1729 38),(R Z5144 u32 32),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2684,Z6232,Z2684,Z2684⟩,⟨Z3357,(R (R Z7130 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R (R Z7497 u46 46) u88 88),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4552 u32 32),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2125,(R Z5463 u32 32),Z2125,Z2125⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6556 u46 46),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3843,(R (R Z7734 u40 40) u104 104),(R (R Z298 u86 86) u102 102)⟩,⟨Z1129,(R Z4797 u86 86),Z1129,Z1129⟩,⟨Z2326,Z5849,Z2326,Z2326⟩,⟨Z3071,Z6749,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z488 90),(R Z4078 u32 32),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1392 u92 92),Z4965,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2541,Z6108,Z2541,Z2541⟩,⟨(R u127 Z3248 127),(R Z6981 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,(R Z4303 u86 86),Z671,Z671⟩,⟨Z1817,(R Z5325 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6318,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3437,(R Z7168 u46 46),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3697,(R (R Z7542 u46 46) u88 88),Z152⟩,⟨Z917,Z4692,Z917,Z917⟩,⟨(R u108 Z2165 108),(R Z5602 u32 32),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2953 113),Z6596,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3878,Z7768,(R u79 Z341 79)⟩,⟨Z1185,Z4841,Z1185,Z1185⟩,⟨Z2386,Z5978,Z2386,Z2386⟩,⟨(R u108 Z3114 108),(R (R Z6856 u40 40) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z524 15),Z4140,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1491,Z5038,Z1491,Z1491⟩,⟨(R u113 Z2573 113),Z6146,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3266 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z712,Z4344,Z712,Z712⟩,⟨Z1885,(R Z5359 u86 86),Z1885,Z1885⟩,⟨Z2764,(R (R (R Z6376 u40 40) u88 88) u104 104),Z2764,Z2764⟩,⟨Z3493,Z7219,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,(R Z7318 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z746 79),(R Z4472 u32 32),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,(R Z5404 u86 86),Z1977,Z1977⟩,⟨(R u63 Z2820 63),Z6442,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3759,Z7609,(R u1 Z206 1)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z4739,(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R Z2214 u44 44),(R Z5728 u32 32),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z3001 90),(R (R Z6651 u40 40) u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z406,Z3990,(R (R (R Z7827 u40 40) u46 46) u104 104),Z406⟩,⟨Z1274,Z4899,Z1274,Z1274⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6028,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3188,(R (R Z6910 u40 40) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R Z588 u44 44),(R Z4256 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1648 94),Z5089,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2645,Z6204,Z2645,Z2645⟩,⟨Z3323,(R Z7089 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z7432 u92 92),(R u1 Z45 1)⟩,⟨(R u15 Z765 15),(R Z4528 u32 32),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2105,Z5441,Z2105,Z2105⟩,⟨Z2870,(R Z6486 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R u38 Z256 38),Z3800,(R Z7665 u92 92),(R u38 Z256 38)⟩,⟨Z1077,Z4766,Z1077,Z1077⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5748 u32 32),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3036 63),Z6710,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,⟨Z1344,(R Z4946 u86 86),Z1344,Z1344⟩,⟨(R u113 Z2528 113),Z6068,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u94 Z3221 94),(R (R Z6955 u46 46) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4286 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u100 Z1753 100),Z5165,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u84 Z2688 84),Z6260,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3395,(R (R Z7138 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,(R (R (R Z7508 u46 46) u88 88) u92 92),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4636,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2134,Z5491,Z2134,Z2134⟩,⟨(R u49 Z2917 49),Z6566,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3858,(R Z7744 u46 46),(R u15 Z308 15)⟩,⟨Z1135,(R Z4802 u32 32),Z1135,Z1135⟩,⟨Z2340,Z5872,Z2340,Z2340⟩,⟨Z3086,Z6762,Z3086,Z3086⟩⟩,⟨⟨(R u90 Z497 90),Z4100,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z4991 u32 32),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2545 49),Z6118,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3252 127),Z6998,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4307 u86 86),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5344 u86 86),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2733 113),Z6342,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3455,(R Z7188 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3704,(R (R (R Z7550 u40 40) u88 88) u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z941 u20 20),Z4700,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2169,(R Z5607 u32 32),Z2169,Z2169⟩,⟨Z2961,(R Z6616 u46 46),Z2961,Z2961⟩⟩,⟨⟨Z349,Z3882,(R (R Z7781 u40 40) u104 104),Z349⟩,⟨(R (R Z1203 u20 20) u32 32),Z4848,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2395 u102 102),Z5992,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3126 63),(R (R Z6868 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4146 u32 32),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1530 94),Z5044,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2577 113),(R Z6156 u46 46),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3272 63),(R Z7032 u46 46),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4356,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1911,(R (R Z5365 u32 32) u86 86),Z1911,Z1911⟩,⟨(R u38 Z2769 38),(R Z6390 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3500,(R (R Z7234 u46 46) u92 92),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35162 ok35162)
