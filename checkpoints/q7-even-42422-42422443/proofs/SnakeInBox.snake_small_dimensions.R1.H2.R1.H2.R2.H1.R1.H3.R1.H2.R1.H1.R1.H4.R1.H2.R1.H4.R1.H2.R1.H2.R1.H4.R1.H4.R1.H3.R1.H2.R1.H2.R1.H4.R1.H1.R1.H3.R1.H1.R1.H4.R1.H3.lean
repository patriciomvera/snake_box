import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s32664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 10805813401) (lf 7822347307946563190800) (lf 10805813401) (lf 10805813401)) (node (lf 133605361361107) (lf 8855392031758801862734) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147507) (lf 9002920925262728740900) (lf 8121147507) (lf 8121147507))) (node (node (lf 10403029131) (lf 837759151358033948) (lf 10403029131) (lf 10403029131)) (node (lf 129205167022219) (lf 9150539907251877609496) (lf 129205167022219) (lf 129205167022219)) (node (lf 9224371956933029675210) (lf 122606687060006) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054703836) (lf 14093533244) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12013723795) (lf 864786796906020910) (lf 12013723795) (lf 12013723795)) (node (lf 11946721428) (lf 7895981175048344272936) (lf 11946721428) (lf 11946721428)) (node (lf 6778560549) (lf 1004418179181199434) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 1098989367538040900) (lf 3424537) (lf 3424537))) (node (node (lf 14698127515) (lf 963886881576763476) (lf 14698127515) (lf 14698127515)) (node (lf 17181450430) (lf 8043735273822407524396) (lf 17181450430) (lf 17181450430)) (node (lf 7449927727) (lf 129752305074196) (lf 7449927727) (lf 7449927727)) (lf 3244363))) (node (node (node (lf 1597575) (lf 756694357259911184) (lf 1597575) (lf 1597575)) (node (lf 10773348923201055662114) (lf 8043483061248158040088) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 64327672045637) (lf 1004392886252634124) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 11140644902) (lf 2039929) (lf 2039929))) (node (node (lf 9887652997286160605188) (lf 878296496611885096) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59927477723149) (lf 6862963500321660567580) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832853205) (lf 1062972119015325738) (lf 14832853205) (lf 14832853205)) (node (lf 2056415) (lf 15838576710) (lf 2056415) (lf 2056415))) (node (node (lf 10268876947) (lf 878307492667850806) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974220161174) (lf 8855274917277769089064) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 13282160193960349040680) (lf 90169349013516) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211559) (lf 945866977925791818) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736280076) (lf 1135043456478969976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687948871) (lf 7822284274044454305838) (lf 56630687948871) (lf 56630687948871)) (node (lf 13577312605488510992464) (lf 945837291111759892) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3490139))) (node (node (node (lf 1351813) (lf 1080953530431176720) (lf 1351813) (lf 1351813)) (node (lf 96218610196615) (lf 7084324427007554584600) (lf 96218610196615) (lf 96218610196615)) (node (lf 1761367) (lf 1004396185324437524) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 1098969576328790054) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 1080971124227833896) (lf 3154255887) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 9150404801462079504412) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1585337443753263136) (lf 14967079004) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 8658034753) (lf 134155183489116) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838675991) (lf 954870335869190202) (lf 5838675991) (lf 5838675991)) (node (lf 67624059232299) (lf 9150539916047970631720) (lf 67624059232299) (lf 67624059232299)) (node (lf 15772246187) (lf 9395814412) (lf 15772246187) (lf 15772246187)) (lf 3162419)) (node (node (lf 270363) (lf 8855139796094808195088) (lf 270363) (lf 270363)) (node (lf 8634058124478159274122) (lf 9150512902146787754038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 765702101170208804) (lf 16443662547) (lf 16443662547)) (lf 3260777))) (node (node (node (lf 1384583) (lf 954870333587488792) (lf 1384583) (lf 1384583)) (node (lf 11342766245) (lf 9297978751853001097240) (lf 11342766245) (lf 11342766245)) (node (lf 1745049) (lf 14966620196) (lf 1745049) (lf 1745049)) (node (lf 114852675792889672658419804) (lf 93463857627178) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1225023080250851340) (lf 927848737165393964) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 92487031319406406267060242) (lf 9150512887853136592924) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1990891) (lf 122610311200828) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 134148203774012) (lf 3293443) (lf 3293443))) (node (node (lf 1261025489527685140) (lf 1080969474624847936) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 68723570860061) (lf 7822239236948668891180) (lf 68723570860061) (lf 68723570860061)) (node (lf 139104396091621) (lf 747678906567671828) (lf 139104396091621) (lf 139104396091621)) (lf 3473729)) (node (node (lf 1237135) (lf 7895981161854204739600) (lf 1237135) (lf 1237135)) (node (lf 43435743043599) (lf 9298239979323086733370) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316500) (lf 134151425392676) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3195253)))) (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 12953329809) (lf 8855391997673941401616) (lf 12953329809) (lf 12953329809)) (node (lf 8929206034056162730178) (lf 9150666037728258162766) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896951) (lf 8707809048879858073636) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624270987) (lf 927831143905607708) (lf 13624270987) (lf 13624270987)) (node (lf 8633913990596238000266) (lf 9150666008041444212760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9224371956382669815962) (lf 122606687223846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 16375513148) (lf 1056879) (lf 1056879))) (node (node (lf 14161436819) (lf 954870335063883822) (lf 14161436819) (lf 14161436819)) (node (lf 134152365310100) (lf 9297933724652820332584) (lf 134152365310100) (lf 134152365310100)) (node (lf 1892455) (lf 134155384815696) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 990907372917112900) (lf 3359007) (lf 3359007))) (node (node (lf 14698111115) (lf 1080980471888609364) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 8855401020266358947884) (lf 1597507) (lf 1597507)) (node (lf 16175194319) (lf 9002812830075578630164) (lf 16175194319) (lf 16175194319)) (lf 3490127))) (node (node (node (lf 1335443) (lf 878297594512916496) (lf 1335443) (lf 1335443)) (node (lf 11611218085) (lf 6346436649659320827928) (lf 11611218085) (lf 11611218085)) (node (lf 12544308438262509879364) (lf 14966423564) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130805) (lf 11140923430) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537246859) (lf 837761900606865448) (lf 10537246859) (lf 10537246859)) (node (lf 130303739125901) (lf 7895981168451274506268) (lf 130303739125901) (lf 130303739125901)) (node (lf 139103053766813) (lf 1564732) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 134153975529546) (lf 2023615) (lf 2023615))) (node (node (lf 10537345173) (lf 963877534855512118) (lf 10537345173) (lf 10537345173)) (node (lf 4362526745) (lf 7822284270745919422504) (lf 4362526745) (lf 4362526745)) (node (lf 1925227) (lf 9002749775282748817420) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 9003002010946742485066) (lf 3162411) (lf 3162411))) (node (node (lf 121506572230805) (lf 6715299469142098378768) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829979639883) (lf 8855392014166615818286) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541484) (lf 9002920916466635718676) (lf 140753663541484) (lf 140753663541484)) (lf 3440993))) (node (node (node (lf 4764852231) (lf 1135014318145765392) (lf 4764852231) (lf 4764852231)) (node (lf 127005875364007) (lf 9297933715856727310360) (lf 127005875364007) (lf 127005875364007)) (node (lf 1540278906820018198) (lf 81368088805396) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16980598971) (lf 11409063978) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956871) (lf 1116999921246863400) (lf 9731956871) (lf 9731956871)) (node (lf 91277957943849737030778894) (lf 8043618171436002656284) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 876647) (lf 15839518828) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 97861904072754) (lf 17249050873) (lf 17249050873))) (node (node (lf 10268893331) (lf 1080966176089964602) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 9150566937645734903848) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68727060930605) (lf 129751768203276) (lf 68727060930605) (lf 68727060930605)) (lf 3309875)) (node (node (lf 221199) (lf 6715371526736136437776) (lf 221199) (lf 221199)) (node (lf 15906611341) (lf 9150666024534118629430) (lf 15906611341) (lf 15906611341)) (node (lf 16846315731) (lf 8707628904894762926116) (lf 16846315731) (lf 16846315731)) (lf 3195245))) (node (node (node (lf 1253509) (lf 1080953530968047640) (lf 1253509) (lf 1253509)) (node (lf 25841543503883) (lf 9297996766251510611992) (lf 25841543503883) (lf 25841543503883)) (node (lf 1794139) (lf 122606552907812) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 8707854088174666743850) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9731956877) (lf 981891932693938220) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 9298113862040845713436) (lf 12550824083) (lf 12550824083)) (node (lf 1990819) (lf 122609103093828) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 1062960569982206012) (lf 3383707) (lf 3383707))) (node (node (lf 10805780629) (lf 1135012670153392192) (lf 10805780629) (lf 10805780629)) (node (lf 68723570745373) (lf 7600896322462261133356) (lf 68723570745373) (lf 68723570745373)) (node (lf 139104396091565) (lf 765693304540315668) (lf 139104396091565) (lf 139104396091565)) (lf 3178821)) (node (node (lf 8191210140627507527822) (lf 7822203192758487072784) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 122059683872910) (lf 9150512907644345892928) (lf 122059683872910) (lf 122059683872910)) (node (lf 16980549875) (lf 90166933291044) (lf 16980549875) (lf 16980549875)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214866432035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 9150666003643397701648) (lf 352291) (lf 352291)) (node (lf 8929206034056095482002) (lf 9298140914424935563348) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 9003001990056021557284) (lf 16712130791) (lf 16712130791))) (node (node (lf 7453250302387237781643) (lf 981874339434151964) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 7084306414808068325404) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241869853) (lf 1062972118746890278) (lf 6241869853) (lf 6241869853)) (node (lf 14093889000144529899582) (lf 14093533252) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 46731190509587) (lf 1080959579020197934) (lf 46731190509587) (lf 46731190509587)) (node (lf 30239992635415) (lf 9150368779262130241576) (lf 30239992635415) (lf 30239992635415)) (node (lf 6912794663) (lf 1099000918718709842) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 120953259130948) (lf 3522847) (lf 3522847))) (node (node (lf 33537051025429) (lf 1080981571400237142) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 9150666019036560490540) (lf 680003) (lf 680003)) (node (lf 16040911055) (lf 990873288056471572) (lf 16040911055) (lf 16040911055)) (lf 3277139))) (node (node (node (lf 1409392645) (lf 878304191582781456) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 7600815246673852039192) (lf 15369347237) (lf 15369347237)) (node (lf 14295916693) (lf 122604942295052) (lf 14295916693) (lf 14295916693)) (node (lf 8389615731) (lf 909818389160493094) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537279629) (lf 927848736896958504) (lf 10537279629) (lf 10537279629)) (node (lf 1062944631225090188) (lf 9297933718055750565916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16980353181) (lf 1826886) (lf 16980353181) (lf 16980353181)) (node (lf 9445859000902036996286) (lf 15838576720) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537312389) (lf 1080971125167358006) (lf 10537312389) (lf 10537312389)) (node (lf 8120623129) (lf 9150449844055423057960) (lf 8120623129) (lf 8120623129)) (node (lf 7181262891) (lf 765688906493804556) (lf 7181262891) (lf 7181262891)) (node (lf 3375405) (lf 990907373722501202) (lf 3375405) (lf 3375405))) (node (node (lf 121506840682637) (lf 8855121781696298680336) (lf 121506840682637) (lf 121506840682637)) (node (lf 12175328513094792527882) (lf 8855274924974350483510) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17181843694) (lf 945837292588253204) (lf 17181843694) (lf 17181843694)) (lf 3539297))) (node (node (node (lf 1237127) (lf 878296495538143256) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 7822203197156533583896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430134423) (lf 1004413777510744084) (lf 14430134423) (lf 14430134423)) (node (lf 16846250171) (lf 11409358890) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706443) (lf 878297596391964716) (lf 13892706443) (lf 13892706443)) (node (lf 855780147877691534) (lf 7600923335263932383260) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1892581) (lf 122607492431922) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 945853783786176562) (lf 17249018049) (lf 17249018049))) (node (node (lf 12282159251) (lf 1135014320964337722) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 6862972516317008347180) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13429788191944845590572) (lf 76971183210508) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359035)) (node (node (lf 1319063) (lf 8855193839290336739344) (lf 1319063) (lf 1319063)) (node (lf 129757137682572) (lf 7822284280641524072506) (lf 129757137682572) (lf 129757137682572)) (node (lf 2007157) (lf 11006410788) (lf 2007157) (lf 2007157)) (lf 3342701))) (node (node (node (lf 1384593) (lf 1135014318682636312) (lf 1384593) (lf 1384593)) (node (lf 90068884478223274941366282) (lf 9150449835259330035736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12765696388745191374922) (lf 1004418176631062564) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141304224719085) (lf 11946033202) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1543675923) (lf 1116987276527599660) (lf 1543675923) (lf 1543675923)) (node (lf 133603213631667) (lf 9298239962830412316700) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852597349) (lf 12818645060) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 1098999263142838332) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 981897979403911246) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 9297996777246626889772) (lf 516143) (lf 516143)) (node (lf 15906676909) (lf 9932603412) (lf 15906676909) (lf 15906676909)) (lf 3293509)) (node (node (lf 4362346525) (lf 7822257235954015617040) (lf 4362346525) (lf 4362346525)) (node (lf 7583965263) (lf 9150539929242110165056) (lf 7583965263) (lf 7583965263)) (node (lf 16980582645) (lf 990882084149559332) (lf 16980582645) (lf 16980582645)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 136352529055779) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 6862891440528599253016) (lf 1400995) (lf 1400995)) (node (lf 51132995624981) (lf 9298239996915272777818) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 8707628905994274553894) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887580933094851559428) (lf 1116999920441557020) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403964941) (lf 9150341751067296202780) (lf 59926403964941) (lf 59926403964941)) (node (lf 8389369941) (lf 122606955495466) (lf 8389369941) (lf 8389369941)) (node (lf 2105567) (lf 16375513156) (lf 2105567) (lf 2105567))) (node (node (lf 10182981046451145187346) (lf 1135002774548742190) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 135801968418983) (lf 8855256902879259574312) (lf 135801968418983) (lf 135801968418983)) (node (lf 66528037642343) (lf 6051198665889813790732) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260709) (lf 134148203872326) (lf 3260709) (lf 3260709))) (node (node (lf 51131384569869) (lf 1117012567442522202) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459212463387459588) (lf 7822239238048180518958) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1974385) (lf 81369229721620) (lf 1974385) (lf 1974385)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 927848735286345744) (lf 4630683653) (lf 4630683653)) (node (lf 56628540137479) (lf 9297915701458217795608) (lf 56628540137479) (lf 56628540137479)) (node (lf 16443482325) (lf 1062972117002059788) (lf 16443482325) (lf 16443482325)) (node (lf 8255332443) (lf 91264834371622) (lf 8255332443) (lf 8255332443))) (node (node (lf 11610988677) (lf 981891932425502760) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 6863008536317934354460) (lf 1433647) (lf 1433647)) (node (lf 1827023) (lf 1826896) (lf 1827023) (lf 1827023)) (node (lf 1056893) (lf 129756465823826) (lf 1056893) (lf 1056893))) (node (node (lf 1237015) (lf 864793393975787578) (lf 1237015) (lf 1237015)) (node (lf 8120508441) (lf 8855364989270316662824) (lf 8120508441) (lf 8120508441)) (node (lf 15906726059) (lf 9002776796880513089548) (lf 15906726059) (lf 15906726059)) (lf 3440943)) (node (node (lf 990879889489084564) (lf 7084252365015470014480) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13893197963) (lf 7822284278442500816950) (lf 13893197963) (lf 13893197963)) (node (lf 7852679219) (lf 747687702123823140) (lf 7852679219) (lf 7852679219)) (lf 3309923))) (node (node (node (lf 11342585991) (lf 878304192119652376) (lf 11342585991) (lf 11342585991)) (node (lf 2751782949) (lf 7600878297068635340824) (lf 2751782949) (lf 2751782949)) (node (lf 2040023) (lf 1099000914557960212) (lf 2040023) (lf 2040023)) (node (lf 68727329366109) (lf 909820588183748650) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7600842263877932630150) (lf 878304193461829676) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 9150449837458353291292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1876131) (lf 1099000916571226162) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 5369266236) (lf 3187075) (lf 3187075))) (node (node (lf 14429905047) (lf 954870336271843392) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 9150368781461153497132) (lf 35738222026781) (lf 35738222026781)) (node (lf 132507057873069) (lf 738671707312914452) (lf 132507057873069) (lf 132507057873069)) (lf 3522875)) (node (node (lf 1269911) (lf 6862963493724590800912) (lf 1269911) (lf 1269911)) (node (lf 44535523139655) (lf 9298086856935755857978) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867109) (lf 115459727441956) (lf 68727597867109) (lf 68727597867109)) (lf 3482023))) (node (node (node (lf 2885787659) (lf 783715955829489692) (lf 2885787659) (lf 2885787659)) (node (lf 129204361732267) (lf 9150512885654113337368) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510733439179) (lf 1099000915631702052) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131228) (lf 557116) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10134659219) (lf 819750800632234030) (lf 10134659219) (lf 10134659219)) (node (lf 12013838485) (lf 6862963506918730334248) (lf 12013838485) (lf 12013838485)) (node (lf 7315693637) (lf 122609640030278) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 134148203790404) (lf 3178773) (lf 3178773))) (node (node (lf 6107389979) (lf 1080977173353726030) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 9150449846254446313516) (lf 1564847) (lf 1564847)) (node (lf 7584211023) (lf 9932767252) (lf 7584211023) (lf 7584211023)) (lf 3227975)) (node (node (lf 270361) (lf 8043645186436697161744) (lf 270361) (lf 270361)) (node (lf 1513271052884099088) (lf 9150666030031676768320) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980549845) (lf 90166933372964) (lf 16980549845) (lf 16980549845)) (lf 3441021))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 9150512881256066826256) (lf 10805813393) (lf 10805813393)) (node (lf 120410819158163) (lf 9150539936938691559502) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147495) (lf 945846087204864036) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476770955) (lf 878304192388087836) (lf 11476770955) (lf 11476770955)) (node (lf 6862972516324592599178) (lf 9298113859841822457880) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8191345281055680184474) (lf 122606687125542) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204256988) (lf 14764703804) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14161207443) (lf 878307492130979886) (lf 14161207443) (lf 14161207443)) (node (lf 16376021156) (lf 8043555127638289121320) (lf 16376021156) (lf 16376021156)) (node (lf 16443613413) (lf 1004423676739420234) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 115454224498756) (lf 3391773) (lf 3391773))) (node (node (lf 12550627475) (lf 981901280086278228) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922720) (lf 8855392013067104190508) (lf 140750441922720) (lf 140750441922720)) (node (lf 7449731119) (lf 134150351650836) (lf 7449731119) (lf 7449731119)) (lf 3293515))) (node (node (node (lf 1204363) (lf 878294295977984016) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 8855139800492854706200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132995510293) (lf 1004393985764278284) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147497) (lf 11140726822) (lf 8121147497) (lf 8121147497))) (node (node (lf 86321394720907) (lf 878297596123529256) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068532865973856059404) (lf 7084324429206577840156) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 139103053766869) (lf 1099000916034355242) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056383) (lf 16375513158) (lf 2056383) (lf 2056383))) (node (node (lf 10537312403) (lf 927841589735833654) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220062870) (lf 9150422822457658785832) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 13282196222757368004648) (lf 738667308729532428) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227943) (lf 1098989367538090058) (lf 3227943) (lf 3227943))) (node (node (lf 85837127663780156267462668) (lf 1135043458626453624) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736546106338197510) (lf 9150449847353957941294) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132323242064) (lf 1098959680724058132) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 1080971122617221136) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 7822194189957278826520) (lf 127005338443943) (lf 127005338443943)) (node (lf 65426781003847) (lf 12819005460) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 9002956955159259398182) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301739535) (lf 1116985074618007587) (lf 5301739535) (lf 5301739535)) (node (lf 11142328850567594852390) (lf 9297978754052024352796) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 193522637078560) (lf 1564776) (lf 193522637078560) (lf 193522637078560)) (node (lf 1056881) (lf 15838576744) (lf 1056881) (lf 1056881))) (node (node (lf 5838659603) (lf 963877535123947578) (lf 5838659603) (lf 5838659603)) (node (lf 32439015923739) (lf 9298113868637915480104) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224444023324234301610) (lf 9395896332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195187)) (node (node (lf 270359) (lf 9150287701274697891856) (lf 270359) (lf 270359)) (node (lf 15906611403) (lf 8855392018564662329398) (lf 15906611403) (lf 15906611403)) (node (lf 16443662515) (lf 765702101975515172) (lf 16443662515) (lf 16443662515)) (lf 3309929))) (node (node (node (lf 11342585989) (lf 963859940656201752) (lf 11342585989) (lf 11342585989)) (node (lf 11342758052) (lf 7084387477402337886232) (lf 11342758052) (lf 11342758052)) (node (lf 16711852185) (lf 1004400584444756004) (lf 16711852185) (lf 16711852185)) (node (lf 114852675792889672658419772) (lf 1098971775351947306) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10035389081661512728588) (lf 954870334929666092) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12550856883) (lf 8043735265026314502172) (lf 12550856883) (lf 12550856883)) (node (lf 1925315) (lf 129757338239036) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 129749620408380) (lf 3318163) (lf 3318163))) (node (node (lf 10268893333) (lf 1080971125838446656) (lf 10268893333) (lf 10268893333)) (node (lf 35738221912093) (lf 8855256905078282829868) (lf 35738221912093) (lf 35738221912093)) (node (lf 16175177957) (lf 747678907372978196) (lf 16175177957) (lf 16175177957)) (lf 3506497)) (node (node (lf 1826967) (lf 8043555114444149587984) (lf 1826967) (lf 1826967)) (node (lf 12322920481182758551566) (lf 9298276008120105762874) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13724936101522781798484) (lf 801730898994544676) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3277173)))) (node (node (node (node (lf 90119) (lf 107213658325027) (lf 90119) (lf 90119)) (node (lf 864779649611399312) (lf 9150539902853831098384) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8043744303020015894674) (lf 9298239990318203011150) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 9002956954059747770404) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476885643) (lf 927848736091652124) (lf 11476885643) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 6346436651858344083484) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810525) (lf 1004418176765280294) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 573508) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 963877534318641198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16375906452) (lf 6715398561528040243240) (lf 16375906452) (lf 16375906452)) (node (lf 7047274567) (lf 1004423677276291154) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 115455700910148) (lf 3408159) (lf 3408159))) (node (node (lf 14698373275) (lf 1117009268907638868) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 8855419034664868462636) (lf 565315) (lf 565315)) (node (lf 16175194287) (lf 81368558567444) (lf 16175194287) (lf 16175194287)) (lf 3211601))) (node (node (node (lf 1597587) (lf 819744752043212816) (lf 1597587) (lf 1597587)) (node (lf 11342749829) (lf 6715371531134182948888) (lf 11342749829) (lf 11342749829)) (node (lf 12544308438262509879316) (lf 1004400582834143244) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249018101) (lf 129753513033766) (lf 17249018101) (lf 17249018101))) (node (node (lf 11610988683) (lf 878304193193394216) (lf 11610988683) (lf 11610988683)) (node (lf 130303739076749) (lf 8043555121041219354652) (lf 130303739076749) (lf 130303739076749)) (node (lf 16980353237) (lf 1826876) (lf 16980353237) (lf 16980353237)) (node (lf 1958111) (lf 14093533264) (lf 1958111) (lf 1958111))) (node (node (lf 117108525703317) (lf 981884785264377910) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120705079) (lf 7896071247040891846696) (lf 8120705079) (lf 8120705079)) (node (lf 7315742795) (lf 91268860657676) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 990907372917112912) (lf 3244331) (lf 3244331))) (node (node (lf 121506572230797) (lf 7084234350616960499728) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081278475) (lf 9150539919346505515054) (lf 50033081278475) (lf 50033081278475)) (node (lf 140753663541484) (lf 945837291111841812) (lf 140753663541484) (lf 140753663541484)) (lf 3473761))) (node (node (node (lf 4764917767) (lf 878287699444989976) (lf 4764917767) (lf 4764917767)) (node (lf 127005875298439) (lf 6715398552731947221016) (lf 127005875298439) (lf 127005875298439)) (node (lf 1540295949585891350) (lf 122605479100436) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16846315739) (lf 11409080362) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745239183) (lf 1134999476013858856) (lf 11745239183) (lf 11745239183)) (node (lf 96218744414351) (lf 8855274910680699322396) (lf 96218744414351) (lf 96218744414351)) (node (lf 942183) (lf 16376127604) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 990889780730888242) (lf 17249050865) (lf 17249050865))) (node (node (lf 10268893319) (lf 1080971125435793466) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 9150666016837537234984) (lf 138001260109995) (lf 138001260109995)) (node (lf 13429788193594314408036) (lf 134149814779916) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326259)) (node (node (lf 188431) (lf 7084306408210998558736) (lf 188431) (lf 188431)) (node (lf 15839494346) (lf 9298239977124063477814) (lf 15839494346) (lf 15839494346)) (node (lf 16846315699) (lf 9002776810074652622884) (lf 16846315699) (lf 16846315699)) (lf 3244397))) (node (node (node (lf 1384581) (lf 1080971123154092056) (lf 1384581) (lf 1384581)) (node (lf 58827026571307) (lf 7600923333064909127704) (lf 58827026571307) (lf 58827026571307)) (node (lf 51133398278219) (lf 122606552924196) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 9003001993354556440618) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805715085) (lf 1080958476085461027) (lf 10805715085) (lf 10805715085)) (node (lf 16308986035) (lf 8855419025868775440412) (lf 16308986035) (lf 16308986035)) (node (lf 1597603) (lf 14965932100) (lf 1597603) (lf 1597603)) (node (lf 3244301) (lf 129749620490300) (lf 3244301) (lf 3244301))) (node (node (lf 10805780629) (lf 1135014321366990912) (lf 10805780629) (lf 10805780629)) (node (lf 532543) (lf 7822257251347178405932) (lf 532543) (lf 532543)) (node (lf 16175177901) (lf 8117333085738890510356) (lf 16175177901) (lf 16175177901)) (lf 3195205)) (node (node (lf 1318945) (lf 7084369458605781860368) (lf 1318945) (lf 1318945)) (node (lf 1071978770998050958) (lf 9298086860234290741312) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662549) (lf 1062939679261163556) (lf 16443662549) (lf 16443662549)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 116561319460899) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 9298239956233342550032) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 9150666041026793046100) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 1062939679261524004) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155085) (lf 981891931620196380) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 7600815248872875294748) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725718605909) (lf 1099000915765919782) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105595) (lf 14764703812) (lf 2105595) (lf 2105595))) (node (node (lf 15944596496389) (lf 1080971124630487086) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424633258023) (lf 6863008542915004121128) (lf 65424633258023) (lf 65424633258023)) (node (lf 16040911015) (lf 1062972122370768988) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 1098999263142838340) (lf 3178789) (lf 3178789))) (node (node (lf 33537050976269) (lf 1117010368419266646) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 9298239971626505338924) (lf 1663171) (lf 1663171)) (node (lf 16040911023) (lf 1098959680723976212) (lf 16040911023) (lf 16040911023)) (lf 3424597))) (node (node (node (lf 2483134469) (lf 864780748316999696) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 7822176175558769311768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 134705007206611) (lf 122604942393356) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615723) (lf 91264834306086) (lf 8389615723) (lf 8389615723))) (node (node (lf 11611021453) (lf 954870334661230632) (lf 11611021453) (lf 11611021453)) (node (lf 129753983303820) (lf 7600842270470639566876) (lf 129753983303820) (lf 129753983303820)) (node (lf 1135028616763703452) (lf 13557555274) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105473) (lf 16375513168) (lf 2105473) (lf 2105473))) (node (node (lf 14295474325) (lf 1116999922186387510) (lf 14295474325) (lf 14295474325)) (node (lf 4362412057) (lf 9298023796645367906344) (lf 4362412057) (lf 4362412057)) (node (lf 16040960235) (lf 765688907030675468) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 9003002015344788996178) (lf 3457325) (lf 3457325))) (node (node (lf 121506572181645) (lf 9150269686876188377104) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519691862294538) (lf 9150422830154240180278) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17181843692) (lf 9002956945263654748180) (lf 17181843692) (lf 17181843692)) (lf 3162467))) (node (node (node (lf 1368199) (lf 783715955561054232) (lf 1368199) (lf 1368199)) (node (lf 8486322021408760414342) (lf 9150368770466037219352) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1108007568553951382) (lf 122605479264276) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 129753781469226) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222791) (lf 819749701120606252) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260774) (lf 7822284264148849655836) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1925349) (lf 1004418177570586674) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 945853783786258482) (lf 17248952513) (lf 17248952513))) (node (node (lf 14429642899) (lf 927847087293972544) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998013082) (lf 7084333445201925619756) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13429788193594314358828) (lf 76972793921548) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3391803)) (node (node (lf 1319055) (lf 9150341744470226436112) (lf 1319055) (lf 1319055)) (node (lf 129757137682572) (lf 8855301948771138011194) (lf 129757137682572) (lf 129757137682572)) (node (lf 68727597867123) (lf 11006427172) (lf 68727597867123) (lf 68727597867123)) (lf 3285391))) (node (node (node (lf 1384601) (lf 756694358065217564) (lf 1384601) (lf 1384601)) (node (lf 90068884532266470469812234) (lf 9298023787849274884120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12765561280206010400794) (lf 1004423674189283364) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 141304224719069) (lf 120958225186866) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3422724115) (lf 1116999921515298860) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 9298275991627431346204) (lf 133602945163411) (lf 133602945163411)) (node (lf 7047258181) (lf 129757338239044) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 5369282628) (lf 3457297) (lf 3457297))) (node (node (lf 3959660571) (lf 981897981551394894) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 7600923344060025405484) (lf 1581247) (lf 1581247)) (node (lf 16980484269) (lf 9932668948) (lf 16980484269) (lf 16980484269)) (lf 3342661)) (node (node (lf 270365) (lf 9297996761853464100880) (lf 270365) (lf 270365)) (node (lf 5436465169) (lf 9298113881832055013440) (lf 5436465169) (lf 5436465169)) (node (lf 16712114405) (lf 90166933356580) (lf 16712114405) (lf 16712114405)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 878285499884830736) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 7084252369413516525592) (lf 1466531) (lf 1466531)) (node (lf 64327135158341) (lf 9298276025712291807322) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 97867675353126) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652990688889487364) (lf 1134996726765027356) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 9297915703657241051164) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241820701) (lf 122606955561002) (lf 6241820701) (lf 6241820701)) (node (lf 2105535) (lf 655430) (lf 2105535) (lf 2105535))) (node (node (lf 10182981044251920580612) (lf 1135014320159031342) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135801968418967) (lf 9150404808059149271080) (lf 135801968418967) (lf 135801968418967)) (node (lf 66528037642341) (lf 81373255860236) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 990907372917112902) (lf 3309861) (lf 3309861))) (node (node (lf 85835946946058649289785356) (lf 1135026965952036954) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459221259480481796) (lf 9150404811357684154414) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129722695761) (lf 945837291111743508) (lf 62129722695761) (lf 62129722695761)) (lf 3490135))) (node (node (node (lf 4630814725) (lf 954870333050617872) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 6420241640352802766872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832803989) (lf 1099000914021089292) (lf 14832803989) (lf 14832803989)) (node (lf 8255332411) (lf 945847186716393510) (lf 8255332411) (lf 8255332411))) (node (node (lf 11611119757) (lf 1080956277062172707) (lf 11611119757) (lf 11611119757)) (node (lf 25841409253391) (lf 7084369465202851627036) (lf 25841409253391) (lf 25841409253391)) (node (lf 193522637176912) (lf 14094426194) (lf 193522637176912) (lf 193522637176912)) (node (lf 8658067521) (lf 134154512400466) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677910035) (lf 878307492936286266) (lf 1677910035) (lf 1677910035)) (node (lf 1405158271735889944) (lf 9150512894450206359592) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 16040943787) (lf 97865930522636) (lf 16040943787) (lf 16040943787)) (lf 3457327)) (node (node (lf 990879889489084556) (lf 7600761199080276983824) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15772377291) (lf 8855301946572114755638) (lf 15772377291) (lf 15772377291)) (node (lf 7718199347) (lf 8707610890496253411364) (lf 7718199347) (lf 7718199347)) (lf 3342691))) (node (node (node (lf 1187975) (lf 864780748853870616) (lf 1187975) (lf 1187975)) (node (lf 57727112241189) (lf 7822239225953552613400) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761433) (lf 1004393987374891044) (lf 1761433) (lf 1761433)) (node (lf 68727329366077) (lf 93463857561642) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1187857) (lf 864785697394393132) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 9298023790048298139676) (lf 1466419) (lf 1466419)) (node (lf 1925351) (lf 14965833788) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 115454224400444) (lf 3219847) (lf 3219847))) (node (node (lf 7896026202252887867526) (lf 963877535526600768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723839311931) (lf 9297942734051098345516) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980484331) (lf 8117306064141126238228) (lf 16980484331) (lf 16980484331)) (lf 3350935)) (node (node (lf 1269903) (lf 7084324422609508073488) (lf 1269903) (lf 1269903)) (node (lf 61028331806795) (lf 8855392020763685584954) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727597867093) (lf 120957285662756) (lf 68727597867093) (lf 68727597867093)) (lf 3506545))) (node (node (node (lf 5033271307) (lf 878297595318222876) (lf 5033271307) (lf 5033271307)) (node (lf 102815948431499) (lf 7896161310237346398232) (lf 102815948431499) (lf 102815948431499)) (node (lf 138003542139091) (lf 1004396186532397094) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975724) (lf 573500) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10403094675) (lf 878301994572759086) (lf 10403094675) (lf 10403094675)) (node (lf 16443138213) (lf 7084324435803647606824) (lf 16443138213) (lf 16443138213)) (node (lf 7315693605) (lf 122610311200838) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 111056043720772) (lf 3277077) (lf 3277077))) (node (node (lf 10537361555) (lf 1117005970372755534) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 9298023798844391161900) (lf 1581121) (lf 1581121)) (node (lf 7584210991) (lf 115458653700116) (lf 7584210991) (lf 7584210991)) (lf 3293511)) (node (node (lf 4362346513) (lf 8855301925681393827856) (lf 4362346513) (lf 4362346513)) (node (lf 1728595) (lf 9298239982621621616704) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 909817290051633188) (lf 16443547861) (lf 16443547861)) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 9298086833846011674640) (lf 12953329821) (lf 12953329821)) (node (lf 133605361377491) (lf 9298113889528636407886) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 8117513238520078680100) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624254603) (lf 864780749122306076) (lf 13624254603) (lf 13624254603)) (node (lf 8633913991695816810658) (lf 9150566928849641881624) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 9224371956933029675162) (lf 122606687141926) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 852028) (lf 1056891) (lf 1056891))) (node (node (lf 12013756563) (lf 927848737299611694) (lf 12013756563) (lf 12013756563)) (node (lf 16376021140) (lf 8855211866882985787432) (lf 16376021140) (lf 16376021140)) (node (lf 15906676901) (lf 1099000918181838922) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 120952453726276) (lf 3490077) (lf 3490077))) (node (node (lf 14698111123) (lf 1080980466318344227) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922720) (lf 9150539918246993887276) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175194347) (lf 7748434233061047418900) (lf 16175194347) (lf 16175194347)) (lf 3359055))) (node (node (node (lf 1335435) (lf 774708755769425936) (lf 1335435) (lf 1335435)) (node (lf 10773348921001831055364) (lf 9150287705672744402968) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327672045589) (lf 860280996711710732) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131113) (lf 115459861659686) (lf 8121131113) (lf 8121131113))) (node (node (lf 9731940491) (lf 819747502097350696) (lf 9731940491) (lf 9731940491)) (node (lf 95119232770189) (lf 7600833263271384809500) (lf 95119232770189) (lf 95119232770189)) (node (lf 16980353243) (lf 12819251250) (lf 16980353243) (lf 16980353243)) (node (lf 2023663) (lf 13556645962) (lf 2023663) (lf 2023663))) (node (node (lf 117108525670547) (lf 927848737836482614) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 9297996775047603634216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13282196226605860044840) (lf 738667309266403340) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309863) (lf 8117513259410799607882) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736230924) (lf 5756068777307456864272) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027736550504384708614) (lf 7822347324439237607470) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13577380161132323209296) (lf 7748542319452104507412) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 1116999919636250640) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707719) (lf 8855211858086892765208) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834326425623) (lf 14966489108) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 8707854085975643488294) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301985295) (lf 1116985077504344104) (lf 5301985295) (lf 5301985295)) (node (lf 11142328850567594852366) (lf 7084387479601361141788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 843877) (lf 1826920) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 16375513192) (lf 8657969217) (lf 8657969217))) (node (node (lf 5838659591) (lf 981886984287633466) (lf 5838659591) (lf 5838659591)) (node (lf 67623924949035) (lf 8855401018067335692328) (lf 67623924949035) (lf 67623924949035)) (node (lf 1941613) (lf 120955675049996) (lf 1941613) (lf 1941613)) (lf 3227955)) (node (node (lf 270351) (lf 9297861653864642740240) (lf 270351) (lf 270351)) (node (lf 14832722061) (lf 9150539923744552026166) (lf 14832722061) (lf 14832722061)) (node (lf 16577880275) (lf 7748398213060121411620) (lf 16577880275) (lf 16577880275)) (lf 3342697))) (node (node (node (lf 1187973) (lf 963877532842246168) (lf 1187973) (lf 1187973)) (node (lf 1400875) (lf 7822257240352062128152) (lf 1400875) (lf 1400875)) (node (lf 2039961) (lf 122606552842276) (lf 2039961) (lf 2039961)) (node (lf 114852675792889672658288700) (lf 8117513241818613563434) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1225023081257508878) (lf 963877534184423468) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 12282388627) (lf 8855392004271011168284) (lf 12282388627) (lf 12282388627)) (node (lf 1925283) (lf 134155384815676) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 134148203790396) (lf 3350935) (lf 3350935))) (node (node (lf 10268893333) (lf 1116998271643877440) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311917) (lf 9150404810258172526636) (lf 68723839311917) (lf 68723839311917)) (node (lf 132507057823917) (lf 7748380189865518874644) (lf 132507057823917) (lf 132507057823917)) (lf 3522881)) (node (node (lf 1564815) (lf 8855211853688846254096) (lf 1564815) (lf 1564815)) (node (lf 12322920481182758518798) (lf 7822347334334842257472) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 139104933028083) (lf 90164517371940) (lf 139104933028083) (lf 139104933028083)) (lf 3309941)))) (node (node (node (node (lf 155655) (lf 107214061027363) (lf 155655) (lf 155655)) (node (lf 303139) (lf 9298113855443775946768) (lf 303139) (lf 303139)) (node (lf 8929188018558074372242) (lf 8855401042256591503444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 990882084955062308) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 954870333855924252) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 6715371533333206204444) (lf 1417261) (lf 1417261)) (node (lf 6241869909) (lf 1004423674323501094) (lf 6241869909) (lf 6241869909)) (node (lf 1007727) (lf 13556596804) (lf 1007727) (lf 1007727))) (node (node (lf 1220629) (lf 981880387217866798) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 7822203205952626606120) (lf 1499191) (lf 1499191)) (node (lf 7047274535) (lf 1062972121699680338) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 1062964968028782660) (lf 3473695) (lf 3473695))) (node (node (lf 8043618171440365453450) (lf 1135023667417153620) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 9150566939844758159404) (lf 581699) (lf 581699)) (node (lf 16040943823) (lf 909808493555843092) (lf 16040943823) (lf 16040943823)) (lf 3162451))) (node (node (node (lf 7158066364012550996100) (lf 878301992559493136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369314469) (lf 6862945483724127797272) (lf 15369314469) (lf 15369314469)) (node (lf 14832804051) (lf 122604942229516) (lf 14832804051) (lf 14832804051)) (node (lf 140754200477940) (lf 134151559610406) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 9731940485) (lf 864783498371137576) (lf 9731940485) (lf 9731940485)) (node (lf 95119165653132) (lf 8855211860285916020764) (lf 95119165653132) (lf 95119165653132)) (node (lf 14832803997) (lf 1564740) (lf 14832803997) (lf 14832803997)) (node (lf 1958079) (lf 14764703824) (lf 1958079) (lf 1958079))) (node (node (lf 10268876933) (lf 981891933365026870) (lf 10268876933) (lf 10268876933)) (node (lf 3691323417) (lf 8043645199630836695080) (lf 3691323417) (lf 3691323417)) (node (lf 7315742763) (lf 747674507984289804) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 1098993765584617552) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 7600743184681767469072) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328519692063694914) (lf 9298113871936450363438) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175186156) (lf 1098959680724140052) (lf 16175186156) (lf 16175186156)) (lf 3490145))) (node (node (node (lf 4765048839) (lf 878294296514854936) (lf 4765048839) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 7084333434206809341976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1540295949585793046) (lf 122605479165972) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16846315707) (lf 11409162282) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892722831) (lf 1135014319756378152) (lf 13892722831) (lf 13892722831)) (node (lf 131403384971431) (lf 9150422815860589019164) (lf 131403384971431) (lf 131403384971431)) (node (lf 942187) (lf 16376389748) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 97861904138290) (lf 17249050817) (lf 17249050817))) (node (node (lf 12282175639) (lf 1116999922454822970) (lf 12282175639) (lf 12282175639)) (node (lf 855786745484361882) (lf 9298239969427482083368) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13429734148749317144620) (lf 801717703512834060) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178809)) (node (node (lf 10551816850932691550222) (lf 7600815242275805528080) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 14765605004) (lf 9298276005921082507318) (lf 14765605004) (lf 14765605004)) (node (lf 16309182643) (lf 97867541135396) (lf 16309182643) (lf 16309182643)) (lf 3260781))) (node (node (node (lf 11342651537) (lf 1116999920173121560) (lf 11342651537) (lf 11342651537)) (node (lf 32438747488267) (lf 7822284261949826400280) (lf 32438747488267) (lf 32438747488267)) (node (lf 67626072694859) (lf 1004413778584485924) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 11945869362) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87970662170764) (lf 1080958479508570156) (lf 87970662170764) (lf 87970662170764)) (node (lf 16308920467) (lf 9298140883638609985564) (lf 16308920467) (lf 16308920467)) (node (lf 8929278100447367282850) (lf 122609640030276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 990907372917112892) (lf 3293453) (lf 3293453))) (node (node (lf 1253525) (lf 954876383787122766) (lf 1253525) (lf 1253525)) (node (lf 516155) (lf 8855274919476792344620) (lf 516155) (lf 516155)) (node (lf 16980484325) (lf 9002776801278559600660) (lf 16980484325) (lf 16980484325)) (lf 3227973)) (node (node (lf 2214830105) (lf 9150404794865009737744) (lf 2214830105) (lf 2214830105)) (node (lf 130856783569038) (lf 8043735284817523802176) (lf 130856783569038) (lf 130856783569038)) (node (lf 139104933028069) (lf 1098968476816998436) (lf 139104933028069) (lf 139104933028069)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 117660831105059) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 6346382606463792283672) (lf 1351843) (lf 1351843)) (node (lf 51132995625029) (lf 9298239993616737894484) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 93469628776486) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944059559941) (lf 1080953531236483100) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538124898317) (lf 7822176177757792567324) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133398294557) (lf 12819185706) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105591) (lf 852036) (lf 2105591) (lf 2105591))) (node (node (lf 46731190542357) (lf 1116988376039227438) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633258007) (lf 7084369471799921393704) (lf 65424633258007) (lf 65424633258007)) (node (lf 16577781927) (lf 1099000919389798492) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 129749620686916) (lf 3195173) (lf 3195173))) (node (node (lf 51129237020685) (lf 1135024766928781398) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 9298276000423524368428) (lf 1728707) (lf 1728707)) (node (lf 16040714415) (lf 81368558632980) (lf 16040714415) (lf 16040714415)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 878307490117713936) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 8855193843688383250456) (lf 1368103) (lf 1368103)) (node (lf 121510330785941) (lf 1004418175020449804) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 990883183661121574) (lf 8389615707) (lf 8389615707))) (node (node (lf 95118293049477) (lf 963877533915988008) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 7822203199355556839452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1827035) (lf 14966931530) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 120960372670546) (lf 8658067577) (lf 8658067577))) (node (node (lf 14295408773) (lf 1135007172595253302) (lf 14295408773) (lf 14295408773)) (node (lf 8120705065) (lf 7822347321140702724136) (lf 8120705065) (lf 8120705065)) (node (lf 16846266603) (lf 7748398199865981878284) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 1098999263142936668) (lf 3359023) (lf 3359023))) (node (node (lf 720662262378037388) (lf 6346382602065745772560) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14698537163) (lf 9297996782744185028662) (lf 14698537163) (lf 14698537163)) (node (lf 1990771) (lf 9003001981259928535060) (lf 1990771) (lf 1990771)) (lf 3195235))) (node (node (node (lf 11208351879) (lf 878297595049787416) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 6863008534118911098904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761493) (lf 1004418175557320724) (lf 1761493) (lf 1761493)) (node (lf 9298289549712696230074) (lf 134151828045866) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706439) (lf 878301994438541356) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664260750) (lf 8043645193033766928412) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1990885) (lf 1004423675128807474) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281792) (lf 9002956961756329164850) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12282159239) (lf 927848738507571264) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 7822203208151649861676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139104396091627) (lf 1098955282677628940) (lf 139104396091627) (lf 139104396091627)) (lf 3473723)) (node (node (lf 1564833) (lf 6420241635954756255760) (lf 1564833) (lf 1564833)) (node (lf 15839494284) (lf 9150449853951027707962) (lf 15839494284) (lf 15839494284)) (node (lf 66528306159701) (lf 111061680865316) (lf 66528306159701) (lf 66528306159701)) (lf 3375473))) (node (node (node (lf 756688309946728580) (lf 774708756574732316) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 102816082665643) (lf 7822347312344609701912) (lf 102816082665643) (lf 102816082665643)) (node (lf 12765696388745191374874) (lf 105014367158308) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141304224653533) (lf 11946229810) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5570207763) (lf 1135001675037114412) (lf 5570207763) (lf 5570207763)) (node (lf 133603213598867) (lf 6420241649148895789096) (lf 133603213598867) (lf 133603213598867)) (node (lf 7047258149) (lf 134153237332036) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 115454224416836) (lf 3490065) (lf 3490065))) (node (node (lf 6107144219) (lf 1080977167783411747) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 7822284272944942678060) (lf 1564859) (lf 1564859)) (node (lf 9298240007368016167084) (lf 9932685332) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162439)) (node (node (lf 2214797329) (lf 7600923328666862616592) (lf 2214797329) (lf 2214797329)) (node (lf 62127843434513) (lf 9150566950839874437184) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712114389) (lf 1062939679261229092) (lf 16712114389) (lf 16712114389)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 734172510832263184) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 7600761203478323494936) (lf 1351717) (lf 1351717)) (node (lf 46734814781461) (lf 122606552866852) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 11140562982) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652997286160605194) (lf 1135014318951071772) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 59927477723173) (lf 6420241642551826022428) (lf 59927477723173) (lf 59927477723173)) (node (lf 8389369885) (lf 1004418177033715754) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 14764703814) (lf 2056439) (lf 2056439))) (node (node (lf 10182981046450943836164) (lf 878304194132918326) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855784546461073558) (lf 9297978760649094119464) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66528037642281) (lf 666609715228344332) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 1098993765584617542) (lf 3326245) (lf 3326245))) (node (node (lf 85837127537679366701088780) (lf 1117024662070427760) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940565910645915652) (lf 7822257252446690033710) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 70926084186193) (lf 990873288056537108) (lf 70926084186193) (lf 70926084186193)) (lf 3359067))) (node (node (node (lf 1155205) (lf 963877532305375248) (lf 1155205) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 6715389545532692463640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443416725) (lf 1004392886789505044) (lf 16443416725) (lf 16443416725)) (node (lf 8255266907) (lf 1062940778772856870) (lf 8255266907) (lf 8255266907))) (node (node (lf 6346382602072256233604) (lf 1080956280485314600) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049810471) (lf 7822239228152575868956) (lf 61026049810471) (lf 61026049810471)) (node (lf 193520221159456) (lf 14966997074) (lf 193520221159456) (lf 193520221159456)) (node (lf 8658034801) (lf 14764802140) (lf 8658034801) (lf 8658034801))) (node (node (lf 1677910023) (lf 927843788759089210) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 8043735271623384268840) (lf 1531963) (lf 1531963)) (node (lf 16846250187) (lf 9395732492) (lf 16846250187) (lf 16846250187)) (lf 3506479)) (node (node (lf 990878240020267148) (lf 7822122127965194256400) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14698504331) (lf 9150449851752004452406) (lf 14698504331) (lf 14698504331)) (node (lf 16577896691) (lf 93469494558756) (lf 16577896691) (lf 16577896691)) (lf 3178857))) (node (node (node (lf 11342651527) (lf 878307490654584856) (lf 11342651527) (lf 11342651527)) (node (lf 7046766631) (lf 8855256894083166552088) (lf 7046766631) (lf 7046766631)) (node (lf 16711868569) (lf 1004396186398179364) (lf 16711868569) (lf 16711868569)) (node (lf 68727329235005) (lf 990885382684377130) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 44531361898509) (lf 878307491996762156) (lf 44531361898509) (lf 44531361898509)) (node (lf 11289920813158002606098) (lf 8043708243428550230044) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990887) (lf 14965932092) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 120952453627964) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 981890282822516800) (lf 1253401) (lf 1253401)) (node (lf 33539064438813) (lf 6863008545114027376684) (lf 33539064438813) (lf 33539064438813)) (node (lf 139104127639725) (lf 738671709728833556) (lf 139104127639725) (lf 139104127639725)) (lf 3375425)) (node (node (lf 1564827) (lf 7600833256674315042832) (lf 1564827) (lf 1564827)) (node (lf 61028331806791) (lf 9298113878533520130106) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528306045013) (lf 11006705700) (lf 66528306045013) (lf 66528306045013)) (lf 3539313))) (node (node (node (lf 5033517067) (lf 819744752848519196) (lf 5033517067) (lf 5033517067)) (node (lf 129205167038635) (lf 8043735262827291246616) (lf 129205167038635) (lf 129205167038635)) (node (lf 138003542139083) (lf 12819152934) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975708) (lf 13556596796) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013707411) (lf 837765199141748782) (lf 12013707411) (lf 12013707411)) (node (lf 16443138197) (lf 7600833269868454576168) (lf 16443138197) (lf 16443138197)) (node (lf 7852564549) (lf 134148203790399) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 945866977925742660) (lf 3293461) (lf 3293461))) (node (node (lf 10537361547) (lf 1135020366734786638) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 8855364991469339918380) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449960527) (lf 120956211920916) (lf 7449960527) (lf 7449960527)) (lf 3162443)) (node (node (lf 270353) (lf 9150449830861283524624) (lf 270353) (lf 270353)) (node (lf 50033618231379) (lf 9298276011418640646208) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513108) (lf 7748542328248197529636) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (node (lf 12953329817) (lf 8043735258429244735504) (lf 12953329817) (lf 12953329817)) (node (lf 120410953375891) (lf 9298140911126400680014) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 945846088681275428) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476787339) (lf 878307490923020316) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 9298140881439586730008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9224371956933029609626) (lf 1004413778718703654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 15838576700) (lf 1056887) (lf 1056887))) (node (node (lf 14161240211) (lf 954858789453594670) (lf 14161240211) (lf 14161240211)) (node (lf 134152365310100) (lf 9150359772062875484200) (lf 134152365310100) (lf 134152365310100)) (node (lf 16443547813) (lf 122609640030288) (lf 16443547813) (lf 16443547813)) (node (lf 3522845) (lf 134148203872324) (lf 3522845) (lf 3522845))) (node (node (lf 12550627467) (lf 1080980466318344259) (lf 12550627467) (lf 12550627467)) (node (lf 140750441922720) (lf 9298113870836938735660) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175194343) (lf 8117369114535909539860) (lf 16175194343) (lf 16175194343)) (lf 3440975))) (node (node (node (lf 1597579) (lf 783715955024183312) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 9297861658262689251352) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 64327135043605) (lf 12818939916) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515496) (lf 120957419880486) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 95118293049483) (lf 878301994170105896) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125925) (lf 7822194192156302082076) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832853149) (lf 14966734898) (lf 14832853149) (lf 14832853149)) (node (lf 2023647) (lf 13556842570) (lf 2023647) (lf 2023647))) (node (node (lf 14295408787) (lf 954870335600754742) (lf 14295408787) (lf 14295408787)) (node (lf 4362526761) (lf 7600923341861002149928) (lf 4362526761) (lf 4362526761)) (node (lf 13282196226605860028456) (lf 7748371178268217606156) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326247) (lf 9002956974950468698186) (lf 3326247) (lf 3326247))) (node (node (lf 86322065875085) (lf 6346364587667236257808) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 9150512897748741242926) (lf 1663051) (lf 1663051)) (node (lf 13577380161132188991568) (lf 8117477200926966628372) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3408225))) (node (node (node (lf 11074183301) (lf 1134996725959720976) (lf 11074183301) (lf 11074183301)) (node (lf 127005875314855) (lf 9150359763266782461976) (lf 127005875314855) (lf 127005875314855)) (node (lf 1540295949585891398) (lf 1004400583371014164) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16980599003) (lf 11408998442) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956875) (lf 1116985074618228776) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594819598) (lf 7822257242551085383708) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 876645) (lf 15839256684) (lf 876645) (lf 876645)) (node (lf 1056833) (lf 134156257230956) (lf 1056833) (lf 1056833))) (node (node (lf 5838921751) (lf 981891933633462330) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 8855419032465845207080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68727060930661) (lf 9396092940) (lf 68727060930661) (lf 68727060930661)) (lf 3277107)) (node (node (lf 221207) (lf 6346436645261274316816) (lf 221207) (lf 221207)) (node (lf 15906463885) (lf 9298113876334496874550) (lf 15906463885) (lf 15906463885)) (node (lf 16577880243) (lf 8117333094534983532580) (lf 16577880243) (lf 16577880243)) (lf 3178861))) (node (node (node (lf 11342651525) (lf 981891931351760920) (lf 11342651525) (lf 11342651525)) (node (lf 32438747504683) (lf 9150422813661565763608) (lf 32438747504683) (lf 32438747504683)) (node (lf 136353804877976) (lf 105014366863396) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792889672121417788) (lf 9002956957358282653738) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1225023081257508876) (lf 981879287706239020) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 16308953267) (lf 9150539909450900865052) (lf 16308953267) (lf 16308953267)) (node (lf 1990851) (lf 14965850180) (lf 1990851) (lf 1990851)) (node (lf 3449251) (lf 990902974870536252) (lf 3449251) (lf 3449251))) (node (node (lf 1253527) (lf 1116999922857476160) (lf 1253527) (lf 1253527)) (node (lf 68723839311901) (lf 7084387488397454164012) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980517101) (lf 93468420816916) (lf 16980517101) (lf 16980517101)) (lf 3547567)) (node (node (lf 1826959) (lf 9150359758868735950864) (lf 1826959) (lf 1826959)) (node (lf 130856783569098) (lf 8855365002464456196160) (lf 130856783569098) (lf 130856783569098)) (node (lf 16712114419) (lf 90165322678308) (lf 16712114419) (lf 16712114419)) (lf 3342709)))) (node (node (node (node (lf 286727) (lf 107214597963811) (lf 286727) (lf 286727)) (node (lf 319523) (lf 9298140877041540218896) (lf 319523) (lf 319523)) (node (lf 8929206032956583854226) (lf 8855419056655101018196) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130803) (lf 8707854084876131860516) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624500363) (lf 963877533110681628) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898341) (lf 6862945485923151052828) (lf 33538124898341) (lf 33538124898341)) (node (lf 8389369947) (lf 122606687420454) (lf 8389369947) (lf 8389369947)) (node (lf 974959) (lf 655428) (lf 974959) (lf 974959))) (node (node (lf 15944596496403) (lf 981891932828155950) (lf 15944596496403) (lf 15944596496403)) (node (lf 3691405351) (lf 8855220874082240544808) (lf 3691405351) (lf 3691405351)) (node (lf 7449927751) (lf 1098993765584617535) (lf 7449927751) (lf 7449927751)) (node (lf 3490079) (lf 1098993765584617540) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 981902379597906006) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 9298140892434703007788) (lf 614467) (lf 614467)) (node (lf 16040943791) (lf 945837291111677972) (lf 16040943791) (lf 16040943791)) (lf 3227987))) (node (node (node (lf 1089541) (lf 837759150552727568) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 7084306412609045069848) (lf 11611185285) (lf 11611185285)) (node (lf 16443416787) (lf 105012756250636) (lf 16443416787) (lf 16443416787)) (node (lf 2056315) (lf 91264028999718) (lf 2056315) (lf 2056315))) (node (node (lf 95118293082253) (lf 878307491728326696) (lf 95118293082253) (lf 95118293082253)) (node (lf 129753983303844) (lf 9150359765465805717532) (lf 129753983303844) (lf 129753983303844)) (node (lf 139103053717661) (lf 1826884) (lf 139103053717661) (lf 139103053717661)) (node (lf 1827007) (lf 852048) (lf 1827007) (lf 1827007))) (node (node (lf 14295441557) (lf 1080963977066709046) (lf 14295441557) (lf 14295441557)) (node (lf 8120623145) (lf 8855301938875533361192) (lf 8120623145) (lf 8120623145)) (node (lf 8255266891) (lf 93467883945996) (lf 8255266891) (lf 8255266891)) (node (lf 3326251) (lf 1098999263142838352) (lf 3326251) (lf 3326251))) (node (node (lf 121506840682645) (lf 7822104113566684741648) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175256455500754599946) (lf 7084387493895012302902) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140753663541484) (lf 8117513229723985657876) (lf 140753663541484) (lf 140753663541484)) (lf 3514795))) (node (node (node (lf 1171591) (lf 774708756306296856) (lf 1171591) (lf 1171591)) (node (lf 8486322024707362447522) (lf 7600842268271616311320) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16577650899) (lf 122605479182356) (lf 16577650899) (lf 16577650899)) (node (lf 16846250203) (lf 120957688315946) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745222795) (lf 783720904101576748) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971407) (lf 9297996768450533867548) (lf 131403384971407) (lf 131403384971407)) (node (lf 106994141370981130044981282) (lf 122607492366386) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 1098976173398458418) (lf 17249018097) (lf 17249018097))) (node (node (lf 14429659287) (lf 1135009371618508858) (lf 14429659287) (lf 14429659287)) (node (lf 1126004372998078634) (lf 9298275998224501112872) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13429788193594314407980) (lf 1062926485121630220) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3211577)) (node (node (lf 1319067) (lf 7822176171160722800656) (lf 1319067) (lf 1319067)) (node (lf 15839346828) (lf 7600923351756606799930) (lf 15839346828) (lf 15839346828)) (node (lf 9224480056519836713138) (lf 11006345252) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309933))) (node (node (node (lf 1253521) (lf 1134996726496591896) (lf 1253521) (lf 1253521)) (node (lf 58827831894059) (lf 8855301930079440338968) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033349713947) (lf 122606553006116) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067180253) (lf 11945934898) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1204243) (lf 1080958476085649452) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 9150666010240467468316) (lf 102816619585683) (lf 102816619585683)) (node (lf 7315726437) (lf 122610311200836) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 1098993765584617532) (lf 3326221) (lf 3326221))) (node (node (lf 1319065) (lf 963883583041880142) (lf 1319065) (lf 1319065)) (node (lf 516151) (lf 9150422824656682041388) (lf 516151) (lf 516151)) (node (lf 139104127590573) (lf 97866467393556) (lf 139104127590573) (lf 139104127590573)) (lf 3260741)) (node (node (lf 2214830097) (lf 7084387473004291375120) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998050958) (lf 8855392024062220468288) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028053) (lf 945846087204765732) (lf 139104933028053) (lf 139104933028053)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 119859854393379) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 6715317487938654404632) (lf 1368227) (lf 1368227)) (node (lf 64327672045651) (lf 9298276022413756923988) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 765703200144965670) (lf 16577880279) (lf 16577880279))) (node (node (lf 24740957921293) (lf 1080971123422527516) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723179) (lf 8855193845887406506012) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725718605853) (lf 14966669354) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 15838576708) (lf 2105583) (lf 2105583))) (node (node (lf 46731190509573) (lf 1116999921649516590) (lf 46731190509573) (lf 46731190509573)) (node (lf 100617327796375) (lf 7822239234749645635624) (lf 100617327796375) (lf 100617327796375)) (node (lf 135255904018598) (lf 1099008066416705644) (lf 135255904018598) (lf 135255904018598)) (node (lf 3227941) (lf 115454224498758) (lf 3227941) (lf 3227941))) (node (node (lf 51131384569877) (lf 1080983770423492698) (lf 51131384569877) (lf 51131384569877)) (node (lf 1459221260487139394) (lf 7084369475098456277038) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8855513644349823500462) (lf 909808493555908628) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408215))) (node (node (node (lf 2483200005) (lf 927831143100301328) (lf 2483200005) (lf 2483200005)) (node (lf 30239724216359) (lf 9150341748868272947224) (lf 30239724216359) (lf 30239724216359)) (node (lf 134704470319253) (lf 1062954524816015372) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615675) (lf 1062940778772791334) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246853) (lf 981877088682983464) (lf 10537246853) (lf 10537246853)) (node (lf 129753983254668) (lf 8855220867485170778140) (lf 129753983254668) (lf 129753983254668)) (node (lf 1827031) (lf 1564752) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 14093713490) (lf 8658067569) (lf 8658067569))) (node (node (lf 7822122132367603810436) (lf 1135014320695902262) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120705049) (lf 8043708250025619996712) (lf 8120705049) (lf 8120705049)) (node (lf 15906726091) (lf 8707628891700623392780) (lf 15906726091) (lf 15906726091)) (lf 3408175)) (node (node (lf 8117288054694580748428) (lf 6862891436130552741904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15772278987) (lf 7600923349557583544374) (lf 15772278987) (lf 15772278987)) (node (lf 7852679251) (lf 91270471270436) (lf 7852679251) (lf 7852679251)) (lf 3228003))) (node (node (node (lf 11208417415) (lf 878301993096364056) (lf 11208417415) (lf 11208417415)) (node (lf 1384489) (lf 7084369463003828371480) (lf 1384489) (lf 1384489)) (node (lf 16711868629) (lf 1062972117538930708) (lf 16711868629) (lf 16711868629)) (node (lf 2072701) (lf 801734196187250730) (lf 2072701) (lf 2072701))) (node (node (lf 13892968591) (lf 837764099630121004) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664227982) (lf 8855301932278463594524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1876163) (lf 1062972119552196658) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 9003001997752602951730) (lf 3162371) (lf 3162371))) (node (node (lf 14429642887) (lf 954868685058244672) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 8855220876281263800364) (lf 35738222026797) (lf 35738222026797)) (node (lf 16175177963) (lf 90169885884436) (lf 16175177963) (lf 16175177963)) (lf 3506491)) (node (node (lf 1826977) (lf 6715389541134645952528) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 9298023806540972556346) (lf 1695823) (lf 1695823)) (node (lf 68727329415253) (lf 11006509092) (lf 68727329415253) (lf 68727329415253)) (lf 3457393))) (node (node (node (lf 1138699) (lf 878296495806578716) (lf 1138699) (lf 1138699)) (node (lf 96218878664843) (lf 8855364980474223640600) (lf 96218878664843) (lf 96218878664843)) (node (lf 12765696388745191309338) (lf 1062972118612672548) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139104664527069) (lf 129754318340146) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5570453523) (lf 1135014320024813612) (lf 5570453523) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 6715389554328785485864) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852630117) (lf 134155384815684) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 120952453644356) (lf 3522833) (lf 3522833))) (node (node (lf 6107127827) (lf 1080977171206242382) (lf 6107127827) (lf 6107127827)) (node (lf 1564855) (lf 8855301941074556616748) (lf 1564855) (lf 1564855)) (node (lf 1957999) (lf 111060607123476) (lf 1957999) (lf 1957999)) (lf 3211591)) (node (node (lf 4362346521) (lf 7822284257551779889168) (lf 4362346521) (lf 4362346521)) (node (lf 7583965201) (lf 9298140903429819285568) (lf 7583965201) (lf 7583965201)) (node (lf 16980549861) (lf 1098968476817063972) (lf 16980549861) (lf 16980549861)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 878287698908119056) (lf 1204359) (lf 1204359)) (node (lf 10773096719422698307588) (lf 7822122132363240767512) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 64327135158293) (lf 1004384090159480844) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 11140628518) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887652997285959254020) (lf 774711505823563816) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 6715389547731715719196) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718556701) (lf 1004423674591936554) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 852038) (lf 2056431) (lf 2056431))) (node (node (lf 10182981046451145187332) (lf 864791194952532022) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1107989974220161190) (lf 7084387486198430908456) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 13282196226605860044900) (lf 6272631652368769122316) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 1098999263142838342) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736280084) (lf 1135039060579942512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940565910645915652) (lf 7600923345159537033262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 111225898279995991999184976) (lf 1098959680724041748) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3391835))) (node (node (node (lf 1220741) (lf 981891930814890000) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 6862963498122637312024) (lf 100617059377319) (lf 100617059377319)) (node (lf 1098999269653364884) (lf 1004393986301149204) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8255266875) (lf 8707773021182350671910) (lf 8255266875) (lf 8255266875))) (node (node (lf 1171471) (lf 1080956277062393896) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 8855256896282189807644) (lf 61026049810447) (lf 61026049810447)) (node (lf 193522637176864) (lf 14765514844) (lf 193522637176864) (lf 193522637176864)) (node (lf 1056889) (lf 129757136912476) (lf 1056889) (lf 1056889))) (node (node (lf 3691192343) (lf 927848738104918074) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 8855392010868080934952) (lf 33539064487979) (lf 33539064487979)) (node (lf 16846250155) (lf 9395798028) (lf 16846250155) (lf 16846250155)) (lf 3522863)) (node (node (lf 990879889489035404) (lf 8043483056850111528976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15772246155) (lf 9298023804341949300790) (lf 15772246155) (lf 15772246155)) (node (lf 16846332147) (lf 765702100633337892) (lf 16846332147) (lf 16846332147)) (lf 3211625))) (node (node (node (lf 1253511) (lf 927848735823216664) (lf 1253511) (lf 1253511)) (node (lf 7046766629) (lf 9150404799263056248856) (lf 7046766629) (lf 7046766629)) (node (lf 2040021) (lf 12819136548) (lf 2040021) (lf 2040021)) (node (lf 68726792364093) (lf 1062942977796046890) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1224996691971784716) (lf 927836092177694764) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11289920815357025861650) (lf 8855364982673246896156) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1892547) (lf 122609640030268) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 6979878972) (lf 3285391) (lf 3285391))) (node (node (lf 1677910037) (lf 981891934036115520) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860077) (lf 7084369473998944649260) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906726061) (lf 91269397528596) (lf 15906726061) (lf 15906726061)) (lf 3408193)) (node (node (lf 1826971) (lf 7822194185559232315408) (lf 1826971) (lf 1826971)) (node (lf 61028197556295) (lf 9298140900131284402234) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676557187077582389332) (lf 129753378816036) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3178869))) (node (node (node (lf 9597722763) (lf 878301993364799516) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 8855392002071987912728) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510733373595) (lf 1004400584578973734) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606910172) (lf 655420) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14161191059) (lf 878304193596047406) (lf 14161191059) (lf 14161191059)) (node (lf 16443023509) (lf 7822194198753371848744) (lf 16443023509) (lf 16443023509)) (node (lf 7852564517) (lf 134155384815686) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 990902974870536260) (lf 3326229) (lf 3326229))) (node (node (lf 12550643867) (lf 1135020368882270286) (lf 12550643867) (lf 12550643867)) (node (lf 12953567392) (lf 9298086849239174463532) (lf 12953567392) (lf 12953567392)) (node (lf 7449927759) (lf 9932963860) (lf 7449927759) (lf 7449927759)) (lf 3195211)) (node (node (lf 532513) (lf 9298023783451228373008) (lf 532513) (lf 532513)) (node (lf 102158438020455122562727954) (lf 8043735292514105196622) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 909817291662245924) (lf 2023543) (lf 2023543)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p32664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe061b9838086ff0dcc1bf50058b123d4a244c4b50911121625a8484890712d42414487896a121a7fac50520093f7e1ca8ff4977b08647ef44eb89d62ef2831c2051f853e1e1bb8f86a0c3162c2d8505f807a01d282ec7a90e031fb438042d5849a094c28982d4a0b70b4406980cb00e91c2e38581cca0b31264807505780720e7282ac11d20a73f341ce479b8f5e1e6a828c2750699413e0bf81b4a09b17841ce904b8ee21f92824c0f314e1411e1028384a08b1bf43f250438aaa158427646438436192432182f6a083034c067802c873b0e2c1ce503f8036135c119503d89be0084128503b86ee18540a68320a0731b1c25f50379afa3a0c0c98d44a0671b1c24d8115145e3ecc8164e3ba03e16a26b2c359206510361ca840c9ac335846b284271c75358620f841b1ac140d61b190338936403a818c379019616ca817c21500823fdc2688232a05b07c41ac902b82e6067a814c41f1e11409e35f902507fa1e743cf88010fee1e943cb84bf0386112a383c7670e0d403e0ff900ea04b05e4320902387fa11d2810c649069d407e2c3858509d9295e1bb814d06391fae3f687ea945f07cc24d84be9457295c80f8a2f065628aa80fc33706622c5252bc339065e0cd452b501da03a213419b88aea03b0ce419a885ca0372ca459583fd16594066029803f00e9405e6da8f13083a3cca538c38b0072046c7e6839c881b17342064a5f94e2297a804d009113140567f88ad9159a0d5c55740a782fa029c0da50138d9615a433d4eef98b2344420e8cf69b27364c777841d1dc1404674c8d83083a3aea206c109081923264648967066621b2807c6c7097e40367d58062a01705d41fe8472a013259c1ac894ca00f0e4c2a084ec9fe33fc45bc835916dd401602282ab04652ef626f802104a50d461ba83509637010402980748e5f14b403c84cf04e21eec3ad872e94e329c41998329163529c6598832d1779297e52f8a37064e29c2801c0ff081d400600d802100e93ffe28a8ff69ffb00fc09b8ffb803e01d27fcc4b708cd3fde02982529feb12d425b84088a2b145428986b09fe709d41a742dd84260b727f8c35d06c62f527f7c2a11a413fb61ca80ff08193fa67f48423083a3bb27f4cfe91db93fae32483509fd310640cb8eda837f1b2c0df4fe7872a103277cc8b110be0ccc4aa47d59df23c041ec8f0687070dcc10383828e6b1f5439a4fe581820b1a1a9c37506a53f8e1ba864906a53f860bf81ba9fbf150404782889fbb080c05780ec85af0de416b4fdb86e608141bf4fd99a5e34f414b8d489faf13cc2914fd585a63f4e2c9858f09d90e661c583988e5b0e3c298872d04e53f4601a839e84e7084403e8272873f13e41cf47718f461dc237ec7a30df93f3e19c85e09f9b1dcc37fc75b0dfd3f2e366867e9f930fdc0fe8fc781821bce3d587d90de603927e2c57b06e203041624fc38d9a0e121bec6b906d607fc1b2837c9f831b0c1fb84c09f7f08241c24f6b871613e41cd479589ee3daa3c3cf6d0e251d067d886c90d611ba63f787408dcf1e543cc86e90dce1e943c384c1038a0f927dec10908210bce016814b05e60c827ddc2a51f7301141194fb790021cd27dac4c1033a3ece3d387038fee1c0a7d8c6450c8613b2119c2150465094610b8250870f0dcc36883869f5f191c254867e87df12e406b83ee8803192c20084849f5b13047d5c7630f5b1ebc3d64fa980863dbc0164fa78c8205e41a341bf8b0a1ac20dec1bd039e06fa7cbc4cf1f2e15427d2c42701e604727d1c4f504490e96288804d07493e862c585ae9f3f1f2c38b4f9d8cb215427cdc6d90ed13e662678f978f8e1fbc3d94f958b363e4e295854c9f2314b414c854c9f1f02f40d381ad03d13e361cd85511f171db43e5c7e90f953e2632d85e28dbf1b7c3f185e29f0f187c0ac83208efb1df43f787689f0b13f401c8427073d3e0e20f80f502393e060f981cd097e1c2440087a49eff1c6437dc7d30df53df62c485ae9ef7074c0e882d70d4a0c8a7bcc53909da009c14445b38b160b5a2a9c6470909153e04180bc898f154c263854e8b5b16b434b85b29eef14ac2a84f758bc2132c2914f738ca20d3a7b7c0fb01f207a27b1c7410fde1f7a38fcf6f0e3d371e1bc82d48e4f12e41f7c59507dd1a0e14b8dc68d031a043498682801300240018f6287d712e41f546e58dca1c9a3c1c7250ef71e8c3bd47298f061ca23eac8010fa91dd63f7877c8db31b643ba4f718eea3dbe3f787bc9edb1fbc39447778eee1dfa7b5c65b0aa13da60a781e88f231b7c3c84f67801200047b2c50b07451efe29186db8db61efa3a3c6df0e8d1dde36d87769ec714ac1d8472d87621b8c3964f618aa21df43c1c7ef0f8d1c863f8872085a30de416846e38dc61e0a7afc7ef0e3d1d163a2872b8fd21caa7aec50d0a453d6e3d58f598fb21bca0abc15302ae00b20a5c15502a200b20a4c14b029200b21c2c37307093d5e323818109093d5606080e49ea712d41da83ea9ea31d4440087f280c70dac1be405980b2018c0164f4f9a5e0a7c7294f4d9a42377c7a5c2991b793d260e881d903753d1e34c869707260fba7a2c69b0d3206a40d781e89e87085c01084df04a93d060e981db0375088e10682229e7f1a6c349817f06a13cf6743859b1d093cee02a805703d13ce615082971a5d3cde14b829d1b79) (ReplayFast.packedGroup 6 0x1e9a89fc3fd08e144f603181a10e0a1d8a89dc0c301c54436875839ca21715e406190649f433ac414e8dd68e8f1b2c2b48fa08dbb443413a8385039e074c885413d8da63efa09dc13d02760b743a386dca20b05cc882513982f605f40165137830607a2882c361220944d61048fc28e1b3d64386513382fe3f8a892c57b01821e943d58fb71eb21f5c7e2912501c544c634a869d0cfd44be7e38fc0a25b099c72346178c2e1ac21f1c58307c5171e2e386b0a2570814894c6d30709449e2c182c4a24b0a642d151238a46448636d8714a23f1a5c16b511d8ca20d4a88dc2650a8a0aca88cc6d70e26089a88bc17306b2068288ac3670d76018a138c36104e1444e06080e2a223127435c84c0a21f1b341c1510d84ea1a4c34b835303b64352885d0d522131a7c1a9510782e6441631b8348a20714e41424f69896e3da2880c6bb21f943fe36985b0a1fb018c33387e30ebd427e365909ea00b099c1a44403a00a0ed406a80d10906100c01650fb830242ea87cd0950b4541de36190771f811f2636d87c8a1ef0e9c1f150f585a20b5c2c78288a1e7375c878c50121df00ec876c397044a43ae38e8772a1d33d6c26150e79f6e1bc2872c14b0645438e06283e4a1c3127486e50df8ca6122286ec1f307ee025c7e090a30f5607247ac80e28b03159427642718c6e05cc1b6849d0d7207cc3d287a70ea21c0c3f18349068e067c0d086670cca3dec03c852d0b7203cc2a687c71eda1ba43d9827105ba182c2c087b6a1b70fdc7d650d9829a0c8284dc579213542a603190a901c50bd6326818305ea0d5286bc0cb21ab09d46e3470b8e061c2a869c56b0b59434638387fca19f05e43208348a19b099415850cb829a0c8a864c05304a1431e026851107363e6c1d150c5a0ee1302861d0a900c543060c08486a17f05d424b90bd8c6a11da85dc3b5090d428e0f990a2a15702c410190aaa1730ee404850b7876a0fba85ac0b101d942ce1da90b18316194c2434689822a067a2d3c0b301d916862d386890b4142be0f890ad8d8a018a855c0cd01d942a637a8762a14f032c6e350a58d8e018a851cfc121433ecc0d0509f8ace3df284ec0cb210d3eb63638fad00c5426e06183e2a1330334802509782e606823eec7650fb942563ed84c2a12705d4848c6352045423e2bc85a4a11b13043edc7ad0fb5422e3c286f0a113032c13a90878b16371a842c5951b8d420e2c182c68def039437b85a4a1031e443b7507f8c6a11d283ec799089541ee3f187fea0f312fc83bc66720eb1f8c3d350738de63f02838c39b20df1dc4387506d8f6e1e92835c6e10f4941a6027805103d10046008870ea0cf07343dd506581c6168c37bc6f70fb941462c483eca04f00f405e901d803a01d27ffc4fd20993fce06180e49fdf16242d84fe58d723f5624e84be9f6b106c6b94fa582823e027d1c56b1f413e7601c904c9f1f162c1694f8d8eb21ec27bdc66509ee199a7bcc0431f1d1cbe108872e85e70ddc1794f6587163e3216ac21705a9297e302902694570de47ea48c9842e3ffa404c1f31f69201e35f84be900b08647bc480389ee3e72400c37520a106fe32281be8e5b01f439647f7a03a23223fac29d1fdd1fc61b88fe48fdf0de47f947ed9456297a1cfc38b073d1fa636985ae8fb307547bd47af871a3d923d1c20d1f451e8601c8fa4843f083410f42c586e20b12138c21104e11d9e0fd8f54847b083c11e423b841e08ea163c371058d0b061b882c087630e3c1d842c986e20b22161c371058508961068224844308341104227841a089a170c21305c10b7e10982de87370e2c1cd439787160e5a1d1c38d07451c263b387088ecb1d9c3b247598ece1d6239fc7670e7d1bde3b386f6839b1ebc0e647058f5e1c123c4c7af0f111d6e3d787a08deb1ebc37a471d8eb61c72377c75b0ddd1d2e3ad874a80231e8c00846ed8f461bb23ebc7d90fad1cee3ec873a8e671f6439947938fda1e4a3ccc7ed0f311f8e3fb87f48f3f1fdc3cf47538fee1d4a3dbc8010f6d1b8640086e08f3b20043ce478590021e123a8c8010ea11f4e3e987e28f031fa43c046eb8fd21baa3c5c7f10f151d3e3f8874e8f671fbc3d946d78fde1b5a3c6c7ef0f191a4640486908fff200c34847bb900e1a423dcc8050d211ede3ff8690899f1edc26747b58f6a133a3d9c7b3099d1c463dd84ce8e1f1ee426741cd8e1e0732386c70d03991c2638881cc8dc31c240e640118dc2004236ec6dd00211b5e36b8010868f0db41a3434986da0d221d7c38f075d0ece1c783b2875b0e3c1d643ff87220ffa81cc1ff207140be130902ea0430dd48104553896a154a58dc26116353fde10b8ff6a00f08648034feb86ea3faa801c39520053f060fe8fc084e714c41394fbd8b9a3ef27c2c38b1f093e9e1b68fa6874b0e341d24401896a10022d9c3790b653dce1ba8f729eaf12a47ab42d386f20b4a16cc37905b10a0e10c8282850f0864143428584320a12240c4b509010f061c983c087d312e41f443e789720f9a1f6c4b907d90c7e1bb831e86470ddc191432586ee0c92204c39508110d561ba8354869f0dd41a7434d86ea0d32129c21704a5093e10b824e84ab085c12a428984320a22208c3950821102e1ca840a849b085c1264453896e114a18ec37706390c861bb832085ef086c17b428b84320a2a207c395081d)) (q (ReplayFast.packedGroup 6 0x2ba4571c48f15c54996329818b06a5498e1b3836114c543f635d863521f946de10b821504c528868db8a20a4c30e5c8a8d1510a41497e7cc92149f07064c7c1525d8c8e1202890c4ef1ece4484111525b82ba119a92cc1810911495e03d852b0761495634e869524a717dc33d51b98c3e46e27b0c07b0a563d841d8525184f6061c1a6524f85ba1ba4389521d80460a2a89ec1f1227930be07b8c2ea42f140401d8226a41b140461bc03b242d30be2dd83fe972f2e5c6544c25a43a1eea5cbcc5f241a30bc01d8501172e0a34147829d184a3f3c61b520d98be32b401d8501241a1c6c3b8924d8a0200ec1cd520d844e0a34147920d19294926296855097bf2f7c2488acea40716ec901504585be1d2c3884b7186ce2dc27f8c545055d3e262698cf589c217f2633c46b07fd1b9637287729007087462f8cf518ce0be4401920f195a310c65d8ca91f1249243f24cf585f6332a633c2fb199632b46338cc699e30a949064c679006319c6134c758c5a189480a4c67a41e0be465482ab0ba20dd434d86a906e6310c65d8039084e16dc07a862d198618947f885e1208a0472401c80309fa32b2401c21d1006332c27982fb18e9200e63382fb19e9087610e8cf11006330a925c03b240149263b88f849f13107c2db8f8894970cac19b8a4aa48f096463e5235883617828ffc6250bc1200e656803b18fa096c8ff47c58a5a200a110c7c50e3a08827b3c50b0b36148263ed23518fa32b48f782571ece330c27a91fea46b3d9c01d8cac9ecf48d463e477787b200243bb8f66a48b14843e4854ca4871ddc1d85235a46a317a920c5c11fcd48fe19489d6a47b0dd41bc923b856e0ab429c828aa3fb47f411152398ef61c3a91bc331066e2d7a90dc37506ee0de4142921b050548d613091ee99e333c427a84f318cd33c6678850118e948ce185830306ea0ddc918c0fd05ed48be1938bc4a45b140c33b85fca45711e42045049884e4122914c03b044a1c54913c6db23e548962a0808f0515488e8908520a44314b43d947a389ea097c3d1521f8a620ec2891c4f50f47448c3d1521d818a07324d4c9a9065626aa7bfc0f31efd486e26d801d04a94866280803b172d485e8868226a42b166c2a6521380fa14c41d94b97a3fa089a376c71b0dda027a526cb9706622932908c5c10bf9483e1ba8377219b04242e682f68e2f024c866409b843e1c5c04d4bbb97f20cc45dd520d86ea0de48fc520b96f20ca45b24fcf86ea0de488147df8b7203cc90582dd0e921ba437e87df1f9e046a905c32d065e482608d90450bc1481e19f8bb5164a0c9c5eb520580f2027a901c33f05bd1c5e3758716a40347f411251ff8f4647f638d91fb8ee20e6a8fcc083050547de0ca811c9eff046c7bf87a2a3eb00dc08d8f7f044947ce2858fd68e33089c2f087d30e3147c62e09002a3df0ddc1bc91ed80a609328f5c57b0b4547a61b686370f6d42a60fd90a8a1d700ec1cb90eb0445479e10c821705a547963698382a3c71b3c2d545c78b96171a8f0c6370ccd4596016904122c909e66e382d704f2090c27651df83a60faa37cc6f9023547762a283ce87c703141f151db8d2a1a942d551d9811201fc1e751d78162080c0dd51d5840e0dfa8e9c18b0ca612128c0c6b92301032606380c9005947460b98637068d473e35c848f098144ee0fe83f3227547361048386a20f0da41339106a39712740d051c98282181422551c79bbe097c76151c584120dfa8e1c14b005a0b9419051c185d20d427d4c08304323ea28dfc1f302ea1244850d0a1097d46f66a3829f1bb946ee8dd8b8f09222ac28ddc48f093a2aaa847c51d211d46e60ac8452a36f123c51351b58c6a43128d9c17b0369040e083810303d146c609981b4a35f0dd40bf81e8a35b035482851ab82fe0d4a604cc0307e6282a508c6c30a9218d424786669407280c50883f31811280e1fb83f1140546a62ca80d707d9454e8a98b90a34f0a4462f50b982fa034485c51a5816e04c40de51a39b9e34f41488e46a19f0d5c13390cea3431a5c33e519f86ae44b28cec349233a018a852c1ff04ce0d5c3208179214a0d248cec7530ebd466e0418730a2a70fdc4f34733a2a60e6a398c539050d0a8e2bd835704ce0a8c39887331f6e1d8416281c5215946660ff90a4a32f12c433f519584520ada8c9c17f1fd544be0fe83f7093244ba8c8c0c303de0fcc8c7d111231b3d6c071510b8d8607f4885470d8e1a038a874c1fd21d203928c5c03d017941ae0a0906b098545e62ca9178a3130b440f08324a30f18d4333516da2da067a7f0c0bb1fc104960bd8125036d461624c81f92301460e3f18736a30312fc83a8664a2ff104421f50c58d7243128bed04105ad45ee1ca8393090545e606b82d6a2ef05fc0dc517587de2ef48425173877a0624243508ba11603928b8c48703b60faa8b7c3850d2a1a5c8ae50d1a1a206828b6c7050ead45ae279839aa2d3010c2a75167808602f28b2c2771b8d458e1b687510dc20d1c09c82db064145860ba8474a2bf076c243515b847e0b4c16886a522b5457611f82d722b70784191508581ae42128acc6ef0ee5455e3b9839aa2ab14348a9c52322a31b6c3b5514f807e41a4016514da0d201d28a5d075097d45261da83cca28f0d8c89e50bb8c8e42ea7d6c1ff1f5945162698286a28704540ce51418f3e) (ReplayFast.packedGroup 6 0x12e41e38ce919ce0f246778ceb08d60f6459b8073087a3fe261fc711198a13d49254c19886e49ca388c25f1989133e25a84b9010a0f02003ccc5000e306462e92a7099e1bac62a8c4d09e60f2462b83c518a214ac1c8850705f6312c62382130b7603dc8228711067e1d2c62082dd1f760c3c1308c3e899f317462c8c5d18ea331427892a71832001c3558699078a0f246288c4d18ae16a4629838f0a56166c62787b5099e4a6a627c4b912ea0f6462744cf899e1c3c3e587710a96176c1cb4c75896e12d42db85b918aa49ac6234c5d9832001c1e482ff1832001c0d986a10d3212d421d92bc9833177c614479182da1e4260bc21109de4882003c6a10d32001c33f8c45000e305c17f8c191a2e345432f8ce49833306432c865d19c53066689865b19c1305e6228699198a1a9c25a82ff0c5a33046668625183612342488c1702662bca3cacc1915e1001e2ef8007183e0aac3ca8c5d18b23314350869903ae077c35381b918960d4c1c28c7498bb177c60f83c718a21e54620853104220e3c66292a705f6311c625833f185e315440284f3189930be2179270900b03dc2dd90448f2b0aac28286a103be14e4041828906a20bec04187310a721a8434c867d20c215d2003c5050d561a8434c80070a720a9c17f867d0b6215d2003cc2f198a0e2c2798c290f2a0f1c7fa8007000a0bfc17c88051a06327c67d8ce11a2a335429885b9067e4112402c4f318ba4a4c9588415072e1da43c6880498bb095c66684f308420e5c3b7876b0fa61b6c7ba4c2f83be1a841a98cc50d321a9c64d8cef19b60bfc17c8cf70c5a19f4668865d067e18945f14795998a45ac61487690ed60f1c7fa878d0db60bfc17c82570f2a33ec9548d148f2b1e5494988058c4a34146888cd908d61054617479589e63f5c8f984cb19fe108482645df8f2a177c40284b5097214dc1e0807707864a146628caf22d61dcc37792c3013e32ac0cc8cc08bbf177c62246eb886649c22efd2b7192e1e542ef8cc5250a3174296829909de31a401a839b0eda1f2c90a8c6e8bbf33143ca92b70bbe1baa3e8c7070d21177e95692850bbe326468587d11939342e94285b705fe1f446514c99a55a4a7467645dfa55a13bc94285df19364a946768211053214b41c8925f19d5177e94287d10bbe189468547d1806a13bc21d839b0a5a0a6403c80352569177e2778d0b255a32741c5841b1fa21dbc3e985df0cb63262375ccc509de4a147b286eb193e326c1c59293193a10547e8876f0fa648142db87d0a40b4a14685c2ff19451f4632c85de8f8b1ef429146eb995e331494987c50fa213bc95f86eb05fe34442dd82f919b11f463e88cc48dd700d41c5852d0532084426787b31f2e1bac3b49205093e3f423e2c52d042213bc95d838b0f8a33ec685841b0b6e41bc7e852bb8a5a0a6410884ef19da4a9495d8cee9ecb3314277928525260bfc7b28c9b19da4a946778cf704220a6429692bb872219642db8f969ecb4a147b2862519453d9695d92bf0a5a0a6401a84ef1eca0e6c3b986ef093a481295dc299006a4a4c3e28d0b0b6e4aea3e2c38b08421f147c58fd0a57f0bfc68a52bb8a5a0844277838b07361da43b687b30f9614642a652b7992e331462b8c77256e13c495d52b7a56e00d467952b7998a325c62b8c7719e64a4c68682ff1a2e16dc20d862520994a762dd85b719a20bf467b4c198922306264bc795250a4a741488c96a53b00cc66284f5253a1dcc1cd8caea53b331438e929c8f2b1e540198cc509ea32bc1cd87730e3a32ac14d929c8f2b1e54402c035195d1e563ca8cc9256e17449458c45255a4afc630828d0d42077c35380470a0a08cc17c83510b9e2014961ccab052a325a402c6ab03ce14e4142880504860b5a95fd28b188a4adc65792ad198a13c495f52c187b24a5295fccb5197a318403d841b073a1da43b9876f0dd21bbc3e9809f195616dc17c8ca70bc603dc1b082dea56f4adc62252bb85fe345a3cacc450f2a4ade63082ff19991f4628582ff19fd1e5694592b7257632d42e8852b257e1bbc3e8879519554afe03d86990a8a1a8425a809f031e4af633d84b2a56b12d43b9876d0dde4ad295dc2a119554ae694d876aa56f4a2c21d8c44a56b1f2c04f8551031e4ace32b84b2844713d411152b18c4a3442957c53905114ab621a9272a557142c63552a98c4a3f5a953c50b189d43a61f980c321d14a962858ce699f7142c67d52a3806a027c8abc6ef22ad4a8629c8574a1f31b0c87c529f8fb6168a94ec4f50066089a94dc6db0a3d4a6623587690f1a30bc94bc2fd18c549b61cc926d0ee51ee631387eb0f714a5602685110745495e25881b88f031e0492b5293886249ca948c5b90bc51e4621d8ff88f1f14ac3c787910f021dbc1d98003073d4a3e27c8396a51b1da41cb46df8dbe1dba222c44502354a2e04983cc8f8b0a643e25289896a2ba42488c10a50f13e47b25285896a12e437dc08f0a820f02222c6fb0ede0e62221c44508860f841ef9066a507007405e5281896e12d4935527f86420c8c1738a87848e13b2510ca21092212745435127818a449a93ed277098149ee2b385aaa4f31b0c1fb8fc124ef1f6c2d25275a3f61f0a939c4b7096a49ba61ac41b186949c62e08fdea4df03fc205526d8dfe0472935c3951f7949a62ba8537079919a635c8668a4cf))) (q (q (ReplayFast.packedGroup 6 0x444264ec4a52175326e25390fa99330aa48cd4c5d821a317221bc43723e1325e25a8f56991f003c6474c93839e076c0764c919922324c4a783591135324e1ad83671101324649c896906c2221261bc501084630da646c4fd0739322e87a82829913123481c4c87877203441f44c4d89e600ec6264c85893a41da641c08300fe371a640c181090931fe0ec81d1036d31ee122832290cb124425f486390c62194276458d8b1a13b263ac0c107ee46347e04c7383e61b1c8a34c6f8a921adc2d143e581860fd42bc83e498cf170c2fe4c6581060a2262dc6970d3e19e262cc6d10705314e32482e306a2076418e45a7819a082610485a698a305d461c4c4fa04a450425e4c4b83e6067a620c1fd07e6473a61cc1f3034130d60f89116986330d46184c339a0a4a146514c2f8b720b72616c0f518cd30ae07a80f319a5308e25b84b50b82104260bc4390965047608e8cae8d5f0a7c89044cf966a0fc459f411d89e6133c3578c1704be04746328c210bbe00c40c9871501ea415208ec4f3000e1c5401c80f5073a1da43b986e90dfe308c17d8ccf023a30aa60bcc2f001e085c35581e303be1a9c60b80070a0e043462c4c178d5e133c6588c2d09e61c5401c80f5073a1dcc37f871d044a305a616c5df0e2230846168c3900760a748908c32984703d42dd8a71065a0b7260bcc2118ca04760c9811c899f133c357cc2f1979133e60b84cf196213cc611825718821c5401c80f5073a1dcc37f871d023a089463b83c90d5d310627984b7188a1c4421e8c772452188461fc16d08cd308e60b84cf196213cc34c84b703ae12d46118c450e2210f417e8c77070a335c01d825f203616ec07b822524520cac9274c23899e13cc38a803901ea0e743b986ff023a33241e48cc1032e32aa60bc4cf09e6001c2838715007203d41ce87690dd20bec60b8ff51f76335c67192031941305e130800e8f1b1afc8df46af98e6065c63244cf801e133c12b825f0d5d1d2660083f314111abe35781e703c61a9c630850700a60bec7dd8c4a899f32c427984cf000e1c5401c839d0ed61b6c7b38cb8899f32c426784f321de13cc1cb876b0db63d9c63744cf9962104c38a8415188a133c25a803b18e61e440d98c3e899f1054279838d1832133c3c687490f66083410992968e93105427985bb05fa318c3a48cd48f1b1da41cd44cf89e614a429584cf18da340c3a4d229075b18843c8400f99620e3460c800f0bbe001c6228c2318b64a4c10684f519160eb43a4825f05fa31fc2dd8c8318821c441128c910e26313c3d947499926106c64143ad801e001c62d84f504be320c62090ec801f1d24649800f0e2a320c62084f3073a1dcc37f8c75096a29c408e815d031e0eb47fc8c3f19191d26007871519063104279839d0ede1f4c6298c8b18ea16dc53885e102ba3142007c00f19221c546418c4109e60e741d68c8d18a6322c21c8c930ee61bfc1e48c231f063202007cc5319161c546588c83188213cc1ce8769075a323421c8c930b6e1e3464386d9071a306429587b3001e1d243d7478d99620e3460c9285078631ec60b8c90875b1c546588c83188213cc1ce87690f1a1dd46298c8b18ea3214643846b07fe13343a483ac990b1c546418c4109e60e743b986ff190a1db43e583c7099e322464885290b36152c32f8c80990b31d48fb8c2298a7320c25b8c750e2a13cc6208c5324e23f7c64985b5209a29c4310925a98a70e743b787d30ee61bfc25b84b5072a3ef463f842d085e323464985b918a531d625b84b501ea03cc645926b18fd310601c803b000e316a3a4c3d919111c56620803709ea1c5412f92008e2b104c3a49271188200dc27a8c1903c61a9c6418ced083233bc12f82250e2a1b6c64b8621190a0c842908ceb0b86166c63a4c978e2a1b6c27a8c190a4532160298c19096e119c039852119d6094c2cd84dd18eb48b46794749995e310401b84f50826043465884b7096a109c7778c93072a3ef42058fdf19b203bc00f84dd0b6a1d2416e830d04a6095c914862100e6119a3a4d1fb0e91310663a8c85188231a42138c789883104c0f184b70d4e12d464b8c83188233b264bc413021a078c25b86a7096a109c7778c9318830e547de8fdf064213746204c8598ea104c08686ab03c6077c353927118e2322c10a850718b131d6086841d083e31a46418cf70a0e08541fd86ab03c6077c3538c598082014c13082fb04660c8408584eb22ca093262bc0230781314e3d0849d0bc531463108ff8989f14a429584cf190d312e19082d4988f00dc08d4c3f8be212ca60ccc192502142c26284cb19f230fc9538c471896313c67f8625209a4a92627cc192502142c67c8c3f254e312c62384c5254a443462384c505f64aac626c25f0449312e20e92a4988f00e49524c198a1a142c28481e30d4e0c8461f92a7190a306401b8c46983314342858c8503c61a9c19085091832311e9558c4184c23fda60cc25f183130fe0868c5d2556097c60c803b2549306626282250e361dc495284c507351c4662280070bbe331460c871118e230841e383c918da31a463984f3082a4a641cb4bff81060a1a388cc450bbe1c4461f8c2918320f1c1e48ce919da33bc2358bff078e33a467583d919cd2ffe25a84b90bea17c459bcbff0932301a388cc45183230fc6768c3f0e2231142ef8c29096a) (ReplayFast.packedGroup 6 0xe42138ffea63b173498e409b80f20a4404d53539bae0a7c6a14e539ca64d4a79bce4905263742729cf371ca60a3c6ef53559c8e0a647434f39852a3ce472953539c8e3a1c1498dcea417482c52053118d3e1a5c33f50f582e644f272fc331176d37ae90590f5148d285e50b93109a9f353c72f82911bd54cee99d8aad06ae2b2a50bc337142d4b96133912695e74b9457953519b5e106c6ce534f82ea124462553139a8e18946a552e5a6260cdc972534d8d8a168a9a5c67d269310ec1854fb59f6a35ea3edc7db0b414d1e07e8136a68b00cc891534383fe4d0636384c31f56466299fc6970d4a4cf62f8862ca6770d8c1ac8b6ca6732f242e740ad814a02b293fd2c524fd2a1e9628159231a4a9c54352d5a0424b547f55337890e104299ac0b3079d4c46560832914493e3607f85ce9767327c7c6910494cf299c1948bb295e74c444364acd95e60d6c1b38acc95e72bcc1ac8be2a6674c8c4ff53318bb612648c0532f8ad60ac2996c219042a0ab2995c1751f054ca6026823ca64f458c3d25325826606f2963c133258d1a2624f86889fab1ad47ea5323a64626e41b089ee9ea33d44882532386b60d9c4db4a4f866e293a990c1ff09854c7e2b784eca6071f8c33048058d3e4c0c2b48805203d4c76084840ea63704a418552f58d3e1a948c2c2e325ea0d424d9c501230926a64d989a9066e0cc44f549b393fa26cc19489eca6330e140e88322a62f048c0da4a1794360cac50b531594c60cac52a5313a5ca0cac42b531192ce0ca4499530f8452098a8a5c49d229549461719250a61b17a41738302a61709841914bc981fe04da537c0cd07d1297652e832b14dd2eee5e48bbaa61307fc0f981f914354c1e63d91c2a60b2fec56b836117a54c0e2f4901285e731ec17942b18432085415852fd8d5a1a7c355869725f94c06040807f03d14bfe29d8286a5fb145412a507d8f520fec83e52fb840204a40dc806700ba05ec0be802d042a086c18052f9828e4bb297bc2e31fd64bd60ec8320a5e7008c09b41b78162080c64981b6a5e3076c1aa52d383a24b4a681c63706be340a7a8cf5123c14bbe09c8324a1c3438443252ed892205d47c052eb872a474c4cd4d55893a355468552e98a760a1283dc63520f5153e022854ea5cf1a7c34b867b079219f2849c2eb21254b9642e833112414b8e41683311035462610c821704364622970c1592372163c2c986a5072a4aac7e9821706494b3e34f8697259d4b7e0fe83f309854b3e24592cea5bb13742708596a5b70e548dc88e498b712c462d52d9808208ca62dc56718b54b5e190831f02aa09427ddc34f1f760d4296ac187050d049605884ad01da324c09281b7007e0322969c1e101d94b460c08400a59f159c33c51978d3e1a5c8cb52cd8a6615d2965c17f25930b8c1a852c7895a06f2962c21704360c7a961c53b17fd4afe34f86970cf54af68f4863706c21fcc332458d8b22163295dc2eb06a14ade55683671725417624d8115097a41740b052b1847e4ac295ac043026d4ac6173831ea46f1a5c35285e70c59482e91b920aa557086c1ca85cd09d945be8b7823f0fb1213e427885109d923c647888f309d94a9e1738320a54b0b9c86c529d8432085c83b529b8bf219f294cc181036d4a5e1ad86370bb61992949c0d903d14a160438286a297452c8f0528387fa3cb20d1c1150345497e25490c0a4a71afc261524f8ac616b2914c2e31f0d19a60f686b5093a452c3345221828e112a90ac3f707e227726aacfb3097d354e6a986251aa9481634b86a50c5942d610190b4a4071ae424c84bea4030ff42254bc9866e0ca45e451ff847e098a8fec2e31fd547ee0ec8324a12f07cc1ae9096a3ef181422651f18d86130a8e8c6c30975472e2859122a37b3dbc0ad40ad815a052a2cfc6c30b3e130a8dac10503d12d4e5a983371475466e0c58183081d46360ac8322a30b00ec8fe50d18252459a0d2c17521a2461a0d1c1a3038206923e8c7d11a15459624484b2a2a312b41e95147965e0cac58c512193a20fc44e65117867229ba88aca35165e0ca458c511180a2114a886c4a50cf12f9e1f98be6a217181c09f9066a1f71afc0fc84c28ef7004c94146e58dca33ea1d2c7250ef60e925c2cb85066e2dd287ac32b147943b634b86a50be618b2875c52d250d1cce2868732a1c3190483650db804602f2050c23f0645027611f90ca80070284001809ca0df41bc7c250bb87e62df2849c17f06a141de06582d08b3f1eac3eb859ea0d7080c0da50578072109c2dc8ffea09b2d341b28b2ea03700d4805d15107353fe6599836915213f7e29592869fa303cc6174fbd96122a2c1b38afa9f77022c14348058d3e1a5c929439187222012399c4f30e653e568f3916484f33f4c13c4f8383f241aa397c2990e5d0bce27382f29eff13c48ff4c4f891a313a357c0330d5d3dde27990ee9eeb00d41cd4f67891e46d27b2c50121d53d5e01b8f7e9ddf13cc9144d15a37a3b0a689c3f52215342e0f991ca9a071ae48c248c9a3de2322432c1f310c931d60fe8c7498a312446284225806e0892616c419185933ee279905699e700d41ce4cef89de3d9a674c4f91eed33962778f9499c707ec8894ce186d2438266dc1fd21b5335624a909299a712548054c7b82aa31ea667c363215d328e1b091d0994307c488a4c9f83e6)) (q (ReplayFast.packedGroup 6 0x1e9c3f1941514ca0d845d991e104ca3fc2a0ad1c5135e1b747e48a508fb70fdc3ed8fc0a307152431b82670cc6460c7e2541389621a0293bc57b0d864ed41fb9276a24b1b0c9da83f7224911ee23d8408a8234c748dc53e181ee4f82a07c6a51a520c8a8dec69d06a145668de81e88133456404c520b879a4ebc1ea515786622ee42ed8bbe886f4c7421b83029bd737ac9054003806a455c0015117866a445a5fcca8906662fe216cc21905b146d61bb8151236a4d7630a8320a49b0b9418e504ba27206d204fc0310326027a6f5c37b1bd506560ca8d1b032e34f276ac39720963dfa16ec50d061e097429187bd1ebe1ba411e800d05b9362615393888023083c008477d8efa4932679c41b19e6412c9ae4d859daa362420d8d849dab109c20e8ed4a81b12740f99180a817123464491412049458624990248f3f12548b0468783a20e12342c6870d0a0ff422584750f2f1e7c3cb5317a03e16c2850c1f321413f7698b8fdca7f306249fc53e7807a4f9aa04c76500c5501e17d8350a80b1b3c36585fca8070ed48af5171876a45c29ffc18b21be10349ff540183164ffe32983509937194c64d53fda3724c747c353fb89b213a42fe53eb8726140c9f553f9830a00b29fbc3bb094a156c1e553f587ce0fa435281e108a5457e1f383e90d3e457a86fc18b21bd193e25284808c97192c32784eca7e716241f553f1819a0fb29f7c019005204da979c01525e54fb602280bca7d714dc276477f8f161dfa9f4c01f026d4f9e042802ca7cb01fc04283eaa7c7097c11240ff81fe00b29f0c5bb05b94e562589394a7bf12741b38cdaa7bb1b0c26053dba5d248941f553d986ee185435845818ab216029ebc58b02313cee79d8254a7a74f4c169471989fe1c628b6c17322da44129eac5c90b8a1ac26f7c4171bdd381620d8e04a7a7033c14453d18b7e16f435853cf83de0da404b81a0a79b18d42498660a79707ec9e4c36500c54f1e091813120814f160fd835700c54f0e1a8810b0ca619342045083818a420a9e0c367269d4efe308860f09d94ef6114830aa63f157498f53bb8da2411a821c6cf2086183c2f2862ca77315e41fa85a2a76f08fc8ad82a704c51bde0fd80c30d8a15e41fa86f6a3ef05048fb53b58d864ec29d9c6bd07ee4ec43d487ab0fd61f5c313868f0b494ec60fe83f709854046808825f04ba36da9d7c53707814eb68f3802d2082014c16b53ab866a304a16cc21705b14ea61c983d2a74f07ec03150c383f6430c06f4cf58a0633d42ba53a58726138c26b857507954e8e2e08408a7433a3c75684231af14e7e2bd87b6a73b430c0735387a70e3a4c76084271af94e6e2118e90a733134426d85749d6f3adc74a841d1afd4e5e7498eb5083a35f29cac5730d014e4e0f78369012e069298bc1d303b602bc8359317026203229c8c5350ae94e3e34f86930b55467634983808ea702ec0de47379e7a39fa0e0c10d2059047e1ab82670d8a15ec08f82c5038a07248ce411f8e6e3edc3a9875d06920704856411d823a331208cc6cf0b61001608f8005023149f636181f324f94e361ad8a8e832b06540cc8d70a717023c91291c100592b465688bcf06c22faa9bbca9116660d8458f4af186b62bc29b0c2cd1a512b5624d848d15a92bae24d848d15d54d2e1488e50a67f13cc7ba4a5f891a297a709c5011c254b863668380a54f186495352b18c324ac2871c58321c54a9630c92a4a1271934849525f8c8e497a8c6c61f231941161099044827704fc09d4403a2f6100a808ce2904b237727bbd2d3064534c61c9933489533e2c1cb40ada67e01bc89a80710d4a12a43f687f7258a02b419144a980b601bc0388d310d3e1a5c33d8573267e12a4038933f0bf2016c03791350d4a34c4233918d0fd912a697380711e9e019403792d309521a7c34b934a89531a7c34b86a508ce114c181867d061617342544f4f80824e226a7cd1f1a9d3d367a693771e9e0a446a44d239322265c1fe89889a3f347c6914d318be21a7c35586972022232268fc2a1052e0a7468f4d239e96348c1498d309e970a7c7a540ad815a4b4a6e2cdd7241a3a3a69cc25b1eed34d65de83cc8953400c2548bc89a53014c9b54d27957a08dc55a4b7596ea34d46e282951a4e106c6944d3585360a3c69a841b1a71492e280924a9a674d345824b7596ea0a3c14d8d32a0234b849b54fb5a6c23ed48084d2b9a8e096c6955385a70a3a129c4c5050465468634f91a0a70f4e1c6c184211ae54e1e21284231d314e166e7825b1c394b862fb85e90bf24b84233529f86562c5a8e8c6c3253e47429c1c513049d4236361908d0b454e06589835915194dfe1719020a6fb46e42334d37853634da9bdcafb160e0cac57b537995f628a419b8b06a6ef3d341498f4ea69b0fc457e47dd8fba42b290fc42107391f763ee934c9b9701f490f4dc1a6762dda5bacdc1052a34925b5cb75154e0d645b54dc59b96370420d8dc4a6eb10847ff4011809a00429b9c219042a0aba9b8c335065e2d7a9b7c0f5083a29c29b6c30b268e0c0a709c4f909e6384a78ac4f509f6140478a536b8a2609429b4c25b0076448a9b3c25b22454d962188bc8a6c7114c2335361a022107c2138e90a6bf1f4c9aec5b70bc51df63be83b0a6b717dc2f4901ea1eb0d6487a5147a28e2d2a52cc32b14b14d6616692fea6af) (q (ReplayFast.packedGroup 6 0x52662bc90f8a92f09c464f5495893a123c4495481893a12644464f059e0a162ca40548784ea0aca9c9d1dd230d473e1ca86070c0a24848dc895a9e0b520441a947712aa0e4c1f99487079607f41ca85450ad6159c46e896b0d72473c3d387e32726221c854895f091e18d433085d11e0a3cac20d895928f304cc21f5393893a4e4a8e7cc9f239e51e2a48d0a912bd521ea3b8955106a52041f981fd0186122ca43856712d61ae426087ab1eb25242a49c2e3060552460728834a72707f435c84c10f4e1c0c1c9839506d24f3c9c9945102e2257c3178488a91f129c256895f12b2176c9e6548b81260f3aa43d48b2902478c258896b106a51dc4aa83f3095a256427384d712ce17f4a43548ba8ee255441a94810726221ca4583cf0e8e024c8c8896aa91b12ac4ac548b804e006c1c980bd079d522613a82aca90f176c759548586c24782a41c64f12bd520641a896328ee25541fa80c303fa0394a3fcf590f564ed2327c393072a191c327547d894e42a2a3bc59528ed51ee49d863521be257aa3cc95f2152221aa3bc39301ae0faa74ecebd1bb63a4c7778e9c9cd307640e881b89c1f0e4c9f946839cd21a0c7074e69851e0a74734547581760f4aa2fc58907cd42a60c0917aa0cb28444464f3f8d3e0faa508d463142206044c1817f1282076c83289591e7e1b1c049872728be25b41f980bb11c60d5c854545f87260fac2ca8909214a517a832d12b20c9519e89d90e7224d419650881db016220ec39381fd01260e4c4c486c307ee0fa44b68579079615148324727872603040618726a76302ec9d250879fd6192417e867c942351bc4308a11210e2504831946712b1421e508908720c62562843d17b130605e419e836d28de21840fc947328c6009c27186c70176475c4718289107642949e289090ec61eb40e693b1017e421c4c45473872a04fc0a094609e7f02c441d4a11a2f6260c4c6848f1e7e2504508898b27762564a36c35b201d28468bd8983131a123ca37886103f2201c508833712b128463d387e328c602ec79f894122f6260c4c688e306be284489589889e7f51bc430946d12b24eec4c594731e7e411aa39c2e30662249aa38c3530d26411aa36d46d131951be1008129037151b68bd8983091e18d4a3180bb03fe0e4c4718365220251ae2a283caa8d302c4a315467a8c6138c19b83290666262c49388b30c2a0b8c18f834d047e02ec5ff546585c64d72679c4fd19e5518e1c983cca8c3249c8dc89808e4f25b43938908a8bf02ec4714e3b89a2137471d545d82f6048c0dc545b840a06e2a2cc201235d4a661009298a8af0d6c9985455895610faa29c5032175514624e81f32189513e29985350d614a4e9809292937f0fdc4df54058ae2157c2765137859644dc957530596622c8c1ad8b4ea1773f4c27685391b8d3c5628185c12809028e89c820303d203b4051814a9c2711e42594be18a6614e48534af1a60a2bc4565836717c12bc61ac8af09beb42ec4f24b3987e62ce26f9c1d30d2e371a2a9c4a50aa517b678a8e131bea13bc6f945e58bca17b4276544d8d2a0e02a25c69306a551261528286a88f1b3c98b54338a7250ca824c4fd209151166338300a88701041148074a8830984119543f89e61434805543d8d9616c24e5c9cb06562722a1dc50318cd50e615b8083055d29b61528bfe8fb71f6c53654378d2a1a942d854358ad20abaa19d2af050a021c16b54318a720aa42ba542fa38e492a82ac0390846415253bc3f314ed50b606582d6a85703349f954298a720aa4632525383fa494aa13c36f0c0e1eeaa12c5b905b9414e82980049e733ce47ec47f58fea377c14d8d48a84711e498e54219d8e352c14c8e54a83f141c119541d847e0b5a9edd2a520760c0418285070bf94ee630a90caa73b07ec1b180972739455e171903aa15f0d648574729852e15443948272a1ef05cc1b081a0834b125c0d24f7b850603449ed4d0b85224862617c33722ad1b5e6788b9684731ba410785b901e61ecc36b8239185d1e263b1878907ea15e406190f701860fd43b187610dea1f5c07193b9012615141e84617896e185a397c0cb2169182e1fa87dc8c131d4424e863702e644141b091e923c23dec68586090c161cba904c6cb0b552a262db80f5241107160498c3481ff2eec54440e7807e03fa070c0e1038a039aa0dc36f027e1c222a3c5d90a8e198285bc1d906a1422e35d8175092e44f21f2c1fb0186422c1f24ce18c320b9c1924a7d8982450423b4a7b9eb21eac25e47db8fb62a0453ac6d107011f6e8e289af14ea29fc3ed8a431fb6287c6708a7a94eb50548e289af1fb6287c3ed8a43012e07bc53e8a750186038ca0a8fdb143e47144d781ef1eb21eac9294a7d8da650548e289af1fb6287c3ed8a43012e07bc35f92530f563d648898a51216e3df453e85450ace12449c98a82a5f31afc97c5415a38a26bca0a8a7f0da60fcc7f78a74a82b47141fb89ae8fb71f6c53dd2e115051f6e3ed941914fd1f6e53d8fdb143e1274a0a8a33238a26bc1fb851d0fb6196c73f54198da60e0253dcfdb143e127435a9415146647144d781ef065e296c25f87a90f4a1fac3a8941914f61814313851d21a629faa0ccf8724520b6c6518a64a82f0fcc64f52bb8c9a4aeaa0ad1c5135e3f6c50f86bf25c22a0c24e838104521b4c53f83f71f82) (ReplayFast.packedGroup 6 0x122c45786b90ff624863d684ba915f33546b089630d721a244438ee301ba240c1b8802709c60e4c275895507e620d403880b1115e40f41e783cd0ad6122c256828711ba40fc4ac8b750ff61fcc3d68fb70f6e420c8e7823712ce24849dc885d1e2307e49014b75872a199c33085d116e935867d2848b1e22358406e89030af647427d2c689110e42a44af848f1e221a24a3488869ac30e4c1f88d609e230374481857b106a3c160fe83f721193bae1c983ca9dd3248409f885c9dc70e4c1ca863728f51a2666a868912ce1ad48e780dd12060dc41c9839503e6127425f87a50f5a1eec8f4947a99ab037448183930aee160c1f389548d133b8c35c868919aa257c22b895b01ba240c1b892ed0282118c42e4ee381ba240c1c980c1018a20d46b0ca6f12a93356344845712b6127435c80dd12060dc41c9839521be128449d848122f605cc34f81db07d6255406284631f4a2172344c49d03e61ae406e802109be0e4c1ca895919aa437c49d817306c218dc25f91810f4a1e9c3a8870319461a2462582db10ba043481d825512420c3c6b04cd592b2257c3c6845912b51e3624e81f30d7233548a084be89d70e4ca2f40dd9e22037478291c512d6505c49d8637110e13ac3c6896328ee255477180b307e22ecc88d94509dc73c4406e91c512d613ac3c6896328ee255426b84e3072623742ba85491dc63ba41ec8eeaa82f13ac78880dd1e0a47144b5878d12c61adc44384d709c60e4c1ca90df12be05d424b941711ba15d42a491870ff61c141e780931871505e06e8f051e224714275896b0f1a258c443947712aa0e541c990df12be09d405982b303e60fc42a28f6689d703747828f11238a25ac44380cb06c20da449d88dd21ae09d4168869f069e0b8c2758229211302cc156478d9e22037478291c512d6221c3c6836106d224ec84488dca7271514a45478d9e0a037478891c5110e07cc84e826512d60e4c1ca93d712ce3f543d287510f1a44144af90df12751e360f98fd50f4e1f8c24e86b907261e340499392a7bb5254a4f889c9e23037489a94831e0a221c24881f31e2251dc4aa93278a8a159c4b18579233b0fc48464f1187263c444ac914389560f2a788d2e301263c14443849b08263c440f9947712aa0e4c1e584a512be450c62887030f4e201c4b393d712c60fc49ee514381ba032c46e8f05110e0d7449d80ad05ae00ac01084df003601c4037903f04a604dc7e0c2e306013c4669880dc9e0b1cbc06e48e1872602c4304c4b107a5037678280dd0c1223847ed833114ea2262470cfdb1f81182606e8f051e22182424588e122861b34a3b9419233a0e128a1d14322de5064993889711824eec19c899ca64f51dc993888b11624eec19c897aa64f4c9c1fa80c303ea03947ac87ab09814c9e35986b7208e22728cec1f5040a222c44b80c3295641ca8a1cfdb10fd238678280dd11c23f068ea884a91c33f6c78240dd9e0a3c44304848b2286238499380dd0dba51dc1ca8fc112fe254449b80c306da05cc8dc941907e626544cf86c31f053f060ae94771f8224948b790009f833f041b0863703de0fcca288c9f176615143d382650e060acc04990f69f831b740f79477127e030ca5a40dda64e238436e860903de122ca3b8393072a0dbc09f8fc101ba24fc06183f3193e1e94370817102ea251c8ce848881bb04fc1b781ef091605cc1b086b91f02355406e8e7e9f8307bc4bf8951018605cca0d87b11f8250644cf53278c1251dc99380c323aa217a993c8e10dba18240f7848b282e4754438885710b218dc1b0817328320e044358695264e3f02a0bc6dd282e05cc8ea8858a82f51dca5987b123aa217ca0b8870a9670dbc0f787090272051c27384d709c6137c1ca91d510c6513422948e18c1252cc47b947711c2030c0f794b587e61bcc64f54b38c1251dc04b818f004e006c05e94b312fe0da469e54b3812e0fcc6a1542790ce437c42c52e387260f3a8a1d2e11e091c2e38591428c13182493ed419108518263048a75108947862a491e09e6b1eec3038605104720b48dc883c8c133cd4418836d0d86122c7ed881f03e651dc41c83f109821e9c3f187030f5a1e942bc82b9071249f4411916f105a182430388490f761294320883e9e6b1b0c2458fdb103e07cca3b883907e213043d685791e6a49f4411916f284e20b293ec51d24f93cd61ca839321be20fc31a88490d9a3cd48fe8fa3839e0e1279ad10f25c53cc635f84ba9e233c147d1941914ea2114421947710723c4428e882322de211435e882d06de15e43038f350f6e1e941f884bb21f63cc4230881a9e6b0e4c1ca862f090220fc31a92e110913cc6a59883a9e232114a5a883b09ce135c1ca94b31e623c4420d8f3525c217f2a5ac46110364b8c19c916f104552ce24d848d294f207c854883e9f473c147ed8fa2a94b1afc361899ca93b02ec15b4fa39e0a518c013801b017a5294a3b94ad294e07bc04994b3293a030c7d194b528fe038aa5ac491132d52cea318027003602f4a3b94ad1d5952c62fc86809f471b4c7d154afa5c252944cd54ad87260f2c2b594ab87e60fdc4bc54a7a8ee222c013801b28c602f41c994a7079552a643f91b9111d529e04985450ad6344c44b54a587260e54a51d17b090252860e786930709527e248899aa93b12444b9525d87260e5492e549b87ea))))) (q (q (q (ReplayFast.packedGroup 6 0x35a2221c5d10c5e1a4c221917b27ba3124612884b10aa0d9c0c986851ad33efc40d919118ea217c275886a984b17443178c490d261ae40fc84bf0f4a1e9c3f186610a8a30941b383810d09356e1ca88b52372229a612c69f0c5e226443d8371106a1edc19b857b0d0a1fa444b4835872a181430394a888871a7c317869d0d720e4c1ca817103b2076c22983eb08861274425889910f6223c44581f906e2050430286688887073c349862f0ba231241c2868506ce212c19b889887ff174401384e3051a20d422183ff01ba1a1417d8287021e4d7c1a694a1069d20d635c8393072a1274a4a884b1132437c8bd848103f2220c0b881d903b61a74317869f06da0fac229888b111e0504302866910f61e3e19b80dc8cd3160c61243ff851a1ae401384e307260e5422180dd050e043c1b4868326be212c2a290df03f2224c25f86351ab5043e1c98395189218bc31a86310902266444988670cd2043c76e8ee71dda1e3c1ff444387260e540ff8365207246043d3862f0c6a1f8c2408d8f10cd06de07b85d1095a043485481b7091e266443383371b0e42a424786b901ba1a14487945b037a076c0bf80930162251c41a835f04ce460ca3389971c1e25ca0dbc10d0d7235a42218d8d097e07f40fc81b71035363685486b90f4e1f8c6c68d8f0d0a516c0bf92350a924744332835f2256252a6c7c365066e3b8c4cc4d8da152219c31a866506be0d9442c86851b1705fca2d4d69821a1d4a221d0a90d72139c26b84e309be213c47481f90c6a12fc3d387e30cc2151477540f7882610e4221813301ee35a46c88d87a152123c3a988e89ad342a401384e3051a3644247899910ce0cdc06e8685121e516c0bf894704ce0a1c6b44d6b931e46e449640f7a1521ae42e8802709c603dc146835f06ca0374342828728b605fc4a388590c6a123c0fc8d6b097e0a5c6add3030f4d03de6c581bd2152139c26b802709c6137c1c983950ea6213c47988e91ab6123c6d78da71b0e16ec07b83371ad60374a244d8b837a42a417d8d8b0176356e474848f1ab636726c5d0a909ae009c271828d06be0d9406e8685050e411ca2d86d302fe15d44a3848f0d05110e21e8442989350348c081f91095110e35c8393072a4e746c68d8b1892363c6c8849d292a212c8bd848103f205c40ec81db0d3a18bc34f845307d6223c221888aa73b4e749ee8d7c9ab748346ad539d87260e5486f917b0902073c34993a906b64e729d4c88306ce4e761c28684a6bf0da41af8882a653418c3425327909224ec4bf495f9276257a305c5790c154b8e2dd80f6819b03341f552358cc2474631b8635128d473e36285a4a28712b4255889ca28351dc484511b8be221c288cc4eb133d42de4c8813d10793e962bd89789dd3250c86f898e9dc718d435d86648fcf295c3a287f68e9713f42dc93e10e961f9c91a47458c2a0c7a16fc30f05be4f823a1cf5f0a211c8606e890885bf1d0c390851081ef03dc19f82df0e8a09ca36fc6df072d1f369af87cc9ac305fc1a64cd5841a00cc03d91188f9f1ae497647c787ee3f1a004c4f90a5615343e387cf0eea1dc4004839a94f702b4853496b85c60c7c18e869d216d07160e2868492cf15ec2bc897b12b751dc48b495987260e5434986cd0902266a288c5112651255617f81bc924346e44c9488783fa1b1c42e84c30f563d6444348dd926e46e44ca488790ba1b1c0fe84eb0726434c44388dd0ace240e25883ca91bb3fcc4bf4887804e006c1c980bd079e159c44e939d11ed2176013801b07260fcc275897f21a6159c1e583cf096202f241ac48b093a123ca53470b853209c2344c36f06e223ea342c8350d1225ac06e890306e20e4c49d8955018a29ec4908963110e07cc993868507960f3c4ad84ab0126116c46e89590e1621724b1c64f004e12c44afc0b124151a1649089630f4a1a12490c68912d6009c41a893b0c9e257c24584911242482a342c96710ba050441a893b14f61a244b5864f12be25541c99327097e0f2c342948c92cf1a244b5864f12be1184232895912ce12344034963906a24ec53d80dd12062554062837112c61b840a0885c94f71a244b5864f12be20d40b88175110e12c48eb496380de20d249dc39314dd23761ca91b908b63ba241ac68912d6335492e895f1dc6024c06e8a7b12c6240c41a80c1004e138c0fe8d6118ea038c24886f1110e3edc05d8fc5050e2374133893a9dc73354771493ba26624ea771c8351ac207f406e890314f6258c2bd93a90a8a43e266ac8351ac207f453d896301ba240c060848b20e529ee344896b0726159c1e788350d1225ac66a8d610962221c0f7848b01ba240c060809314f6038a66ac68912d62dd62b38eea915f159c1c991428d1322bc66a8689110e122c2479490915f22bc2a283931ac22dd441a4d6187ee0fcc4b184eb12a9335635c80dd1206335441a80c103fa13043d58f591ac2024c0714d61915e15149714cd5915e15141c98b75879e1a24490c0b1110d22be344888716ea42a44af848f115e335435c8ee301ba240c1b88d6112421eea6b0c689110e2dd4854895f091e22bc6b089630d723b8c8e7896709761e9c3f186610ba2446a5baccd51ac2258c35c8689110e3b8c06e890306e2122c5ba948f0cc2259c2e88fa50f4a1edc88dc5ff20771b3c3164fa589161ae445784ba96eb) (ReplayFast.packedGroup 6 0x2024230886d03f2018c3fb8af30bf212bc114830305c64022490cd9d1012118443681f912421a1436393211b2240326cec80901ee0e4c537897b07e222bc4ce492190121184436837101ee128c4cc893b12f60314257813d113252940ba84911241364640480f706c612bc44c4d6987e25262404c461101135461c980cc901303dc2518d691b3a219c42585f902ea1afc2488d511b2203dc1c98395095610fc086928b101136461c98a6f10be22bc1f8886a9aa3128c433884b10ca1e9c38181f3092205d42fc8395103635446c8819c9aa3139c26b84e309be0e4c0498097109e12ac6a848658d7e21926cec0f7066e361a6c8c10d28a9363e1b6837111fd361e97086848947128c92e4d6981ee12be25783950bf251e26a8c57307a5043e1ca8605021d256e0fe912492b313ac4ce485189ce135c27184df072a181430388632372215a2d3c39322a1110e24e900e84db1ae49e58fab25bd07061c983950f6e47a431a88ff21be243a0cfc4e700560374342903d040e0e14182869521960bda07bc46101ed066e114931a832344ac342413b908a25ec060895a82270e4c1ca942681ef067c0c8819b01ee110c0e080dd0d0a127435c81f3097e1e943a8818f0712169c4cc8817121e0dc4428810d022625648e8894706c2328c8828173189216e4136813b0dc24714060883e92b32564198892c92b30b8c1824851893a1ae40f984bf0f4e1c0c3e38947004e138c19c8331117224b4171830304520dfc1c08287039e512a3e3c3612055169e1c983950942528a0e0c49d0d7207cc25f87a70e060e4c1ca83371332437c250894d038210fa221c49d0d7207cc25f87b10eca110c650868488870dec06e81750c6a127435c81f3097e1e9c3f1802709c6110c1468369050e355433382991c8d110e1bd80dd0886043424e86b902ea169c4ac87c710a2030419888fa8f8f0dec06e849d0d7207cc25f87a50ea2506418282db05c6328c4a587c711fd21460f9849d0d7212fc3d8941b0d1221424acc37b01ba25648e2882892b3127435c837112b2057c7c04c25872a24948dc896e90470e544114959818a02fc1c991c507d220e22d3c37b01ba139c26b84e309be245c478837112420314060897b0b4e2112490c1f3097e1ec41ca8f810903506c0a089211265110e24e86b903e612fc3d38703278203743428443122e47144228fc928322672221c49d0d7207cc25f87a70e064f0434280dd02ea18d4221848106621a2447d80c110a33e040a08d9089031ae424e81f3097e1e9c38193c101ba18d434284430f521c041ca830d23725064240814102c112064c88fc91b19110e22191c524f9110e35c84bf0f5a0e548e2882906e215ec79a419f8322066c24e86b903e612fc3d387030f4a1e7407b8413033e219c31a8175088611d440d84812782151e8e28684890321b424e86b903e612fc3d387e301ea12041b483670326214434280b30b4e04f442f886b07e2151c5388d5089031ae40f984811aa9067e1c9839521be128442c843f06c205cc086819e8887127435c81f3097e1e9c381863502ea4f3c221809309024f0406e885510a20e4c7e4886b0ad60f3a240c093093a1ae40f984bf0f4e1f8c1c9819323ba199a221c49d0d7207cc25f87a70e0605d40c791bf033a0d9c06e868510aa309463a86d310d5066e07b83950886066c425444381ee0e54221819b1131110e19b80dd0d0a3f6c22191c5103d110e43d9419112e3f249da419b826612b421f41918322450c1c98395033605d40b9899b07ff437c4a8419b90e207e44d186bf0322122c25f87a510e206dc4d181f903361e3c48d419b86e21b8406080c5264d064643889a30d7e03dc1ca843f021a04cc44e81910f4e1c0c0cd9462836f0e540a0813f11b9066e44e81b703f2009c00d8393072a024c0ce849127ba066c975917b0902212405e895103b2076c34e869f06da114c1f5899512fe52b40618f82836f05c40ba917b1335066e049889d09224f74975917b12a202cc0b888f706ba066a0c8c6bf03f20e4c1ca886521f6266c975917b090225448af817103b21a74317836d12fe0f2c1e6845325be0fc4a1489951092267c0a08605213a19a448d40f781ee21c44d18191066e3f6c342419181ee268c438889d08721afc0fc8395066e0374342891b06e20cc449b91b9132a05040c887a5036e4bb405f80c1018a21244bf8f471f7d06de1b8899b12b245ec7df81711092030437041918d7e2194a57410f8c0e237207bc5d1036e10e407b80dd021e0ffc1c9839506ce127462483370c5e18d42408866821f0e4c1ca889906ce1274624862f0c6a12044cc40f781ee06dc21c85d107260e54221848127ba043c34290390f4e1f8c0c8889913320d9c771419183220ffe19b884a83230d9c771833710cd043e1ca83930902104c1ff86b90ba2043c1c086950da60644436886710962154435863510ca0d841b8857b0f4a1edc30286071b1e215a0c8c6d3072a0e4c24086b909ce135c27184df03f212fc3d287a70fc635a41b081930322361c4cc88f1122e267431a8c750cc221142a280b307a5364622a89289b1f0e548dc9185128536361ca88fb2372242a6c3c6950662057c6c388ff230a23ea6c3c69506e23e0405f80c51e8e24fc8c289249ad3226443d8893112e20d41b88635273d309642588550326)) (q (ReplayFast.packedGroup 6 0x7cc0bc863f120a3634061941b221e215231fc3d30d7e0db407b839501824bb409c863f184a160c87085ff08a6443c233463f90ca1ec40f986bf02f20db4303941b21c2160c887885e8c7720e44148823221e03142c1910b1035167e1e980f707260e54a52859f1312265c52f8991237224c431d832b01ba244c2c193f512f118ee1ca8a5f132246e449886070c8212341b6839321c21edc44b87a5100e07f49fa89631085167ea52865706da0f4c07b83890b3e260c40b8481108a25cca3b893b121e20fc2bd81fd07ee4ed44ad92770f4a43e428c851b0f6e18ec31f8f96908b12041b683950af20fc442287b70c7618fc44c889303e605cc51787b11aca0374342890f221e03144338f83283635aa44cc3f10af2205c32b932926421ec43b287ab0fae07fc1c4806321f216941ab85190a363e5a422c3f10f4a28bc99093291125199e1fe92208b3f52941e980f70cce1d1c49d859f0af215ec4b6890514be03741958c248b3f52941e980f7072a167c422886d8c0a181ca30484586da438444684b11421167ea5286670e8e21141f8893b0c820db41e98a5f091a12ec3d287b70c0e258c41a859f0a3a01c46ad459f83e612ec3d387030726167c2a29135038b07141e7484592760db41e980f712da297c612860721c2258c44547478c820db41e980f707260e5441d8a5f091a20f441186070e8e1edc3d28f3107e24fd441c47478af215ec41c94771051199e0bc864106da0f4c07b81fd07ee4ed43d286670c0a313c3a34667a76a1e941e980f7072a199c4c091b9124e181c3a3c7b70af215ec8a0896c8ccf4ed43d2848d0cce1d1c30387b70af215ec4b7947712151d1e9da87a5108a1edc31192788ccf4ed43d887a503fa0e5433388450f6e17fc22981390e1203040618746908b15e42bd8747984a51dc6c64667a76a1e9430387b70af215ec333870b86560372333c393072a4fd448245a38af2160c4894481872a18143038d6a87a703dc4c5839307a62674a528481133212343a387ab0fae1c2c33389170b46211463a939323d5168e33389170e161d1c3d587d70f4a3edc240899907a626744b394a5127625ec2d191270a8a21b42a482970532268c8df88e11131199e3a383d3294a26744b3870b0f561f5c2d183d3133a1d1c3d58f590f621d9438580dd28ee25ec40c88450a8a21b42a489a30cce333c44c46678962199a436c4e709ae138c26f8393266a23c240cc1ff1fe520262778f968e170f4c4ce83f70e151d1e07b898b0902266424683d3294a26749da84bb0e1721141f8893b12f5199e24083d3133a009c33393b512be2112333ceeb0f561f5c2a283d3133a259ca5285d7108a24ec4bd83f10b45175e1fb85a289031204a3e88988903193c4d183950726437c4a683d3294a07cc1b0817322964e4c6aa43d381ee262c40c838907260e542cc83d321be193c4a689a30d721204253889903e628bc1b081730f4a452c6aa87510e164412240c3d30c9e268c35c83950726437c4a690a9113207cc1b0946b22950f4e275897b01ee262c01383931332123424085d713461ae431a83d301ba1a1490583cb0a8a15ac64c88f30cce1fec3d68a2f25be226405888448ccf1ae4333836906be22644a6817f28e10f4e2eb89a3090203dc4c58999091a0e4c1e988f328d620221e9c0f71316266424690390f4e1c0c2eb89a309020e4c2b583d3012602ec44c836718a1175e5ba848181ee262c4cc848d09d625ec1ca85d7096222640f9817512421e943d8874701ba1a1448b910f06e2031443684810dc11d1e07b898b091a05d449984eb12f607cc49087ab1eb21e9c381856709ce135c27184df07262564422899306c623c41e787470126338c48b499381ee262c246900e92b30e4c99a83cf11e6024c1b18c38926713ac4bd81f312421e9c381856707260fcc1e78845012602cc09e8c3911e60d8c34244af87b212ba490d039097a1a141f9813d1089175e07b898b133213ac4bd84e709ae17f44d184b3124221142eb83f313260ff43fb8467025204ea490c9a301ee262c246839301620f3c2a2856b11e622be404813d0d09202635c8365207241d48c347f7872a3c0c2138f2c8baf0e548dc893309d625ec42283f30fee202479684eb12f621141f980f71316175c1ca8dab26ae3c0a404c12922562bca3fbc4eb12f631043d387e30f620fcc0fe80c30c6a1ae407b898b091a0e4c3fb81b3079e1514330841b02523bec436846f28351fde275897b01ee262c1c987f7083e10743ea47f781ee262c2d3cdad08363662257cda30836365209dc393072a36946d583d91b4103de07b813b115e529209dc8090fee211409d92df276a25644bd413b9012139c26b84e309be169c4bd813b095e23c209dc8090276037448b87f7108a256c4ac45a78f563d64404813b01ba245c230886d0fee21140fa80f707e612bc479895b2226025c4ce80931132159c2d344af81ee128e2558573296104ee3fb8809095e04ec4bd884509460fdc4ac44af90121fdc42280c307e6128e1b5837b1012118443680f7094626641ca86c715e646e42578993265622623fbc80909ce135c27184df12421fda056c0ad285924864048d9d1242245c06e86c726421ec43b2846110da07e46c880629243202427384d709c6137c49087f791e2367407b91350d0a1b1c99087b10eca) (ReplayFast.packedGroup 6 0x17f41c98395215219a43488f130faa3c3c2358973079a13ac9d8469182fe0f4c1c985db079a475c320c0bb109221749d24349840a139c26b80f70bfa0f4c1c983950692190433486910bb6227497584951e123bdc1fe83d9132a4fd44bf4691872a3c4c787846b1126127c975466989ce135c07b85fd01e20f4c4a889470bb6124c789464189ce135c07b85fd01e20f4c1c9839521be457c4a8893f0bb61f521a4c4e709ae03dc2fe80f107260e541a487d50966437c49f8481927613ac41883f712950d2607b80f107a60e4c1ca85db12a2437c259420589ce135c07b85fd01e20f4c1c9839506923bf478085db082e107c4a882051b2e437c4cd83fd132a12cc226c395237224dc094833110e10d2627384d701ee17f41c983491d510f761e980f707260e5423391b927ea11341e986b507ba215c49681f9279a41d440343dd87a61ad407886070662217c08983dd20f64f32226c44d10e10d261a480f707a60e4c1ca85db0836109c6d2812910e2119c8dc844d866224da1a4c4e709ae03dc2fe83490902108422644818692139c26b80f70bfa0e4c1ca8f27082a113625982048693139c26b80f70bfa03c41e9802b00360e4c1ca90df12a2176c793841d1b5208e60b68136840b0e4c1ca8eff1e4a106c79441c587260e5477d841b1e4106863249012833705fca374191872a3b0475a841b1d25053e34e867c81e3053c07883d3034203dc446819f01ba009c19e84e305161a142ed84e709ae07142fe802b00360e540c88e671cc610746b691d5026d064607883d3034203dc446819f0d0a176ca40863709ce135c0e285fd067a00ac00d839523aa04dc2338c4923720cfc17b8d851d9d053e0a780f101ee419485483d30342139c26b80f7038a17f419e802b004e138c2ed8499033e08e406e82f705163b5c735833f1de1053e24583d303421ad431b836d01ee129c11c819b029e167c493832b058e0374342896d1212160c3dd87ad097e12ec0fc845b2829053e24584a7033608e41e981a10d6a0db41ca819f01ba1a1410281910bfe181c240845311f605e409c814f10a207e425f87a522521b8449880c1238a1d1a0c8c48b0322067c34285db0d6a18dc1b68393072a1eec3db87b90f5a1fcc25d86650cc20d7c2a2859b27ea411c1e786d3016202ec6fa4191833e03741c9839503224fd40e1c5a31f4a24120c8c191033f18dc0ff9456833706841e982390386176c27384d701ee07142fe84e309be0e540cf819b06be340c43181291b25070e1e981a10d6a18dc1b680f70b3e260c4c08927058e05e44b681c30f76160c385890884730f4c0d086b50c6e0db407b8395237208e42cf8983130205e4163896d03861d5c3dd8583121203741ad8335069222cc132915a83871eb43cd875b097e12ec85e81c307b21132163d477127613ac484883b13124ed42bd906c847306841e985db072a46e418686b50c6e067c4c7817903360d7c998866503fe1fcc06e8751200a36320cdc1a10c6e139c26b80f7038a17f41e988e508ce066c99881fd00de20f20cdc33d06b6066a0cfc1a109ce135c07b81c50bfa0cf41e98a5f04720b1c1ad835f11d2066e094819b033d0b1e52f86050bb61ad431b93310cca07f40ff87f3107e03748f4893b121e160c4b9423981ee119a0d0c0f1038a0f4c07b8395131a22740d091b9132a297ca3e899a83430714078889d28fa07144cd893701e2227411c83d3021e03dc4c6836d0d7e123452f899504de1e943db870b0342246a137c80703f2116c438423987260e54317864124b2266a078c0f1038a09bc34283d303e61afc07b898d093612fc3d282390c5e0e4c1ca8641133612240e7837e84df0f4c0e280f101ee26348198871066a01cc46642398ea21afc087817306da1edc0d0891b01ba0d641958349066a24dc132915b119906862c1857b223225fa078c18f01ee52040f980f1106a03dc4b6859f07a61ad40d0890901ba08e41e986b50f6212fa11cc361281106861b0863702e60db41c985830d221ffc38387e303424e4ca4240f18cd220d42cf836107a61ad431b817306da03dc1c49477127613ac484883b131207bc060857b1f021a4495e87070e7e1d642ec81a10f8e3f141638ca300f200c4078826f04721be2334c8350b3e0f4c35a863702e60db407b81ed28e61e3c484866912da3e0449d80c110751e3e3c783d2906b063c27384d701ee07142fe802b00360e5441a81371f6920d607b84e709ae07142fe83d3106a0d842ed83951b2520d631b83d30d6a0d842ed86650ff61c14086902d102f475434241c58c9e071231fc3350d0918ee1c9857328e9167e1e980f7072a21b20e2c3d30b3e071431d88e90c7e15a432b80f7072a205c342912923ca1fa40e884670d4a114a40bc887107d18fe2b48d308c771afc1c9856709d625cc31d883f079e23841e580931126122c0b9835d214118ee96f87a50f623edc3b293c501ba4b9448741c58b3e159c1e980f70726071431d888d10ca12443d38703079e024c61a94190d0918ee2b38393120507162b38393120612341e98a5f0d7e13ac320836d072a071441a888b111e46e443f832b01ba21ec2c187b70f4a201c0fc845b109507160e28d6501b9071624683d310ca1e9c3818a5f09d6159c1c981c503e60f4c35f81790c820db431f813d0c7518fe1e988650f62))) (q (q (ReplayFast.packedGroup 6 0x4ec00d820509323cc43d487eb066a1afc087862706d61e9c3f187a50472199433087b706ca13bc2bc857d0afe49120bbc3d30d7e006c102813b09323cc43d487eb021e139c26b80f70bfa00440e0862702ee0cd419b836b06f61e947db87ad047203c401384e307260e540e2830d046a0cec86f82e3042612cc0bf834d06060d26114828684270e4c1ca8f131e3e3ccc7948ed709e6142c1ef8213072214bc3dd433ba10623fa186c0f112d601cc42c41c5a07a22ac17187e682ef00441e9801b040a04ec24c8f310f521fac08786bf09ce135c07b85fd01e207043138177207a071412e8e40838b25ac455417781ee00440e08685072a46e412b817723ca119a0e0c395237203c41e980f70bfe18144a182e321b2119a0bbc395002246e418680f702ee496c19d417787a61afc00d82050276126479887a90fd6043c313823907ae070c008830d0f4a1e147db87ad09ce135c07b85fd07260e543a6874f1ebe1dd40bb90df038a07043dd80c507c6438c31a92130a220b220e2c39506e2343c48783fd1b1905de07883d3071220446c7894b0f76146c28c86330c621ed2008c3d301e2004448e833110b20cac40b401187a6006c102813b09323cc43d686bf047203c4008836f0c0e0cc419580dd0d0a05dc3dd863523aa044a0bbc5830b46479442a4011872a0e4c86f83d30036081409d84991e621e9c3f1810f0d7e24b431a93cd0cca151400880dd06ce0d9443f88d50176521a008c4e709ae03dc2fe810f07a61afc09d82050036126479887a70fc64f3431a87a50f0a1ea43c987ad0f6208e4010838909be0e54344825511f6160c06283e321c61eec1d583a90bfe181430086031252116c2298857027207e4384846f02ee10a42158e4309f200e4008413b821e0f4c00d8205072a0e4c078895121be266c27384d701ee17f409d893723724a0c4ca413b86620cac40b8870821f0f4c35f8239040a006c0788393072a176c2ee85d512a2043c86f899b091a3cc43d487ad0f3207141d48349126e0dbc33389950276106c2368ef307be1eea09dc395072603c44a890df0472081400d84e709ae03dc2fe83d31e561fdc259844d02750d261ca839312a2437c4cd838923720b8c4ca83fd1e2e112c76983a102864112163c3fd04df112c0e3907e8473081400d84e709ae03dc2fe80f107a60e4c1ca82391e0e3cb420a841d1e5e169c13786b5058e24fc86f8f3112e612cc3d381b30fc60f3c2a293cc858f03dc1c9839527ea30fa137c393072a25444bf90df27ea266c1fe89948473081400d80f107a60e4c1ca85db0bba07144a8897f21be51dc49d84eb07ce266c48d8849133e15dc246895b18ea07f47b0908c840b03c41e980f707260e542cf8941131a437c35a89830c6a00ac10282c712d908161c9801b04723bec11c801b07a603dc4c68395072603c44a090df1306123c79887a50c6a1ad42cf802b0f6e15fc2be88130712081407b801b09ce135c2fe83931e4508e607b83d3003626341ca839301e2250486f8983091e3cc435a87a50c6a167c01587b70afe15f427384d70bfa0f7c7798f1907a603dc4098389040b17642e981b78f664a320c8c5d90ba641ba015c36b06e21c8200dc0f107a603dc1c983950036167c4a0898d21be1ad44c18635032225b41f9802b1076223425983cd012602cc8df836911c50646a3b82c706e22422015c3950726437c4c1848f07e60fc441d898901620f3c2a2856b115e238a00dc34907b610741378191036e081427384d701ee17f4078802b00360e4c1ca84b321be120449f83d90472368a1edc26f09ce135c07b85fd07b509be0db83d30bb60e541c980f112a2437c07b84b303230d2410284e709ae03dc2fe80f107a60e4c13783d90322176c4a8897f079a0f2c27583e907ce50c40ed9108832306dc27384d701ee17f41ff839503223cca1ffc0f101ee0e4c1ca93dd29020ffa0c8c34909ce135c07b85fd082a0642137c39504de108420d8f1a84df0e5478e84151e3d06de0db83dd04de42a410284e709ae03dc2fe80f107a60e4c1ca84991e3e3ccc1ec846b09d629bc1f493f51a46074c1fb88311fc24e92235c70707fa25ca1eec393079a02c4320426f836e03c41e985db0d2225420dbc34901e20f4c245826f0bb6106c213895102fe06dc4388201025204ec0da897f01621cfa0dbc10f072a07e40db88070f521e64225833111b909be27384d701ee17f4137810d072a3ed21edc3951d7509be27384d701ee17f41ca826f1e3a343c253848b072636cc0d983cf0a8a05b41ee426f894e0d2410284e709ae03dc2fe83d3083a09bc37c83fd0cd109be245839307b233f46d181b3079e3b942a2826f13360fcc1f8883f132e04f42b5868506ca23a2137c3db08da0ff4235810f132a1afc836826e88d70e5435a93cd0ff61fcc3d687b70c0e0fcc1f8903910461a1409e90b7237224c21a4c34908d6129c1a4820509ce135c07b85fd07a60e5438585db133612bc77a83d912fe24ec39fc4eb10920fdc4cf44af8bb60e4c1ca841f07fa26549fa844d095e25fa385c4e709ae03dc2fe83951e1e0e4c3ea86f907fa0f4c334c66909d61c1a334c3d301ee19a4383cc2512de0cc422d885e8cd30e4c1ca893b27ea19a441e46f981ee0e4c1ca8973127613ac9fa883f0cd30fdc691446b8692081427384d701ee) (ReplayFast.packedGroup 6 0xe5430a80950e8a04440f082fb05f20fa47da896d07e620ea089c011072a2354471874505f60be47da411183ee044407b8830822300440fa80f711fe256c9a0894b06ca1b3c99e895081ef0d5c9a040f182ba095c80040c58ece439c3f8401b80360ca419980c501e203dc416810f11f60e541c990df125a07dc1b5833d0022117c4938c89091a1ea43d2900f0f323edc3ce8459125205041fe86e1089611240b8868b0d1e11c43f882c50a2209943918fe30e5624dc1b28272821f0044a3b8925021e4f5c498410f905a1b141fa92df0f563d6440c40f780360ca4078833300e2229a078c01b03ee0ccc078810f072a0e4c86f80f700e220fa07bc0110c2a4bdc36381f7072a0e4c86f80f7264212fc245848f07ba4f7207bc01105c61d1411f946503b204e40fb87a90e02044411480f71f81044601384e3050e0d32087c01105c651940ec861525ee0e541bd839321be0cf40e288b9119a18d42478801207e228418183650ba24602078c0110c2a006c19980f1021e519417192f703b21d1411f88cd04da2004450410f81e20e548dc80110c2a031400d833306520dec19e82e3038a4bdc3a28235021e36344ca90830d761cf43d692de821f00441718745046a519409c861525ee0dac1ca839321be1b1c96f87a90f4a1e4c7db9083121e246c976848f04da21ec46882291f820c0c08681330ba224241fe842a81e3031400d833306f60cf407881c500220e4ca3281e1022200441718745046a51940ec813903ee009c2718905069a099414382c104521ce47e0870101ef04340b040f1802251dc07b40c580360ccc1948011018a51dc07880c3124a03de458823f05c61d12078c01b06520ccc07888a700e220b2078c15d00360ca40fb8333018a51dc1bd80110c2a0b8c97b8745047e3be446686bb27ae0e548dc801105c61d1411f88b50726437c45c861525ee233446085790c6a072c0e4801108be22cc24783f114fa0ff41f086e70891031600880f10c2a03dc97b80c481ef02fc1c980c10186044448240c5802203c430a8395039202fc1c990df021e03dc70781130276031403888b082770044367890f1b1a123c81c862d0f4a17d43ce90911211044e41480c51071044697a83ea821f246c42480c5022225fa07bc0f1021e03dc48980c512f2044697a8d50821f004430a80bf072620a406288391e7e461207bc0f103920e541c990df002203dc48788a31b1a123c17190390f4a1e7483f83fd121217d449d81c3120a0fc481c87ab0fae31bc4688229060503de062857b072a0e4c86f801128ca0b8c0ec8745046a24ec4b9848f20721e947db834d04ca0b0a078c8fb01820314416893b1249025630a832280571ae425f401b8d0a29d4008c3d300360cdc6c38010803703dc015801b00220e54233913523722bca015c06f0037004432780f107a6009c2718393072a006c258863b0056044440889471062216404a82890d7e12340fe845b1e4a3c6c7848e65100e250c29887a90f4a18143cc879d0896071c23a8639021e109c0948dae8223004400d84b10c76009c2719133050e03741bd864903364b2c579402b831e03dc832401b8022193c07b801b0056260c248888c8057123424d88928037004432783d3003600ac35f8807145e07f440f402b87a603dc4c188651119006e008864f07a603dc3d28fb70036025408881130056260c41d888d10c204ec97c8927221e1a1419a88b318a64dfc11a823f04ca0b04484413b817e1c9a089c11100360ff408941118276004427384d709c6137c1ca811082770f4c008845b221e1a1419a807311690256008864f01e203dc4a0894710b20ff422d894280371e9c38187a50f3a1ea43cc80110c9e195c07883d301ee0e241ca801b1282204444189471062216435f81f302ea1e7c22d84730d1618e431e8943088e112c0a18145021e17740bb8427221e4d3c0ce868506c6025419a88d9250e3354455857304523822087c7eb0f260f4c1c4813a8037004427384d709c6137c1ca810f0036044643191b925c22bca00dc3d3021e1afc3d2879d0f52004407880f708b6260400d888f0f3e1a2c31c863d022217448878685066a22d40db832b125106de01384e305c6314c9bf8303047e0d22088c81501ee26043f58793002203c41e98389072a189c215842909e6044401c839b221e1da434286e90f660cac170850b12520b8c768413b8c4e10ac214850b09e600e4838410f821e044e07881130022193c1e98073221e18fc45c410f821e04ec0bb842708820f4c31280f7072a119c0b68db082ef0f4c1ca86251e1504ee3d2879d0f521e641e986050896071c23a863901ee0e5441d813b1e060fdc1f9898909d625b209dc0110cae13f436f410f8f4a1e743d4879907a6181422581c708ea18e4239852f0d7e111c3f580f70712189c285810f10262234430813b09e606da09dc0110cae03dc2738389072a3c3c784922d221e3b6c786868506c62022087c3d30c0a1ea43f586bf0f32111c313850b0f4a1e7422581c708ea18e434684730a5e051c0e58fb70f2600441c4842b085200e4279839b0ed21ecc1078211101e0b2440680dd18a60cd411f880a80370e4c1ca8ee8802300440e0817701ba0e541e9801b040a04ec08784e709ae03dc2fe80f1066e084c31a81131e0e3cb420e816d1b59084e1e9817701ba)) (q (ReplayFast.packedGroup 6 0x7c40d243dba1160f6c880442b8516086c10c834d02fe10ac223c327110910ae10b82151b72086470b833d085638dc24e8e35078638c471782730f0e485a215c215051608647f8842991b60c9c44f43ff8436085c3a243e38436085c10c834f069a1a748fd43dd842a0864729428b842a086c1818301051610f49fd43db8a8a024c15a43d38436085c52b43ab839e44a21aac881012e20ba010c21504320082145d3bb0436085462c8301060617d49f7419d833a0a2c94e83ab088e0fcc1f1884085170674145821b042e086494e91e71f1e0b4435285770d2e1a7c42080bf03b6074c8c48355070a20bc3618215043220cc0ff83d3104a0d5c7268dd705261f721e9c83303fe20bc41583d306de086c10b82191d92396c1ff8e3287a70c341ed42d9891a255a145c28b07ba067410b821923ce0b4434b81d3236e0e14456428b83fa036c1ee819d0516085c10c86c705b2112423683d3233210ac8f382d10d4a15dc05f91890852248a236c2d908d7086c10c844d9ce20cfc726444987c622f48f386a5231224bc194807310d10b660ce82d90436085c10c91e71f1e0b4434f92f11291111e145821704323e3c4bb42d98d8e07f4145821b05b23eb48cc842b127a009c4b88491091e22248c9897c8857122c3c442d98516085410c82d9127a10ac46b932d055e024c2a28d128857085410c842b1a260a5c14e8dc28857085410c82950536370a214c36f0436085c10c86c503f639c47268e2307ff0d0c1f2c34506220c4c83343e3842e08647c743dd833a085c10c8f8f07b90f862ff832487bf1aec9e543dd833a0a2c94e83dd075621041f9897687bb085410b8dd704b2388a1d5c19d05160fdc1d543db906620bc1ac881c87a7336c7d683ab87e220da1d4c1ff23390e861ad88d6872b0e5443a835911ad0e561ab836311010e4e46d896906be24e21c8c8df06ae24f216cc21b04320d341a781db0d3e0b621c4c1fb0c150d261ad93a68517035c2ca82d8836f350c1488dd6833b0a2c0ce88cf042a086419d81b71ca50cee10a8219234506de145819d09b2139419d89110aea195c1e48e831cfe0d240db8878869302c41fb882685170674467828b12020d5c1b288fd0336246219dc33b10f2085410c80b1078e209c73f8e471b9e39f473c83f300fa14c43be433b8792159c48c849d1d05067610a8219004206720d2c21504320abc156854501260692170c0bb265d0676170819c861b02ec99642e1851624041618919061a0d9c1ad887905c223f2186c2c3061a21e414589010436085410b8301025204cc42993fb06521d1447c430d858624642e8828b12020d24486833b06190d26145890112220b0c48c85d10d8a009c47e8637093a199419dc7fd0eca3282186c4971dc50b8610d82191ac10b262b982b4815f02bc99642c3842a08642b982ae8517083c47c91d510a60cc453a89148473025c696830f1a99084e10d8e6c8423085c70e420f8436085c18f831d0d2a1a1a102c6b70a92198a0fbc129060107162fc9063221e4fba0e1c215043242220e0c6b723c1009e0c58026836f246424d89070bf2067610d82150605066e10d82192041065634e86951f460d420bbc0111fb9051601c84fd0fbd050e1a8834d0a7e2ffa09dc6290c561ac2089c4f3009a49d429083f10f5e3e6c1cd41118a1a13d412d8522821f14042798ddc81ef184428b40f1832a40da013c21b0432194c1aa40218ad60aba00dc60d0ccd004600880710041004600884650036206c013886b03fa0044275885f021e1b1c0788685240a43fa078c01b00221ae488d4021804200442329000804f4ed41fb81fd0d863f1c42a9477021e217a010c01b0022009c078884d10ae0c9c01040278a8e004430a801b127603c401393d7207a117c062896b10c221c4088885881e3119400840278022185400d84e709ae138c26f884d10be21ac36381ff07e215e48f893410f4a1eac7db87d70b4a0974062908310e221541ad836510b2213c97a90d680434734342401b8042006c00891cd0d0a0ccc038802711561854008845f018a22cc08888cc81bb0f646ff40c58d924cf2013c3290666229a010c01101ee009c00d84e301ba0a2c0ae900104ae03c4008862107260e540108615261e08d413080c507d20f9c0ed86970d3e18b424485f124760abc1e480bb27ba3a72062c01108be11640628831105220f441d88391aca420ca05881f0e7a20fc85487ad091640e2062c01108be07dc363810f12da044c48281c329560312087c0c307e61bcc96f4021a002008426f82552886098a06ec15d2002095c07880110c420084a3b80dd27ae0ca40878931124a20b4a2183f30dee0f946eb8eef1d1d043e11f930e81e3006c0ae802709c60a2480080f101ba456c194810e81e3004407880f794ea1a12078c01102ba4004078801b004e138c1448395065203dc1318f430286117c09d88d925b6238ca058d6511d221dc8548c97091651b447b413b8022117c09d890904ce250209dc1f7028a20c409d8dd7051e4d020a2c1f706ae099c414813b2681050e00886211c9639246de8eef1ca104ee1c9839507ee0fcc08994ab1226252c1f483e7214a076c34f8489132d044e2758887127e04461ad905881ef07dc008815d1636117c0898111105a23ec48e892712b603dc1ab893120b22172088c0110726) (q (ReplayFast.packedGroup 6 0x9c8108215016201b416488d680db0064058833b0043006401080b10042006401384b11926475a010c06d039a07dc1078357004208de8db889e8423009c365801905c2159c7d788e6841f0704013806d0d960064107895d0ace3eba107c1c100da008446d8019004e085410c856709621a0434185f905b107de0e0820f0032086c10a821103ee216a108c21b042e0cb419c891f0e8a2592107c20f08d60732107c20f07e6009c03686cb0032086c10c902105c2159c7be8390841f07040e6802700da085410c883306ae50d441241cd84360864013902100da04ae10a812b11ae159c72941c59a5e0a3c690412b8032063c10d8219004e408410a856904e60ad2036c019004e418c036411f82561d4a036c06d236e047c456406da36e01b400c821b0432009c810811f115223141ab85f1272a227a036c21b0432009c81091b7023e22f403688a8823f085410b901080db00641ab806d0a3a0c3444f406d8436086473a833f1ca100a61578573004d006600c80270ae64dcc00cc029043608640139021033a085c00c88d710ea05cc0f981c5042638741a282bd057601b4469811f041e236a036c19d05760af41b883e50d8e01b20e2c21b0432009c810839511b60706013821b042a0c0c0e28300823f06741b8821b042e1b1c8cc87630eba073421487b6803300a410d8219004e40840ce8267110209a41358215004a006408f8363051e0a5449c9135017a348208fc219042a394c10d802720420cec0e183c70ace39f473c89491cfe0fc43be406da5c2236a014c027004a006408f806d0d9a44d41c181a5017a21d40138029043200647238d2f0332064c7278d67095604da036c11f043608640139021034a01b446d41a58586009a08fc21b0432009c81081a50382047c49c41c1851a086c10c80272042009400c81c1017a0d5469741a5843206941ae8e46838344d401341a5834a009c11b8357226a22120d2c28d0432009c0ce8215004a006405e8d1f034a20740e088950422159c10a82191a6e3722108c027042a08642b38d4e838315ec3618fc50e6a175a0d2c35d0675047e146821b0432009c810806d872a391a013c1c1023e009c03681a5033a084424e8880846f086472341c1833a06940e0821184ce08641088e46838306941458027127201b408f848b04220c4c1be83db0ec6060437a91d7105e0cec2458093078e44ec243893d0d3e0f9a08fc1a5042a08641d0828b004e070449c811f042201b474184a7128a07fc87e41c1842206940ce8219046d047e0138211034a067410c811f225a220208fc11f004e084403681a50516067411c893904ce05cc88387570eaa1d44382873b0fe64f3c0e0883312c24264893895284730844807411f804e084403681a50516067410a8219023e0cf414581a500da0844013811f033a086411c8939046f099c72e823707920c4a08fc19d110a2244440863504ce433c0bc811f0eae1d543a888950eb61cec3ae8477224e0c541d3942b11110cf64ae89450d76099c7a890f5053e36fa11cc175042201b40d2821504321aec0f8913d1e9643f2013c21b04320d340bf802700da08e424e833c8473086c10c81a5047201b41a7862f042208541c983a18a8a394a1c9c1ff22010cf62478890847308dc11c831387ba069211cc21b04320d340bf809305162214036802712ba125c1f1891f02e20d3c3178211033a0dc410b83c91d96397471a8313057a1ae43e8423784220cec0d2421180da0694146828b043608641b2836907263584442406d834a0a2c10d821912d201b41ab8363129e358444d406d834a067410c806d1196084411b893507c644b44a7406d843608640ce81a5067a099c4a7834d02fe08e44238029042a00641808303074217d403681368743253c1f18935051625a419589a0867b0a2c4b4821b042e086470b8e57061e24d41ff8a5713420cdc4374239834a06741458969043208e48cf894e84730a2c4b480db034a0a3410d8025042e086400c834d07c605fc49a80bd11360d8c11c43158d764e9c650881c838708546e741a5a36e0a2c10a8219034a070c4568939062a0cf41d0833f04b236f21d0c21b042a09646e6433d8436085c10c8e15067e386a18ac28b067a22b20e1c42b03860c540d2828b042a085c47a83a1270910ae18a81a50516111c47a88d7104a0e8435d81fb08564e9a223c28b265a0cf405d8c90867b085410b9384862b06940ce83710436085c10c88cb113e22a419e86bb0386208470e8e471cda03040fd8349057a0d0c3b1875d039a47a409c83150bfe0c9445243a18742236a215c7630eba06741b8821b042e086470e8e471cda08dc15e82bb0686234c8f481cd085317fc97743db929e123c4a2433d91960d6c4544273817622020d2c1a511960f8c49a828b064e25a20d2c21b04320d340bf83e3051606941ed8429088e0674145821b04320d340bf81a507b60f8c2148237004e08541b388db12ba125c21582ad042e09cc1e48e2684e70cf410a8217043236ec70c8e45078a38fc1398f6d0e26485c71e442b85160d9c46d8219042a3fc2214c91f06ce21f21edc8ad06ce21ca0d2c28b033a0f6c2148237034a227a1edc21b04320d340bf834f0c5e0f8c0138215123e234c495887d03e2125c1ed4429851610a421581a5843608641a6817f004e22b445b88730d76) (ReplayFast.packedGroup 6 0x47466281e304b613d40ef8413044a47d438d80ef0dfa308c00245d5998a078c27a81df0826122c12f85dd021a3d5c21f90ef0ba917766228cc503c6097c35386990c5a13d40ef8413096a43bc67b8625025e04cc51284911509078e65781e30072001c63041e3998a13cc0ef8413073a318462e8007001e078c829818f03be12d423085f91441078e66284f303be122c21f928103af1dac36d87691ebe306412e85230c4a336467f830f0a21003e0f186a703be3174245811d087e4a041908461198a003c8178b1b00a6098405981d681eb0a4c924400583be104c623800501ea1772333c1970c95193e18793e083af122c0f381d7096a12e4905801501da01d2325c03924d9190601987188c7f13fc87746038b6e16e43018c708c7b077c245843e8c7312dc25a8cd724d63432301d28118c518063008ca683bf180c08e8639198a097403981de8c73180c31c84b70be2119a31dc25b18c1179619a922e83bf077c2f284b5152a124459e41df8d4218e434c848b0cfe180c938863b19da18e430192710c76337c2b985e509161a640eb81df084631541c29087096a123424d8ad515560d5c564463b882a18e42b385e50c8212d467583f115d5180e31c848b0d421a6425b84b5097219e431e93af0046102c31d86031a22105467b4603882e180a31cc5e50c7e18e4944463f891a12d424d849915d918f62f2863b0c7a18fc32586418c821254327463f9a0a105c31f464f896a12e424d8adc8c970f64325841719fd18fe68092730c7d192e67f863f24e633e2320c4b50972123456e463d8c7a341c9398d090c7f1094622463d882e342231dc5e509161a8434c86390cfa4a2231cc5e5096a1274571463387e62f92313c03726cd182e02f802c8c07108467645e58916075c0ef84b5037602ec2f286030c1318245c3848f1701182624c848d171d180e0ef848b03ae06ec2f286090126475c25a84b90c1612642468c070c0607f406186270c63183426146278d7e1b1c60d93bb17ed182e0ef848b0bca182466e91d70c16123c50684b9180a030c0ef81d70376024c34c904717e6084c306c7ab1eb214ba305c699096a30441b2904717d918262f2848b03be475c25c8609091a123c60283f31419182625a84b90c060fcc59b4603940e126450745e58916075c0ef81b90d421a642f2867e8c0349ac65e45ff8266516a2f2c6a10d320434388867c8bbb065c66f45d98b9e0b822ebc4f109ea31e22ead28119a1174e9318a1906b6286a2d3d1ff047e4ac4115822d03860cec22342c78ff61d6c3fc8799058d16963069220832b06548c283210d261a1a2d1c5570ac60b822cfc55b0ada0f6a2c6c03d229916062f985e705c115fe08c9237062515f6162868d2009151e04b918e8a7f191c886452f83fa038a293c0c109ad149638193ce8a37129c05483bd079914660c58653259113b6366929a89d7023c2a08286804f4b2c171814b004d13a606a802c89cf07f499844e388d609f492a82e089bf02c483544d787ee07f4839411b8002003408d44c5a4720e8a25fd1d3078a437a257c7a50055125e27e8f9c874b0e9428844818a4e13142924139895a060409c83b5016e0f32008c011288d11ee008938a88ef004485d40a38022028a238c01128a511be00885e488db0044a02446b80224c7a224c0111c75111e008917c81cf0044073442b80224f9a214c0110c95100e00893f887ff004482543e580224c5a1f1c01127590f86008913887bb004482143db80224efa1e8c011278d0e8600890e4873300442c0439580224d6a1c9c01124fd0e460088a8686fb0044402437180224c1a1aac01125f50d26008858c824b0044092434580223e52064c011019109e60088278868700448e1433d80223ea219dc0111fa50c56008914e8627004480f4311802228aa186c0110e810bce0088fb0829700440a54149802205220abc01102ad01660088058805b004401642e1802213b216ccc9301210b2632c84c68587394412d8e14857b1b3c7be428b895a0f52012c025079d09ce242920a84d71a7c2d841b783e606da134c6bb069109662bd91ce847300d41cc40af89d202ba109c6c7264108462e4847a841f491c62f41f78b1650720e6c4f527c5070e0a8924c8383004415c819d208106de35c914a834b07b482e41398942100a04dc033013504ae1bd8a16815f1864179406d8d764a5a014c1ed1fa9009e34e8324804b0f5425383c0804306dc7264019833a0864010806d225a00a403680210032009c0ce83710436085c25882e10ace08448988179015e209406081fd004a024c09588df0b060fcc89d870d0de204e47db8751064a1fc47d3831111a504ae014909f004d0096013801900521b2c2b38faf004a13940958f7d078104ae01480270ace182400c40af804e00a436580190ace3ebc258802509ca42ac05883c107a100a68db8029003202bc0958021042e227c0e182591c3900a600c802720c6085410c80290042084c095806d033a0dc410d82170432209447688db018215ec0fd86c5215a391c70e875d06860d1437083e50f6e04e41f088d2825701b4010819d043244b2036c021043608640139021033a0854036882f034a235c0958949038224e40e18e530676391c0fd8545078e09ac134860b1cf21df473e412b843608640139021025501b600c821b0432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3418c84b705c11c268e0802c8e0f17c4364867a83bf006411681de8dff007c1f146fd83b6074c0dc46f98d3a1a4c31646f7836206ac02540578106015c8b344cd8b16320c01e83e306f250a4266818302020d4434985b08de3020c2a08bbd097e0f02376c1d328b907a67fc836306ca2a6a02bc083032206b402b81e88dd7056c02546e98bd60c2a08dc3db02351b9e28586e589e6402a371c4f320351b8621190ee828700f402981428507059c0b7804a82872ffc04184db02860a0a36fc58124091ac6092825485df2fa45db833114d5050e00c802d04aa060c17781428d570f8402546a781fa00b2350d24f25b11a6632c865f1d1114f6214853c8d230dd417483af00591a269a98eb08d0f375c6a1829b1cfd07960ea81e501d91a16048802c843f1bb410f40ff9776297407f44ff97d20ca45e0422589fe0892341c0a500590efe1df802c83af16140eb440188020f0229ec53d0781131e32f84c68b6f14b439444f78852121a164c4f70cb21f34164438f8a560e3c27b85b71f323e4a241c3bd090519e60c38669830600b20a8c1510215193e1ab93428c7b499498e419585c6065231dc27f030e44246e3463980ae01540254435886a49ba301c42319f513c62788f5c8c0313c4a1245e180a2016c02781908bbf463420645d58082507a2e3c4270f423f3464645c5834e012a2d7c5af0b8a36cc2108d9a8b8b105420b8d9e8b5f4d446da45a98b120fac1f792848b1b022c025454b8c6e0d84a064005800a453228ac0050b1904ee002813a899b001489b44b9800a4a4a25bc005289d12d60029458814700140514497800a45621d8c00523690ebe0029300875b00149ea438b800a4f4219ec0051e750c5600293d8861b00142e34209800a46ba0f4c0050679040e002810283cf001418a41bf800a41a20c8c0051ef104be00281be824b001428a411d800a232208dc005061904460028f6e80f70014358404b800a07a2024c2030249003600282170cd619c42ad851505c1002e27885af0bc1001e2e28320800b00342ef800d195e0014660800b0092307c9568c3118761e443108cc5000e047460c9369184101262ea8413001a32e4657838b000a33046628c45000e13cc0d983c900924ad407e804b18da12dc63b8c630b761804635404b800a330425a800d188a06cc1e484b3195e331435086992496096c08e867a809300340b68c44801730a4662800b195e18f408e803b0092001466083ad025d01260068c44801732bc00584f31989002e2ea800d197232bc0028cc1188a001c63683970ed21dbc36c87750fa60124658811d07b231e400583ad0bc101266578cb9001a001c1cb87690db2175463692c118d5002e26684cb0762002c1d1400d83ce331412e800d0baa001466083c3074e32e46578039198a45ac3b687cb09e604740248d17187630cc2cd8f908093331438a8caf007233148b5876f0fa618947bf85b7000a330400683c3197232bc01c8cc522d61dac36d84f31832147c24b859b0b7218e2006ccb519620034024804b197232bc01c8cc522d61dac3c587730dfe1da436c8c1903ce095c96083d9191e1c541d183f900a6046c1e780db02ba417a025ccb9195e00e4662916b0ed61b6c3b486d91832079c2cd851d18ee0444658811d0e2a0f6468b83a3092e002c266877c8093003402086ab0d3232e42d48caf007233148b5876d0f961dac36d84f31832079c12b838b097233242cd8ce50a56152c28f828d0466141c6668cb103220f644ba400d995e00e4662916b0ee61bbc0f38257196a00347fa8f4f18520a3403d809f195500361048cc503ce18ec60e8cb9195e00e4662916b0ede1f4c3b487750db213cc60c8cb1023a1c541ec8c790746180c005800d009601242f183af0f9e192a104ccc504be079e657803903ce45ac66241e78d0619e43b586db0ed21ba43348caf198a3064279852118c233140028cc103ce09846668c8f0dd60bec65e864f194d079e0208cb90b36079c7a782330a0e345a0f3c4b91972079c1fb83f1139a01bc1048a31066e2c9a341c76b0db632bc6628c191fad19e63b586db195e331460c92a88cd3492c6574667806a3ffa31ecd39195d180629583d90d561a6425c8cc50b5230642cd89750e1e1314371800b0761177696083d90f021de22ebc7db15060d6c53245d5800a0f1466044b7800a330463892ad187904be25b84b5199a04bc2dc85b70c0116be3df87e083c716e41878fd11ec63dfa0efd2bb05c1075e2ab85ae825f32bc7ff8ccc801f1b942884005801e001421e81de801f001462e8cc503be104c2eb8431001e31a46388c790b6e3b52007c00503be10c462e8cc50bae3064209825f21de33dc67686250b6e148c0028c5d198a175c0ef84130f861f043b887d3072e3dfc67b400583c60014097863d2502311466281df082613cc67d81d7001d078e002863d025e4a046628cf719a213c43129425001d04be002863d25020c1a002c005188a331460c811d04ba078c198812f0baa31a401b91228bab33140ef841309e633ec877876b244e31aa0f1ccc5023a0974622812f03c631a427a82250e261d0c67341e3825e331408e825d188a077c20984f319f643bc3b48f5f0a2231aa097c1df085e311417d8c2b03be104c6578667195500160028c450baa077c25a85f9025e04cc51040058baa) (ReplayFast.packedGroup 6 0x6423843ff80320ffa27dc0390b8d03d627d80f4828b109c0a24447a3ce111a1c8c61f072109e600c827886230064188464d8c9a21822a7c2a50a9d1d360f98fe48e1f0a943a64483854e1c3a0c4c189090518ee067863a910f1afc51745a38032168a1fac3f52135221603580610ac3006401645558ac2155400c82e0824b08d4092488389fa3b5220fc41f151122060c193c2875315e41d446bd8d7a423a001c4f3000521fe1b0916c86874b141a1487d9e9e0b0a29ec42f2421101620284668a2b20ac2d890ff0b5a434c7a786cf058707144214291904e492c6958291058506c61e1853d04e506ae0d881ab0a2921ee189851690f3170443bd11108cd21ce71c8e4126ae358a438c2e70601005600a901c9087210c9bc486f89660f3c201847a888b00e4222486d9ba637546db8dd7102636f2435ce931d323a5c1648e908bcb17945dc832f17e121a691283ce88ff11fc1e7486789420f52432c321258a052a3fec7fd042e0c72064c02d01920b623d0c4190f423c3a1d0d2c50741218e5a0929f1651174e082804a82870ccc2e9814290c30bac1a74835906a28ca408c2ad102248ea41fc333064e296a408c34b06011ed656c832f15751c5670e825d1d09137e38a84de8f3f20fc53941438666050c534473b8f6a28e238ad37706ce0d6459244df95364e34548444985d20d321eed2252576401a11bd0170f3e40a42d7414386b2204209ed0d300de04f2097d1b707ba46dc365873b23b6112438a812f08dd04f6038823709be050c5148b07028604f426f833715f508de26f81430d9e16c411b86a08c2f185c03d485f972a0d6c5b7484f909e29020dbc361036d21766f18e031bf6370c9718de690b712ac33fc6cb0cfd137e037813d09bd215621c9348880f119c25984072371100620082e089bf050c42a8842813334f473c80f1013106ee649805b040606ec26f8049094e400c9be485988723c549be4855a7ae1b3c2d882571a52215242bc7ad0051215612b85ad1e9e4042429c333064e28f2428c36116cd103e1ac8b70800f4c74003840e909f29241ad8a3e909b048c098802c90971b0435d8b949093014c07b412d825a04840164847a6e22de41938b64908b13e4254854c9087210c5bc8333148d210e19a833914811cbe57d8a2906522bda1eec3dd0c22031236fd1ed0a2d1a862c285870dbd049663e812482870a3403886a102850fe65e8835d15a5050e2d68567028508e67238e7f1c3a39ec4098e7c82870fe411c80eb0b5a0a3464c814320610fe61fc805b047209ac075803d027a02c400c880f06a60d3c0ec869087f308e42d6859901b6391c73f83c71cf60fe473e4239904a324c037872f0b5a071429c813d00e20a34135823903d2203c1a8901126c216c436782e30fd91cbe2cc8e851cf6142c6e78d3d006639e412f86e484731cbc94290b4837700640dd81bd007e0f8204cc035013208e2420c5030bf920b6329882c8f9b185425b87cc907f2ccc1968bbe907b1ae483c483b89e649d428f48399abe387c9ab8e2c906f1b3ca1b80110a0618b241acb2906522c5a375c111026d06fe0df86ea90670b8c86c4831871617f2417c0391a31186e30d8516905b121c244842d1fcd20ae2c58d2890530b940a848279a7e37441488e48904b159c2d6482395322a341958a9090431234576481f802600748a28232903b134426e85fc88ff0f0423f83d48eff023420183c087f30f641fc877f1b95204e298807d07b2490c960480f901e204c562835f15b50a7e6138cc7053e317a40dcb1d16660cac5a748199e724d547ec48179e6e3a5a192c2e3064920560458289050e060c2c583e290270d5c1b28ace9023174c513480f86c60da41ae8bd68e3f325414b8cc68c4f351c1508ec2899b1c7c288429b8a1a189a0a1c4cd02850a3e6eb828f1c9907168d181c505360a546de480d9b9e43bc73c45cb8b960c0a405c28d1f9e202a3fac7f51b9e34f414f8e86901732548d38c269013392469f82991d2d201627984ef1d2d1ffe01c8d568ffb1d6c19047fb8eb643623fcc4eb07991fde04582888fe7187c1b847e18d3a1f823f5c4b70ae91f9e312833117962afc2a58bb08fc3150c3ad47df879e0f541dd84b289cb15b42ad875a89b3139426c857487730ee41f5426b8d2609aa3eec69506e11f56092833c8fa31d6c03d47cd8b0218b237fc01d0dfd1f0630a80c48f771b2418a47b98b160ae40ce83790d9e0f6c03d47b586522c723d9c12504a51b8695382528a03140437047af81ce049c9b147a1884616ba3cfc5af084e405a29ac5350c9a0b8237fc0130dfd185e30b861b05c11e6e3898bfc8f271144025479183f226aa3c7c49921891e2e32882e08f1311e437d478782063f9a3c0d1a90df51df670983ce8ef32fbc53f832917851d6e30e861905c11d662148403090d1d5ea1982d28eab14e4170474f88760f323a6ca6d09a63ee22c7c58f0676424c1444747810e03623a1cad706ba2f4a3a0c20103691cfe5cd832914a51cee34d86ad0b551ce63128ee08e6b1b3c2c0872b87b618b2394c16502d6012a393c37f0702074c88f472393de0d7c4ff46018c4a18020efc3530ca2077a390c7070d3a031238cc08101791c5690291e28e272efc1988a728e232f541af8bfc8e1f1414950470da19a4844182470b823615d2186c23518fa)) (q (ReplayFast.packedGroup 6 0x11b401740c785aa031c1a14291803201d442482e084b7179c23642039cf23a2469e83251d05047610a846c81db010415384c4819b03c46938a948197032c6908de10cce3742065d2191a7e190474c40a3958e2ba41ad8ad2813f0ab4017409b9a7e374472481b1013501e626a8574805f3d3c0248621005e17c43e086c925c21be408e80a3043214e42b6872a805f3d3c0248545002213649cc802f03ca4b4c02d806508be473404f9011019614e42c0920500f21ee2065c0951e9e1884051d01111121cbc4138291021e34846db91551ee9027e7a78ff704a24d745f080cb05ca16040518137061501e6a1684eb250a03341e680ed0916080c0f48afb15fa0ea4582402f80224e6426c8f4f00920054238802f202201e429c87310b020c2c902803f07c501e67a7862100220084444886d07ae0bc46e98db71ba24a547b891f2805f0054008939909b23d3c024901923de014c7fb82510f9a01d430a8693005e01e48c292ae80f34214010888910da097c6908dbd1ba2355c03c810f07361dcc37781c5013e373a0d8c25b1d2901260d891c500910f661e18dda871b0f6473f41b180920dfc0e881cf07021a4c34a8fdb25c2005400884050082141458d848307420d4c0d88ffd0e1a4d8a0d8c38d080a01241c0869716361a5428b8413002a004497084830a0a0dfc0e981cf00320fb42af846d0b6a22343a781b10dd3124c374886d1d1e220c75946e989261ba412e8a0310e522361e184008dd3124c12e86251c5910160248fdb25c210147fe830b28760c02202c38d00920ab41c086970d2a11c400a8019111a0c2c18086e908da101491d8fc10dbd101636e8727080a0bda446c38d00920dfc0e783810d2e1a542388015003200fc80c84472476145c95d846c871b012444792e100220e3467a8f4f1119223e7a7801506e61cc49578727032a1452446c011004222244458625038a454a445cde11caa352c6858e98871b004402492e127323d3c00a888b071a1c9c398438da0220064010888910da4214446838d0c4a2c1c5888b4b12b6274a446c4390bd64fac1e6438d9bc20e3474c488b8022012497093991e9e00540298ff704a206548ba92af0042280c44481c507c922266a38ddd269616ca010c02109f521f656f83f3138121b68908b3907ee4482430c34907d9216619d82d6901b34fc0188d7284e7486420341b188da15cc2b885eb0b7e17042de846708a607640e881b504e606c48b244fb9bae48647474407806a34821f2cdf50a3a4d321eccd431af2064c27d4049802201247a785730daa157c28280411b1208541ec805b0fda0b0e96982c303ca503c95387fd0eb60b8c172834300f603241de8654858741dc85382d5254e0cea0ddc337169501263f680490ae60f6402482ad0a7200642b8875b1eee014c03292d302ee0d0c20387fd011e0c2c1e6843918cd01263f6801907b201242728f770032139497b856d261a156c170824922060b0a024c01907b206ec808896b231a119c024841309be39e408783e4837700449cc801907b2014c8648be10aea1354281830306160c5c18c803f0376101c16147b99b9e492c73c47af9b9e486473c4407880e0f3404787ae880f10ec20381368f5f1ebc01640498092119a262cb1b20b50f6600a801907b201047a785051636157c29887ec87b3005400c880d0abe15cc2b887ed0eb60f64262830b06020c8c63381d9085e1ee2406c015098a1fb4421896b255e0712262d1ef098a145227dce8f1ce23acc27d8d788f7317ac21c846d0a2e164434f82728f2721b490c8e8b1d1a387c74785e19026392212dce1f04b637422e3c40d1f6916ce74a92191bb91016124840485ab47bc02991ed01960b52298c75b074114562388011203247b47fb83010616134426d84dd05ee0034a448574898b0ddc00a80190022406418588710602140c00682e306321b5425b82e10aea092491d44939d3e38a47578e5110263a9a238c0171ff51016165847087cb4e1440643d9a032124a106c4cb0a1a20e20dfc4f325720e72008c13d002a16b486985630aae09aca1b81bf041a00441d5c6cf0b6200643504325806a4dd2178c38d1d163a5470f8d3f0a16096c9a240118b5a0044135813d002a0bc43f690ff0b0e16241d583c3080a09ca178c1bf286e145486981bf0b5a00441e1943704d63d3c2b3813d092607140de80f115622a2c551938506b62a84171834e802306fca1b826b0b5a434c2ab8563027a0054008820d8e624abc2c587b90b6643fc0f083250fd9004617880190b5a158c00885b521a606fc7a7820c85e306fc2d690d31e9e158c00c82f10fda1b4c1f285b5041b21b4106838d85224862106c20d1d2a3a2c7468e1f1c923a3c27a838d0a160f64026853109890bc60df943705e2145636993188927005401f83a085e3434c43e85ac837f16b4869813d002a145439882cb20a216b417883c3027a014c03a801704d647bca1b882b00f61b3c00a90d30a2a1cc416592af21fe40649d7818b23a6101412481bd04161e4c0df4405a75e0f0c2ab85630032168c200840485e304f413591ef286e20ac03d86cf002a434c2d685150e624abc87f90191e9e0f3417887ec861307440da42f18d9e216412485a305e20c2202bd21b00ad0b6600e85e0801b15b400642c789260b1a063c0c705b111de00c847688e3) (ReplayFast.packedGroup 6 0x1a5434b801508e22c6c0e983e305e1026600191c5002201040018b1b00ea02641c0837f0e4e1a4c0e7881f06a5026600180110082005458d8021001611c411984d50baa3f6c17b83d5060a10ec7fe406587b23a547628d7f028a39d2010d44d074100460018fdb25c2002c00882b70406026c310862500ca471401040658016080c3108003056e065404f402187aa0f3c5de802111160ed460b40498e761e7a012c6150685000e032845f0c42002c0088203042a010400180250226016c0f2817707aa0f3c10883bf005e1c8415987df09660ed423e886f04ea0f740248099027501267da82f90092031c7478eb308363aaa063c0c71e79044e00580650c42080c08980258016019431082030baa481401292d3079e1314032800b0c42080c0208233004a175490292d309a2429c86480951032036e161872e804b002c03286210406010411984d509a61754902845908be0054238807516363f9c028804f012a0fb40178fb5004a04da001c00b00ca18841018041042a117c00883d5079e122c1a5828d080e036c02d8c93042205dc1df9309005e1c8415984b304ca11f423d827515e234f473c8e851d02403c001841d17f621fc5e944078016019431082030696044e11883cf0082085400a847100ea2c6c02782b30a820f6c20382f1240a179c17d834902250bc61e785410a2e0fb423f82f0880f010410a83e3246e21621a5c00b0022019431083cf04061754249920506964b4c20384c589d62ef4a169465205d101e00580111032124a1a5c0650016188410185d5240a010400a847107c6133a101c09b0bda080c1a584071a7e00cc6e844078076101a249cb77148a0ccc582442d80a2014c04a901122290d2e1a5839b0ee61dac38e86db189a147c2858dd2877f08c4159808f0a821d6c1a141518c3a4322032c00b0022124c3f681bb07aa0f3c101806508ce3e1ca1191b880cb085400583cf07aa1fb402d92d31926019421d842d098a08c40a882e5005a023c15941518ffa05441df44c58016219c1e78843098a133e2758818898b46a437d88188927002c0088019002a11c43f681bb079e080c0208b1b02960c8c18e86a505c60f8c91282b31032210a101c09b0406166c1f2cddf285e3a5a1eec4df0e6e44520ddc3dd146a06ec59743dda22e2fe21ecc25d1c36387c6af81451c590d2e6e88e8b04be472a192c86905650bc611883dc85bb401c15942c390a62d7c1968a40856300d4417429b806600dc68e42118562116410881770e0e1df2139cd79084a3aca12dcec31b02377c14d8e2a84071a2427d41b187ee2e0a089c1132449050e00a8075009e322a08ece891ae2109c73c411b938e0fdc582409f801600443fa809b09f6046c8e2809e823713ec04d85ed07ae46a48f6811b243209cc6e990c71b6d046e74b8dd11a7e3a2c0d886ae8227500437d40cd8b36032e6ef92191d2d03261e7878907a900867a680211112027e1f28a02813734542d940998b261602024c143064e3a247368e790e963a02017c835107e2ee419687da801701240178a750a8a0044005805b00ca079464980990c52140c2f885e70c5612dc04d801902ee160428480f70aee1a7c1a4809f280e032426f8e791d0a39ec73f8d3d1c3a00d408940c9a6121c545788143018e43e204fc019051a404415687af09be09ec384409b809202642f8801100160794314862b096e140c032805b08b2117c0178a75042e1604092851327e2026c153821702ee0a3427d85b30f5e027c17e92f310ca47b486b84df15e2050c063c3f115a1027e180840d0696137c578825f02860fc40658be48137085c16182d48133002c9698c9303ca019402d804908be00bc53a86f9240a026c10a8505054e05dc1a9809f012a03dc08e84e10c1e046c04c82f92671026606d83050b9a0bb47da802d019201dc1e182030131027e02486f9005e026c153800b19260d4c10a817725a6019402d80db08b2117c53a82d50c2a1f041a1935d018e01dc979840d07863ed407880a30131026e0058049240a4fc464980db08be00bc53a828d0c42004427d809f202203dc2678573013608640bb846d0f5e4aec26f409b9116026c3c982f108420f6204fc00b00ca012422f802f042e05dc9b6400b8092116422f802f14ea18840088019002a11c400586290a0617c42f38fe7013e01041538b1b05fe0bec432825b01ee1a7c1a4834f019a21b47478eaf1d56388c738824989e616ec16e40cd819a0836076825d1d6d03b66af8e1f083a3892066c20d0e29027e024800b0c56179c2818019005e0a3400884fb013e14e42c080cd202203dc1a4886c819b005491e90190a2a04941248810819737446ec841d1aad002e024920500160c9407b8b1b20320c2a005c049240a005400c845f005e29d431080110b6a138426a860f0e5603140658041054e2c6ca2180ed0c9a14c4028804f07da002c7fe8305107217347da849307860332249c2390407083426f400b8c9a16d400582f91e8a080c202849310da3a3c7578eb30842220a249c20d0926097474a84211d89124e70f84211c5910167138ebd1d821804739420d8bae20fc1968bb8801716d41828839037a17341e18fb50926083412e886d00163aca065c5b500924814238801508be00bc14686210196101401f8ffd07c6424c91d4405860e17347da43258032))) (q (q (ReplayFast.packedGroup 6 0x18ae1988337177118a61b290588c1f28541948a9e8b97172c4d345d386ca2d82196c5d306660cb45d745d394c60c9c52a45cba47e276a2ddc9b507e62a922d9ce891d0e196474144bf8b9612fa2d7c6b90f35164e9258d20853336046b382991a3515e6747856fa496375a2a4c9a713ce0cc44eb4541812e04ae0958abb14360cc456c45319f160e6a294c36906c61e6a28fc9db13ce0cdc4d3451587e62bf2284c46703a246c227dcb85148513661af8365179d09b657f8b431652273c1368b34851702ec14544cf83fa07cc4d244c586d20d7c54742d985b229cc1af8a62875b0eb420444bf860648c4185449381b20442242c047271111c6423937a885b272c4e943bb84e21d321d8c75b06450c26a4c8a9285b30d941ab8a6885ab1d6c18f42919d2e39e41508d3e84b7141c7dc424988020bda101cff5061505663088158836315242d041ab812e31420acc60f0b45050e1a483e682270fdc4e940cd869e0d4413f866880eb137c57880cd0a3a01d206dc49b0932208203ac07517aa0d845fe40cba4a219a41a6400782b246e422a800680f3138403c40a38196028c5f9836117a1033626f8af10a3a2b32065c0a306ce0d645ee40b38c6627da058c0cb07e20fdc5024095812a1d22052c57b0af22aca04ac3f1022501d65668ad880b719c43358010809317ac170402f82ea11ca012c3f316e500860ec8308802b100c244400583620fdc53b4003802a0014010800301d60e1a010c015000602cc001801501d203ac0028621007a008422f8025026e4d1c5e48111197631f46568cc304923292012c00508be005400180e901d6016c058803d08b201242ea8233081613543c38fb5014a00940174049800604f4310803d01262e5c80880750c5618a42f985f10fd6096c052802501b644542a4804880eb000c0498b9701d203ac01e8019060e10043414021804200560028a750029009e2cd8d80802b0054002845f000600f42388027017604da013c0b1000600f403a8051000a025400a90d308b2117c02784710032009c7fa82a504621c841dd80cd0bce490417d8861098a00bc0768eb704ba137c1a78f730d3e0a42066c305081a080a013c01521a60a34001803d00ea001427d81430b6603342164015800600f403a804f0162001422f8459002a0b6434d86ad18fa330c65b83ed0b62133a00ac003007a01d40288095002a462c23881ab0baa08cc90286f909aa1bfc387802723560bda0d5c003007a01d4028809505aa00548c5809320222e5c0d58027081a0c2c2f88049005e12649cb42d5802a000c9dd918a8163000c01e805300ea02cc0028003007a014c03a80e901d604f48f7821708be11641d891ed05aa3fdc8d4808309a2136c26e802d05121e1c2008183097e1bc4058848507963fac25944859fd650c21d8c003007a014c03a80e901d6085c1d8868288ff504423340cb94260fcc6054005819600148e287ec8197032c00c8003000a03a4075805b007a0ddc08886828197032c8e28004880b055c22944018202174a065c005000602cc002805b01961fb2164d33b0e863702065c0270032000c01e82e50d05009e18285d5060100860588002800b009c2008003007a01d41b982d9000a434c7fe8413051a013c0298015003210f4218843b01963fd401082f90e4e08c4340837f070210140e786950d261a5c36f84850b9e0fb417084c509b214a434c85150f2a3a3c2cd8e9481970a342d984fb0286032c2cd886b2432376c6f082c91bb110060138003007a00547ed80bd07021a5403a80530d2e145c349837f039e506414692e1009e00641f6847f1fea153c118835309260f2c26284d90a12104c20085290a2a3a3c74a84cf1c3d145627c83970eda21143e585510cbe3ab42cd8ebc8a13014c02883230e1a21da26cceb11d8638ac267c25d10d9131673f871510d9124e001803d00ea013c1f680530a2e01441918019078a150c17085b5092610e443c4493860a1ba48668fb488ff404423ec86d09f506367518e2d1caa204c7544143879211f2013c027000600f403a805300a206340028ffd02860be418e87ec8287000c0c682d9051a434c21d814308fb0f1c23e418d86ee1fb2002c03d034e06b40024027831a124c013414389f616cc065859b0375009e3f680150006462c0ea81ab007a01d4027805300a200643ec8323231a009ca07943708ce050c1f6841308fe3fd4a5884c51d6239fc726829710851316501886d108606ec19a871507ee1c8a249c0030176082a203c5a30b0e145a0c6c003007a01d4029818d0fda463423343bb8176000a0c6c4550fda104c001803d00ea013c029805108e2005400c8377063a0c8c670804b05c61a94a1b83ed0dfe11fc7fa82fb0e1e101c05e818d046214c41dd87e0880f11c40d5840688ff404443690f31d1d11f6146805307960aa43c94237846e16bc21287a088171aa434d862c880f06048bf43e38a0612dc335857487bb35cc20a8d7a87b3373c7b28e78877f1b24316434ba5ba0e2a178cae507ee26f2161cb3f07ee273a14dc3b5274509d623c840a8423203401c80351a35080e7da802e83cb0ceca0741b193620fc44d641458362277a089c3f71401031e2b7872a813f00ec14d409b8d921caa04cc6c90cf900461bb87d080170f8434240038006002c008804101320e048e2837f0566) (ReplayFast.packedGroup 6 0x186c17b4153825609e40448467000e141411483cd0a6e15d40a783910456114c0a9813704ed04ae13c822b0112119c003812b08a2113c9b2850504524c2c182931d05ee12949cc412b800e022413c83c3091608a4233854523724fd409543898e4621f219ecaeb093612344df430d9ba6492c74542f78c7a14e495542f384ae15e213cc0070112214a095d30904fe37ac09589a901fe025c86e83632932354c5f4427781e204aa0bdc61f08fe31ec0bd40898112115413b83cd04f210c417c8505045214dc2ba815780322c6c0ab4279860a10fc084926b077a221213bc22b0a0a08a4003930909160f0c21d84ab060a1b5424182771bd604ac4d480ff0a52437213bd2cd00f24e642a2801905c60c34172883904722bc4423880f29361532044c455000e082c185830310aa049c1e6826300c2221411a808d011231f40258317092d087e80a83891d05064622a8305087e042493585cd0d0a0bdc122817b848e1d620abc55b0ada46840a7851705e61762003cfdb000d00ce019821e800f000c00391a504ee05ec2338019067a0f1c054815707a210140c88305086e053c92f8278886f141403c848308ee1bb443f4405867a02a4202830502462212202c33d193200640bd8467000e469405487f304ee0f4428283c70c7a10dc0a78404886f151400c807902860ea21e8c09306160c0c0d381ad0246200c0f3419186f200641e88190875337ac13f8436867b001c0de833d05f214147a08277075211dc8d091931a6a371a23bd39900f211da1d4c17b08ce001c0de82f91f0e3d0413b8545075246846f5827f07da10de4d480ff03fa256ca4c8b9f149e2e9a1d4c277000e1414934433d800e06f40918f4904ee05ec233833d029e2214229851b086d0cf69cc807904c60184442851b08fe18ea13fc9a907ee03fa003c00309621b5413b80792732129c1e483c3091605ec2338019000e141424192cd112e09fc0918885012226a407f80bf09ad09fe2418505272246ac00c84670daa4e64966889700f2063c2a2874b060a0fac31e82f701de007c8d981d508ee1ac47da864b04720ea461785d6800f006418583032466048c0d781a904fe001c19e826284ff06bc091888d07a20bdc384827f0f6909de13b8002897f3e1c3f64279a63a114a13bc17b0032157c2b88467072208a405d857306063f6c36a82770d523d047a484530c7a173413c881084ef4ef411481a9035e048c0988467017615cc36a82630abe15c41c88229046a31f431c802d055a09dc13d84bf0fa905ee22a92c7017604cc1e384ad087e00640bd925f24d60c12325cd830c963a620bdc133273201e40bd81cf09ef0c2c182850509ee49aa3f0ced92496379a3bec7e107b206643be4389871212742488c1a913733cc7554411878e005c99b417b837205ec0c08410913303e422945098ffa3e1c0ec8508912f3e1c186918c8e731ce476f486b90d637b244ac53925aa440a31dc63b06050a3e1478e7e912715ec26790f8912304247da44cf83f2133a447c2cf2509223611f918c89e31894278488989ba186496b487f83820cec6e3487990220ab2226c44d1cfd21de10080a7236621ce034860a90df1d6c1708349048e145a435c6251bd114d629a835290d32af4573832b15a5219e0a6879f8eb60e4a13bc2770f3d18ee17b863b04a90cbe19a832f13d5218e1148853861600fc9b64849848e098a423d333264627cc1ac89c4907f16441f3409182fa0242212c4251cfd165e1f78596849709cc75640cb8c9a032c12582e0884b35e47598ead106a1094574478387de1e0a41cc0d106920faa41aceb30cba3ab2417c3e707d2015497e438993862b64577838915c120b61a28254904747540014821879a1bec156481f81a20fb2408c5390fb2487417b480d9aae492c6b947eb9af23aac20e8e8e8fc3376c7b28e928fbf01ac442827705a10ee601680d107711cbe39789fa8fb309ec17488848857034421583e88fa301c43e6c06f00050c466ab920d1ae50bd618882f505a110ce21992108f6b04c40ab870c8f4307f4570949915dd0b460e082d08f3f0904016460d969e127454c44bb8c1a12ea3cac4df0f5d105e7488e99082e3a4a20cd39708324e6a3c9c70d00251e2603a8eb68f070fa41f380d526d51df66908f651a7d1d2e0ed81d303690b4e169831105a21a9434f81c101fa3e323a4cb43167e273c59493df15291d0e0e08dc68e77376c4d98e928e5f0fc41fb89f48b2f09349c1805507d5047e256811e814b029487c44e98b2e01ea068c0d109d1053e34a814e8e470fc44dd470d835e06a40254597824a165a384c1a90262012c04881568e0f37f420d8e008de31c1c3788def1bed1c1e7088e051be11726932931d069e0d342e4919a8dff14742d0401380264fa2378c421082a382a377c7830a211ba67308ecd1df64b8c78146a98d3a1a94354861687532fc460983a9180518f631e90cc8dbf0b8c419869d069d15365bf8b7306b62da223fcf8708aa11fa298c5310a9910a621484888d133ed42f246838d06208a2f2c5e510c51a160c5940105d220b2341c7b5066a0c9c560454783fa151a33dc52d0a563962334ce1f0a223a2a333c2f30cf511c640c84708b1b1d6c8654087810e163200bc01721b5196605b80a9029105960b28641875e459a319c331175d18b65e2832917e1)) (q (ReplayFast.packedGroup 6 0x1012088c379059a0b3c3ef81110246082a0bdc07501fa00640d780f9020211b42de85c10abe16040c4837f03a24d8a080c24304c503e60d7807300ea03f400c80f908da170c180855f0b0206bc0c4850304c601840358255015e02ac28492f281f306bc03a8263046a31f40c4806b00c2093c080830101f202ec1e3820b107e104207cc075035e093c07e8189103a157c080830104c608d463e851309ba0ab407c8123110a09ec28d8655027503e60d780fd031201840358075049e006428181010602098c11a8c7d04ae0a341058137082203e40bd83b507861cec06d849b0ef90406131823518fa091c289806109ba204415680bb078e087c105883f0202041425c424f835e01d40c480fd0a0629d47ed91d506fe17f440e8c6703a24a9c180801304aa098a0d7c1af049e03f40c480750a060a342fe881d18ce16fc18087ef058e0c4495281291fee40443ca4311831203f42818c6706220f667c38466862303f428180750312093c2fe881d18ce0c043f682c79fb647541bf872700260744370424f835e01d40c4856b01fa140c2e8828d0a8a17f440e8c6711120c04127901106221ebc2f287ed1036451c094845b0d6e137c341940106ce2cb45988b1516564f3430382c686230a347ed91d506fe4bcc0e792bb24760f1c13b847c846f39e46b884231d0501d603a84650452000a0adc789014501d615380fd0a0606242fe864d0ad608a440e921105fe0aac00c81a90006017c952815b00ea094c38a8749047235c434183c31fd106a61148822831303f42f584130ad6140c1468019085e10f421c842904ae08a418081a90ea602e41e38189046e0c441ec873b032e04aa0d4c2290a060ab418483cd04c61f6404781a88853118400142378fd637120efc81d242210a207ec5730ad603f20adc2010252077a07ec0fd000e11840ad407580ea2bc442383f71d5d056e0ad8483089e0c2a0adc0fd000e116c8ea84310ae20064227806906160c147fa840d10ee114c11b815a88a70c142068019078612cc0c492651f6a02540518e7e889f03f421fc16d000d106e75a841b1d8110c607e8073000d03f622f80fc8353090c91d40fd8ae603f49de830b1fea0c140d48019086229d422c8465081a08dc0de874901e22b4c1998a1e81fb06a407e81af88ca000a07ec019045201cc37c920508b20c0c03580fd081a4d1c05d881f190220820d4c46500064ef4232800308ca1164902840b10c60f0c1e48229035e06a413182ad00c20f9c21b870d092e0c5c181443785961d1a218c5650ab20f6c81d4425a88a0c2a048c74b0121088627a82210a4510469798493026d002e0de8f410246002a063c55d0cea031a202c85d0fc2486437442ed84320bb2052c0a509fd0f4612e84f0877b006442c4139803204e21d8c0190b4d0ea606a83e8871302a485c435d8b22186a1a6c6bb27910a7e405829e868b14ec447431b84361a9a184c2190ea90bde10c847a85e720dc2d642ed8b1e4bfa0f5c21b0d21066e0cd84e281b7036c933417b990e05ec41741df836a46cc0be887283330bac066419189222d220c4c14307d20bb4068417b8abe0ec4057824708d9056e07882f10849029619b8e5e81031cfc5d1400781024b84040817b000e0294001822905e609e40958a0301620da474481578c4a3a12093c3811be60dfa052c08102f602947fa815705ee001c2a2837f03d6049c73f8d4303323ab2052c15705ee05ec24185050102001c2a2838104520dfc3598693273215d40e781d30a6e077c24384771cfe3ab441a8bdf02b60d74052415782f6020400383c902ae000a093c1270321055e24181530a0a1514114837f2732073c0e981df08ee055a0a9c1531cfd055e0c48e7f02ae0d840ad42f782f6020400182f38a0a08a413b85370ae909de1c0837f0d2e477a052c4cf04ee1e947db80a515be2adc9728aca84f348546fa4277899e130a0c4caad11262a720bdc0030102001c12b92e107020dfc34b81d307da0bcc09580b102f60da43dc417b81024b84185830307021a5434b837f03a2074c1f682f3000e04ac058827700f24e645018df506160c0c07e825704c60624030888506c218ec0ca817a84ef03f42af85710726087e131806100d6221441683450156137443c4127824e133c19c8a23293228720c8c309152d062639c924b10d505ee1fb89d882b72d6c4498b9282af2d444498b6c82a7350c14a8e4c824f1e844e140818102000a044c357158d020604483c70792001c00c8127045214149f6822b01024bcc0a98089024e08a400393ed00fe0f24282817b0a9e371c0408467190e15148dc83a8810302240938229000e4fb404083c90a0a05ec00b877b0456082c00c845502ae06240ad83af0d361a8c33e807908210626218845501020f1c1e48377075e0c1427b81910636145a0abc089024e0f2421f82f90112049c114800727da02042a7834d0792062464383c70a8a2c6c0ab8239043e203c2a68847026b1afc87441278112001c0938863002e4ad41854127824e10c4185412788aa02241e48007087e04d4093916700fe1c643bd809304160c0c4018641092e0c5c1314127824e02ac442417ba3424b320a9c467060a4c7485890cd02f64632095c87d07ee0e22044c27904561414114808908ce001c09583cd0a6e0e442ba91a102a64d942828b1b060a) (q (ReplayFast.packedGroup 6 0x7f40368aad013a2ac424387ab1eb2028454e91e50ece2a8a050c06d155a01c450a80a106f2046454f8071142a01bc4da81fd013a2ac424387a70fc61ae40368aad026a0cac55791e30a8a05640388a150d9e2ac409a807b207618bc2e884630ae2198208cc071142a01bc4da81fd013a2ac424387b10eca04bc0fb8aaf0c2a04620fbc12f154601c450a806f136a07f404e8ab1090e1ec43b287a51f6e01b45568335151607dc54e80c104d22a8436f896b04ca084e11a82c083ef08fc0fb81c300ce0702097c071142a01b48f28aac813b01b45568071142a0274050d1e515450276050809d1516084c3d283350f3a123455740a1813a2a2c0388a15153e443c1938aa2813b01c450a806d155a479455182130f563d6403789b5013a1d9c54e409d825e2abc0388a1523ca2a8c365813506562a7c04e86190c3a15542d5406d868e01b41678aaf00e2285403789b503fa47c43d587d70f4a21d41fa8aa30a520cac54f854f029a0d0412c93b30b422a742e885450142495434a861d0ccd0d065508aa306562a7c1b58fb70d8601c450a806f136a188c1d88a9d0af63f141a087b687eb01b4038910f14290d1e03682cf155e01c450a8a8b066a443c551406d87ea2a7c5588071142a01bc4da81fd23e21ec43b287a51f6e1b0c0368aa90c3e463408c8235068e135c04e868f0b4d0d1e55883f5153e01c450a806d155248a4550863700de26d40fe91f10f621d9430f8119040e3e1c16d8377059e2abc3d587d70f4a1d445458fc70dfe14749d985d7153a196c55280d7068e05c47b4406d859e2abc3028ab1059e2abc0388a1500de26d40368a8b0a3a4ecc2ed846e80db0fd454f8ab1059e2abc0388a1500de26d40fe91f10f4e1f8c3d286c308c22a9c26784d7154601b4550854f80e2285403789b51f9225ac11f8a9c89af06548b784d715410fd616783f5155d135e2a791e888df118455343f580e2285419591d515450b3e0388a1500de26d40fe91f10f621d943d2879d0f0a1ea43cc84d7153e157c5518463059e2ac41348aa108de2a9c2678ab100e2285403789b50b4a006c1fd8aab21be0e9c1fa855d15490b3e0388a1500de26d40fe91f10f621d943d2879d09ae2a7c2318aa70f521e642f8845d1552006c5558647059d157e0388c591429135e0388a150c2a123462c8118891b01c450a81350f76118c3248647154e2a84555848d204a11be22e8aa882332a8c0388a1500de26d4558826910662a82038c13509ae11bc55781190c2a4574038411982ba04643078aa2823311bc53a8aae80e307e408c8aad00e226d41fb91f10f563d642af8a9c88df11bc1988a9e88df135c08c8aad00e226d41fb90fb066e2a8c3d58f5903f245bc237407180e2135e54584d706662a8a26bc119155a159455886b903f204d42c787cd136a0fdc2c88aa501ae0fac7a983a7155646ec31a8a7d0392135a2c8c5650b25163e2e38aaf153a163c8e689b48b1f04645568565156244bc2c74119826a04622b8c4cf154d15960ae92e115460cdc30787c1155d11be7aa8a9c826b04d42378465155d11be09a856500de16ec5528591136904d650a813508de2aba09ac571155a162409a8aa48ae315c44da83f70b2216522ebc6c307e2425435e456587ae1624556856507ee26d40378a150ae311bc03885c7155d15962b28595136a01bc2b88a148b8f0ce45454565955e15944da806f08de28522b2caaf155a15942328a148b2b2a942ca8a9d018207f437992528b2307f42c88ff28b4f1fc454e45919eb21eac929446f8b222ab409e858908de26d4552859395621ae487445918aca26d40388a8b06664734551458f88be2a9a2b8c697066e3efc55145658d864ed43d58f590abe2a742ca90e91549157e1fb81f91ea911be0fc8875027a16242c28587136a16ec55280c3026a2abc23780e51eb21eac96784bc826b04f409a89b48ab304f42dd85890ab228542308aa70abe122c24684cf1556159c9c791708abf1194557845b155211845538589027a26d40fe88070f4a1e74a1e8ab128be15761d383b5155618d489f438b87161caa2acc13d0b76162408cd0ff1546046419b8aae8a9f15ec54e42b1813e0ac224bc20b092d12d67ad80e085970b2c02b4149843205241448287038212d22a6c5df0c7914ee25881bc81b3013c06c410b83b6042a0dfc4cb037d12de9cc92a1096d037606e8df88a6b008c17492ae8a534d0c5514513a56e2dda228c4510f0d142632e86991d8d13fe75f865b1d8113de4288b7a847b143411e4151863a054486c419183222a6227ac2e9110113c6757825d1c4513a61878b12818f19dc06344e3881a0c1a267c49b09322ac2261d23721da0d2225bc0190a69124e2488c7287c71a7434983e2880b07fc202410b83c2042c06844878d72130a23fc88b084e209a087c10f1ba213d474a447d9bba43c474a447b9d3243c46f0446d9a82351c3738d3e88a7164c69f444f8a6e0f9a218c72f07ee2f9a202c1fd0f210c4674990f11bb50b3e2528098858f108420a8eba849f0da441e421f8a0620c20d7ca5914d5062634e886482f712dc27441119d5e097c6eb40fd8b8e0c1a03ac57300e903e6092825480eb06bc039817b00ea03f400c81af01f2040423685c3060216fc2de85c10abe16049db837904ae15ac14686d500f6044415683c704fe) (ReplayFast.packedGroup 6 0xf540a284ad06e90aee12b800323aa43347da84610bc909ee12b8003023e05b4032422394160fdc60941058326047c0208257000601bc00c8223043a019402f827b02de059c1d784b9020a00b213dc00300de08748ea800300be0064215846108ca04247da81c30bc9088e12b8003044601bc03a83248447010408f8257000605b4032806f00320ba402f807504f600b208fc2870082095c0018507283e475411182bb06e61c5412b800309e201bc23285fd023e0dd657883f7108d0dce12b800300de0104a0f828705fe141c8ea82230bf217c403a82bb09e2116c1b99225056613c412b800300de00641e293112262145c17093f7076e4e8c106809486e700640a182f594060cd421842bb8576088c28380190d3a1a7c328851705c10aee12b80030032010417a94068447095c00182fb0e2a0104a0f91d505fe0a1c00c85bf0b82179c2f585e90576088c95d82f580be19e2111c00323aa056c02f822285771c3c1a780bb02b50a7e22d840c850f010412b800300de16b403a9388844708041ff420fa35213ac17a41dd803218544b59493230a091c2f985e70f1507560c982868373180c8408c2c836b06d43158a5b06561f6a0dac62d150106be12b882b2021029605281af14f1064e63e837503aa07741bb8373195a330c0c98803184e2e5c652820f0abe0c3c6218c95036a15546658ca9067e2ebc1148b5d0e3e0d8c1b28ab9176a19dc0dc41b58326309c2af8c9518fa200c652830f198609745cb86ad0d360ddc1bc83730f9a3fd42748b15161627242d5833f0576135c58c419384460efc66582ff18fa088c1df8ccb05f6064c0498cc304ba07540ee81b5053e08a420d43bf844632b401a8cc309e631f430083d1194a1f0c90782f90ee212341ce41938446330c63e828d0326332c1df860105f232920c9c223012631f41ba81d503ba0ddc1b982fb05fe32940da8ca903260c3c55d835715710efe0498cc306ea07540ee83731996102c31281b5077d0a7e04981d503ba1572111ccad006a024c6618c7d04ba317c14f82230e361dc499f455f81261b5a2aec1b500da064e0c98c428ab30174033802c8aab109c0f144e998fa0dd41bb825d09d1153e29682c08a6b19b4339812483ef159c0fb453384ca0aca298c13d00de28d21a2c4f90689064e0c98ca88a532ef427594010f0112a62549248892b35c414b8d6688931374952825282cb083c0b243d387a6219a023c495008d01c615580708307060c224443780aa10da290c043017a06b410785c4885700f421540cd8032033202dc50300b50e2e2c486cf07151476377929488eb11d43cb91c884f709ec159450984523f02143c087050d13fe01185351fd64aba277c1fd0c61135e36290c2899f1bf41e4874a892f140c03a8574823306f408c448d9886107465d44518b82114218bc1330876459c04283cb08aa12341078165087a158c2ab916700fe010c3bd8719043a006410783032832082c24b86410eb60b9c18b82d4891b117c099843b22ce02141e5820f02ca118e21e800685ab158c43d85a2843b083c021821d08c6005c0b2813708be087423180170086083c0b281370876459c042807f0ef61c6417c82ff0032409c13083cb045a1154003855728320b5424b44778b66142427f446f82aa0c72128c4d1045a0942231c1a7024606b400c820f0152079a223c43101620d9413c42d985b2213a10ec2290439105e7418e73067e393a1fac1b30d01032e7b980cb12d5087600180ab0032017c096420f8126087462f83f5078a33c44018cad041e0f246548ccb194a32546638cb309fa0cfc32d85b687eb32b410783f5082e317c6658cbf084218fa20bccbf0126200c10786a30d3619f46788c7d06ea0ddc6658ca5192a32a4187833f0cba2ed21fac25702da000a107c2ff082e0fd4107812905fa106e63e837506ee0dcc6528ca9061e4e0458a441780060fd663e823504c50efe80a8ca886d71f4403a4347848e16321a2c19720a90d06022830a85eb0f9c1a283e885db103475542eb975a30544ad8a0c85af13f42f142d3a4aa1d6a167c0750e41093e24e824e82d700fc0b6936482cb05ac0b242c78c2a0efa0b2c06f02c90b0627c853084b313bc29087c91f21090631b836128a107de95f9208838329fc4d78c7514a106667478eb11af23a9401c8fde82b3056405d939505fe14ea0acc5732939052e20b82c7083504d61318002825f095c0014119838a03c403640ad8b3614c204ec0a90295011e0ba9022803f007c3ab858b0a0a027400c833b0bd21a7c34b867d096212ac29986a522f201c41bc80ad008e0be416985cf0fee0d143948bc8815b195c2f483050b9a3ed404a80a19d1e3acc44d8d42803f0104282801906f24e2417a801f0d2e1a7c19d809d068a17a4175867d1fd6033425581d9060a01743c9401f8a0a0bd422385350a0a0bd422381831fd6120c00f801904d60332038c50500323fd402280a100e250a429c80830c9204bc05693ed07920bb408c412f8482090c0cc82e0814301147fa8505013a320c050813d27da0f241308119888e1bb416b40a18a0a027464180450aea11dc5f083c903a60704a2e93ec813b162c966407194f60f24282801900e20cec2f491a080e301146418dc70e861bb49f6406d80e2285403789b500da15641fb8aac80db01c450a806f136a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc0ac85f100fe006483181ad034e010c025809d1bd501fe005801d02aa19dc00c81db03a61bf403f812303cd033e00e81550cee006408080cf01a6213437e41018016040400e81550a0600641068dc68017006400e81550cee140c0de8f4906aa080c17e80af02b2418c2f881311bd61ff418e8537048a002a07cc26300a603e2101c01d02aa19dc10181bc815f00740aa8677015e06f40e2820385fa055400e85030cd619c40ac801923262254101807b041b17a419d42038a72140c35285bd041a0c22057c203003a055400c84e5015202dc1d080af0019080e101801d036604043e89063051e17c413f42038ace05520fbce690dfa0172080c01d02aa140c64c94292326170c080830882ab00742fc9197241212c400c913103ee080c63d815502b212c489892f7232e45748fc801d0bee006473483930c8a150c04282af816e0dc2127cd8108463afa101c01d0be2080c8318159036637aa101c1f7096244c400e85f10366418c10184b1226200742f89197036605643e89063049e0bec729827f22ba4bdc8fc424f896244c48cb81b302b200743e89063232609fc8ae832123f239a417f8e52840739fc7d082ff05f639a49d08321036907de25883d4807717a42fb8348806f00dc3ff8dd0806f00ec01b8d72836712c41aa401d896200720a7c39108cd007634087d1036600741aa814f018a001a0d9c6cb18b649ea00ec01d003206cc09482010e820c2c8d9817d0082182a0d9c1f70fa20064a0981b1000d0266094853a803b00743e88203043a06cc09183f502520c0c32180990cfa1b2c003420386163fd4a09401d803200740ed81d3016e495c03f81b3109a053c02a83a0803b00740218340803b006400e83e1013a0ba40258681035a080a0aac0a9109900763e8801d02aa0ba43408ff5061602ec290421988320f749cb401f803e3d3a102c2d1259a04ec67a41d789fa32347ff876b09961efa0d8c59f0189031e06385f10327053c062406784520aba02ec01900ce01740b140e183ae2e840d88a5106522e6407087c1175a064c5aa83650409064e07081b114a2075c5d0832917321f045d68333161a04145ce87d113d209a43b187ad032607d42434205840a2ea40eb8ba10fa208644f4420581c206c452881d717420ca45cc861506662c340ce903b0d42179c1028b5523c608a44248398840b075c5d080e1036229441948b990f822eb435d86cf033a1a8418a862f0c2a40ec2e887d113d20d941ef875f0fc6198c2a2938e83af29d407041938362294407087d113d206741028ba106520ccc5cc8b0d07ee0fcc0eb8ba9174a155c2b1819310dd08163e889e9036229440fa80e1033a1b441fb83f317522e940eb85890a8a01d42ab85630ace2d541ed8bad00f618bc12790471569075e07087d113d20fdc1f98ba9057a2e920d8c46501c303840d88a5081c303845d5819d066e0ce41988ba1161a2e64369912903ae493c0e8879e836303840d891e5174106c65d58335036103860708ba117560cdc19a8a51036301cc586411fa54a1b7c0cd883281c32ea45d587d113d2475452881f5276a038403a833906623f6c5868b99156a08a40ca92e1173a2eb424e811e81c32ea48ea8a510fa227a49da87ab0fae3d643d387e307ee2eac5aa8331173206545ce80e1156a418c5d681b106be18dc312820481c3025c07043bf86ca4d0a1dec33314fd02261bd8b6b06c602221d7c6fb05650eb62f4800c871737ac2a089a8841b090c10643798b1245c20c9c193071509260c9824886ef064c228437583261baa0bdc19302f5087e0c9821e86e7064c208434b83261e4a192c19307590ba60c986f685a7064c20042d183260f8a15dc19306950aa60c98616850f064c3d9428383261c2a09dc193027509ee0c983ae8207064c08141e78326079a03dc19300f5012e0c9804a84673d3413c421987ee4d0a0adc1750925052626c8bd906ae2faa05cc0b900be020c10c812c8173119405c401589660f1400a40b980e60524119881d054a020c05c830123aa056c0328ff700a60c641a1415b81060a9415482190b5a017c01682e90212056c3dc423381760526037808321a2052206dc0db0922126c24e8c10829301bc041918b08ca3e246328083016e052484982e90bfa141c180422f85b617440868304841b4f4c1de400d83260032104c80f0411007e130801e841301b40f5c40f09ed032e152822f0462085417180ca83ab377414e8ec2823f1e9c38187a50ea2047c87b41218242098a0e1c5e90bee0b820b4c075055d058e0c982010d550486153801e823f1c5c882410584520772043d1a909d5019680882570006119412b8003008204148bc806f00ca507c411807509e216b417a40658082095c001810500be021c032917900de047c7c7837308c20254278411f8082095c001810500be021c032917900de00646c4811f005a0424230820d09e216b404a411f8326000c04580cf0505021e0c9801902c605a4090812d010e0b42082c257000611940c9810504f6095c001816f008208cc269816703aa47549c4806f023e0b8c23883af03d64fb40278208823f064c08f810504f6095c17c800302de010411984d302ce07541b99389050e006415d90cb03860b4c19283af0c150c9612b800323aa1c5440c832486e7104c2a68fb4864b095c001806f09e2) (ReplayFast.packedGroup 6 0x1c464c82d11bd60d3c2268365175d04b655e8cf506aa0082078c7450bea29d45dc85d3178d03560868eb30496078a02dc7d11635003697085e9190e002c338866b0cee15b42ad801906920b840068861028601ec02d82a901aa0f1c1da861100ca17e4192812d01e20864434412d80320bfc096827f0af101ee335807a82bf0e041bf869503a20c82092c05f00d219e2050c8910609026e3e886770ab615b42b3809b01420b1c1e98006814315b42ad866f003219d404d801109ca159c3e886770142432c9028006814315b42ad866f003219d404d85730cee0494170930d090a0b9c182409b830e443c25883c9078612ac25285670ada156c2b987d1003219d433786770916195c04d82a9064a02841f3843102be403a04dc187079212ac25286770cae026c6a18eb31d1e33cc755931d071a116c21a409b8aee061c88783c30ace1f4424585450136064c0398621228e3c1405a419384ae0cd403285970861026e0c3910f0786159c2b6855b0fa2006433b809b0326280c12b859700c9064e04d80730226451a0c3c5670ada156c3e880190cee026c003415f825609e41b1843081d3071c0af8c4a80b3016407482d282f317bc0c94157808251020a7ca45134e49dc51d408981120fe2099c1e91f7902d6216832f0169048e5e4840d060904863498c80816b274c4fe832713d901ee338807a814b006426884db068d021e104818725760b84140911c804b46541149439016a0dc2010d0d32256008409e83ab0a3e000c04083b1014a2d4c06080a5027a44ac1d580210a3e002c043812101260094425833705b2430a012c121012650dc05280030102002c89583ab010e0ec42d69103027a008428f801916f61ad4277802507120aba090c5ad0756020400185570ac64b1c0a740a58b5a151409e912b0756008428f80030102002c04383b10032291c5ca8b7916b22dbc42f81f50d764e9c06086370ec61d7488087ad091650dc135916302f23c445c684fb218204cc2ab8563078e31fc3cf403d884e3a52010c03d00423a2401e8157014900f601080a50006020404383b10242048c1398295262608ac00c803c82933b1c3128ec28247440c8fc93130c4e0a843128ec6814b021c1d5912b0016029416c820d0e210296001808100420294090c263048e0c0c17385a30b59029605280030042095c2cc8e891d0a35c424087c30ee23e1473c40a58756020409982f907b1021e040826b25950206001813d04d616b40408087212646ac2d182430241021e0408249075644ac09e84050b5a15146f589a90042000c00591750eae029412183f30b463acc75786250292021c3cd835f0c6e3d9c3c790c517ea06d424592d0810f0eac895813d13520fcc3274081875644ac09e84050b5a155c1358deb1352008400182570032020409180a5010e440c1c491ad109a095412285991ca239546b384810f861dc47c28e4884ab095413382739ca2189472a4255a62a0cdc3194087a356021c2d441238102030400581231bd60fcc2c18eb31d5e189412a91ab1f76099464c82c5258e1a1c39e81b505f21eb413984c084ab02046f59103048a3932124c3ab225616b42b18deb027a26a401080190b1616241898081014a424c1f992e91d663abc7268625048b099c0a4ca6717a9048e36385ae804316b401083ab225604f428189a90292002c2d886b3024643a40528245099e10949f983c7258d091626793f3078e0f0c4aa412380420eac895813d135237ac0a480030032002c17f8133024604c4131881d00a6095442683b919061a1c048c3f3014900861d5802102660bf41ec403d815250dc1b8402180060084131801906020c64048803d01520dc2048c0210006098c4388247003202449f585ac8123000c010830105c60ec41d5800b01220a149638f888123008418082e50006024444240218042476c30e86190b4508361b28357066e2f8a010c00305f608ac1908865015200820a4c14902a700642f585fb062505262c5800307561a7c34b8153041a05242c5800307561a7c34b912b001603e40da850724220862106c00307561614005820d108216b20a9c2ff05fa0f6407c41498916161c2c285890b16000c1d5912b027a0064005824505c2424c10682851bd626a42d683c902a60fcc1778149201d091628185ac841b13542f5814e8407080c26e84e109aa1cd2101c01905e5079e0a0920083cb091423740818102292c52641bd82e6099c2be41b38d1a0b12028c0750569013e0b6804f00a20d2a0d6d1a90499069e5168329162506769a18b7682b312d49294155862e005e00b92b4820339bc7488e1f05be3a2a069c4fd243d033e041918a815f1334677409980320c4a03fc2b9033a0cea00ed1751ef5002e0058003013200742f4807f02520c0405784b1025208048988e690dfa45dc13d8249007a0d0c0298322815f01fc0948301040200742fb85e90016006433b8e690dfa45dc12481e50ab6016a04cc099003a17e42f8800b20c602bc33b81bd05fa12fc23340af801600742f8807f02b2418c3fa884280ff002c0ac801d05fe096c29d400b803a1f4483181550cee002c17f8e6906aa17c42fc807f0cee159c13f93a10369027610c81b480ff140c00c809c8017033c00e81550cee002c7348503003201fc04ec55b0f3d01fe335867101f1002e005801d0366)) (q (ReplayFast.packedGroup 6 0x1dc027801324d205e417f8077087d022e045808f80ee00cc01f816d005a095c130816902aa02cc9b6808f25c229d467a40b388be118a047c1c500da04dc9b68183075a023a03bc03302da00b403b826102d202cc0aa81c4816709aca1b83ab2832095c0368deb230a159c047c1eb0f7101de016826305fe0064019816b05f250dc13585cf05a900ce0b680210032023c42680771fb6002c0c7802d04ae321c05480b304c2043c22981c500664a8c6e840b380ea003c131822d0aea14dc2238238811f0184016407980f21cc400f93590117098c0164079805a01e4166801f04c501e629c828501161a7c34b86a5005a0d4417c918501f1008e01680790d2610fc0308263086e015c0598023011e05b4010803f02da1d3c09b40b38a7200fc39882890636033203cc16d0b62001a016c02d10460dac03c8f4f0fa2000c007943702da1194034846108b603b40d780fd060e103434480b300320cd40808c0881670064059810185ca207a076c01101da43642068fb508fa189423d40ed89c61a22016c7d106d63d3c03c8003001e05b40b7816708c2116c016901101fa0b0a016c00300be01a43e880fd003202548d481ad060e0b94a07802c80ff142c0c8407b876a1e0a03cc50300fe01ec1b592cd05a201e409d84290bf901ee001807f00f601bc032800f001a21b203fc0030ad617542b3813d0b3201ec281816d01da1a5c2c481af01320e0c01b85c30b82118403f40ed81da0f0c00c85570a0601ec2c6816d0ace1194230821f0a7a1b4c10c85e481db05b42b585d50ace04f42cc807b0a061194230945f043e14f463386d300ca00dc03fc26d1d6e03b4a1f810080f70dac2ea80530a06000c0c4807f02da119423081310ce219ac03d830106320a1a0c4c21709ba0624129419184be488c0e6418989c2170c3fd4131889217f2008c0110321044e2a38c9f039214943d3401180222d3c0988a990312044c5a5813d13a62c1c04b9191043506260988a9900222d3c30681891646066c5a581bd0c6e05cc1b090a3190a0fdc04985450a662eca0cdc19102622a640c48b2300222d3c14688c711861664369856b03d2525a0c8cb31026200443068b4f03c62a620c4c131002218345a78a990312078c598418982620044306818916221f444e98527169644a40e788c500ea493c3f492bb0625062600881310dba07520bfd2f726fe187430c819a802300440898b4a82730fdc007401182622a6409e89d302fe15a400891e5166206240d08b2306b212ac8cc820d0ec6064437a864702722cec89d809307a906860c4817f0ad2192442d418982622a645a0849b002247941068b30823f187408f401182fe1b2c0988a99118a28dca0c8b3103122d048198b23034219241be85f70fda4dfc13e80108313128c0bfc13d13a604c454c8b07012e07cc84f8b3b07e644ec7ac87ab03ae064425e4139894a0de2098c18902262d2c09e89d304560fcc59d8fdb166207fc0bf8b07069a04c43b181390f5a2d24247802a84573f6c598817f160e002c1df8b4e82271f44089800e84372cec3698fee82ff003c0058b4f0436044c5a5912b00ea0a2c598813196821264098817e843704f45a583f121562cea0c4c00b169d05fe82c8b40826308345a7837b06ce0d949828a99160e02ec0bf812902621fb4171925103124b2a0bfc17f0e820082106c6c7027a274c0fe820d09821eac7ac909f1fe62cea106c5670d9607a609e89d307e63df459d41e386ce403a0ebc567094a191c33f41d5969e2cc454c83670c1a403a0dec7d113a503ae0bf82e3100101fe03f936a80b303ac10d8058834f2bbc19b8a2283334c3423540d1865a069c58f405180a208ca025c3cd079e026c259402d81a200b402583ea83271b242cf853e813f027c69280311ab1061e7db8751037902368ec804b811a012a0afc615074103a624e80e8823709e43c18065023504b69c183ec8217075474240f182860fa42e085c302150226285859b0dc9003e0788d791d1e3abc0af8e71001e3acc3129056801f03c46bc815f1ce203cc747812d00823abc283800f0006507c0ae8089082610749d08eab0b820a34037846508b601d429e922b0cae0662044ce8f1d5e13cc538400f9d1e00e412b8089001d057e747812d02be0bec759415f9d1e03c46bc8eaf09e600e42138625001e095c001815d083e118422d82ec81e33a3c0788eb305fe04b2078c16d1d5e057c02d8e230c0203c20afc12d1d1d013e21d804e825b04442b740f185f239c2007ce8f01e235e427990f11bae04b475982fb1ce203cc538815d0006016c0078e22825b18940eb40f19d1e13cc1ce90f10ede375c3e982f905fe39c475985b91efd035629a881c801f3abc738800f0c023aca007c23504c60224738830f04ae3a3c0078e9a8113141c04482611c4639c4187825708263a3c20e8eab0b8203543108433094a102422083a51d3503567478eaf09e639c4187850d0f8a3d7c2888e9a811304349d08eaf04c2388c73880d51d5a0c3c08682291cfe065c078800b0bf24b840368abd12d60222078ce7f045209847118e71061e03c4096896b063a057c7348208825b04b45e68ac306aa3f6c53083370e2504b673f82290a0e3ab432f8eb1025a061c036836506be2aec55c837f2832073c25b41879d5a39fc32f8eb104520d5499280211fb6) (ReplayFast.packedGroup 6 0x1afc0768b890c0a011c52281f911d603345bb8029091612b4250880700da2e2c3d487a50c6a05d423a87990f3a47dc85f833116c606545b6854b036e47a4287838e805303345bb80b31726020435f80ed171218140238a4502820064198833916c62c140ca916f16da2d5c1b680cb00da00a424e81730f4a3e043a891e9057e4412065c5ff208e46940be87dc816702040238a45003202cc0658b83019a2ddc198833916c62c1427694b109ca3f0c322856d01b307441c940cd8102011c19b8a4481970204310804701da104c23340b381da2e240408605008e29140fc848b095612944038b8317161ea43cc81e681032e4453a80cb16ee011c5228019019a002c199832917262c145b1835b0c2a2db484980b303ba46144b581e1045a1a4c3288247047e1be44308080819b2ddc80780cb00162e4c24c80cc819701b4065849b019b117c5c140cb96ee032c807404788c22e0c03789e501da2e240fe80cd1726480c3d287b10f3a1d94023806d01b22db48b0826917162ddc25380f881b3011c0368461170601bc4f281fd01da2e240668b9324061e943ce87a90f32036413c84651722181407d8c9b1715011e2308b8300de27940fe80ed019a2e4c90180d904f223bc475804717160ed413893ff16d9033603780d904f20064005806d008e2e2c1da8c9d075201a4201404788c22e0c03780d904f227941f980cd02ea03b45c483fd0936221c3028a5f0f521e943cc8fb70f3a46a42258473008e2d5c0e5872d03650366072806d01b2039403680fd16ee0674100812900de27941ad8b6d08ca413c5c8809302b103f60768b8908c22e0c072806d00de279462c8b910c0a494c3d487a50f321e7407c84a7171603ec2588b9281f70ff424c826e81f331645c8812908c22e0c0768b891b1651bc5b6818114be2e2a072c0e51726443c0c780cb0339039603789e503de327c3d487ab0f323d6407d8b9101f2072c07240fb993e1ec43b28ca118b22dda07cc0ed171211845c1878d17161ae403789e50c0a176c225854b07f62db486f83b521d22df2076c0ed08b62912076c0ed08b22e4419b8fdb16ed03b60768b7701f20ca45b140f981fa2e4422b80fb172601b40768b7719421d7c3f1875d0ea21d8c3828b83245203e207ec0fb172601b40768b771942215c3b140ed81f62e4c03680fd1706115c5c880290f4a1d44076833116c503b60768f8681fb01b407d8b93093a07b478881150f4e1c0c3e38b6d032a2d8c1988459172103ee03680fb01fa4b845bb40fd81fa115c5c140fda0660ca45b6922916c503ee5c880fb01fa104c19b8b770d9a0cc45b1918d070a073c19c8b05020245bc5c58647094a32740bd8fca820311a49fe40fd88aa2e0a07dc61f16c6184c1988b9081f301b45c9849f16ee1aec28981f116da18dc3e38ca3045e1992076c2db05c6328c5b640d980162e4a065cb770592144c06591fd16c60ca41958a45019b11945c840cb803207640598125148902ce19b8329172251945b14075802601d203bc2eb091e303a03ac075016614dc1e183c70aea1414107807681670f9c902800700e600b2056c0ad0166032c4e383f70a2a2c141da945e819704f469983b514dd02ce056848b01662bec7d684a5026502ce05684a5015a02cc2508afe816702cc8ea8a28816701b45848c9f0f4e1c0c0f9848b022a1f1c57c819515ee04fc0d240ad816602b409c8b04817b011c34581e6815b2094581806d03e6122c58484b3015a42fc3ce84ae815b01b458480b3074e02b41fb851528be2c12056c3a701661ae40f9848b09821eac7ac80ad01c646440608afd07de2bd2056c3a70126122c0f986b909821ec43b28ca115f602cc22a8b01079e15141208af9032a02b457b40b38f9a271a056c14706de1f3c06080c315ea46a457e409f893a0eec04b90f6807b3b1401e8d7e813b3f9c20688808133032c7e0409182120c02021c2e30a1249440f280430cf246f41a14087863e0b9c203405d810e011409e821d0b3216b487f826b0b623fd403886cb04ae326402e871906a608246b88e851cf200e4372850b1cf5017601085ad027a3fd403880a9078e006432c805d28be0362043c589027a0874043912b012216b400783ab1fea141404c830507920b9c0fb801e8123021c89585850b0e1a94022813d043a0064283825b0b0202640a985c10b5a02a41e4837103ee0272043c5870d2e011409e821d003202f404280910a0e02641ca83810b6a17040438e811cfa35c47428e7903723a0c1e485ac812304f4973869f0b164b0c022871906a61a5c10e8599070208246b88e851d1239e408e8625007206fc441408f823e20ca02cc0590f99022e158809e804710bc011408185760b8203cc4f324c101de1568118809f13cc056404ba7f6077a019c14d02a1008e0f08376803f02444d440138026117c21e801e80270dac009803f02da008c005813701f613fa011c01306d6083c01682570066007c53a83ab0906003c22387b8803f004c1b58079041e14e40b6800704d6008c00f82f91f76440a019c01306d6083c29c8019007e05b4016850305fe0bf424b857f04c614a440a84670a7a10dc0ef91b900ae0204025401386d6023c03b8033003200fc0b6802d011608b400f82ff002602cc0038a75240a03dc1058283089e0dca009c08b005a08b40b6803302aa))) (q (q (ReplayFast.packedGroup 6 0x4d43e880190006003c101822d261e09e401484c30b360f9c07b8e970a6e0a0a052c4650c423a547458e1f0a16016c04fc10d006e1e8c6e8407b826e2f2444c846680ef05940aa406f99321fe2023c04710d9018e17a886c808f001419c8a0280573e7c113402580c6304c012801b00560ce453f402ba3aa011c60a802b15ca02dc5f7404780c601bc887804680df009400d8a7f066603a2031c07b004a006c199846514fd00960378c1500562b943e88a09004a00a404b80d717de056c6078063003217c40c980c480df00ac5728657017a03a2031c02b15ca0094014806306d201bc24e900f018e2fba037c0251826018c0158ae500520da43e88a09093a040403780a517de1c0c3af83de80c7304c0158ae50fa228240128029012e006460a8077221e2fbc1b186c1274e1d8c3d687050dea018c89d8c0f1802191c04f848b193a45cc0c28558813f1f44504802b15ca07bc05284c080ef3054970807717dd009601280e880f729d45f7402580f6029c1bd87d114fe1de404f802480f71194053406380562b94248807a808f011c072402b801e1f4406b80950056035c5f7800b182a080409480bf00c6129c8278c0f01be2f6a074c0d717dd02fe05f8fdb17dd02fe0058c150252080405f8c0f01be45dc5ed40df891e1f44504807b0ec609a205fc12900c64a62015cbef14fe1de419b8c13017e1f0401540d781ae29d460940d78c424b848ea8c151fb62b94063cc130fa2282453f8985130e04645ed819506622f0a03bcc13066e29fa015ca7f03a600ac00d8333070e2fba015c7d101ae009401480190986282453f81f5182a074c1c38bef069a1d8c3d683e700560ed403b40bf8032130c1f640bd982a02de35c87d114120d9c05b8763274d02de24e807b8f5a40e2037c06f15ca04a43e88095040e0064823869700c646cc034881e80df01ec245849100de303a03dc029016e3164609807b014902de1b4910f182902963e88a09012e425c5ed809503de30e40d581c702e2303c329845b076a3034244860520fa201a03dc7030f4e1f4450481ef18b2201c609406f8fa2500c04a40638fa228240fe80bb005202dc04980190cb2119402f80731826058c00d8159017e025406f80d71eb2002c3d58065100e01ec03b404780de011c00d80630779011e0238a7f011e0cdc609408f8d9217c439086f9013619f2037d2e117dd018e88780bd17dd011e8878bef00de28240fd80a508ca011c60986c100162b94047836317b6018c3ae83b101c203040c340a5814a443c5f780190452066439080a6811f06545f7937f031e01bc0478a09008e025c1b180cf1a79009653a8bef14120384060837b03f6006401280a715ca031c60a836700e632843bc875d0c2a04145ed863702e6458a063c0c70e41029e609833700e629fa04fc3330762006a012cfdb17de006404f80a714fe0ccc19b801b182618541b58024814f3f6c00c809f17de002c1008129014e4f6c1728559017b006c23293aa813f03942328778813343fc83092fc80ab46a412680550259012e0e7804a8037026400d8a3501f62cfc074802901f2027c00885db0c52340c59781951641027e07c80e90052026400d8a3501f62cfc05e89d11e2218a43d38b2f0e064eec0ca8a97098a027a074c01b01da06ec07d8b3f013203ac0748a972776416459740eb81d22a5c04c80ed165e0d6c59080f901d60b8c5878d6104ca02f44e880c10132006c51a80fb167e3c443d28fb7042625aa07cc0ed00364452076c10901d3026400d8a3501d20d9c1b08b2f1642065458c833114ea0042074c09901f62cfc00d8a35022a02f44e881f51e221ea43d387010e0603a40b0409f893e025c0d1409981322cbc5a6800b152e006c51a80fb167e40cc81a8b21160a05fc88a4099a5c22d3200dc0fb167e006c54b809f168e02f44e882010252475459780ed169a18d42328011033e139c590904d209e2c141958099163103b600d80f8813f006c54b8181094e51ba00dc0fb167e02f44e888bf117607bc00d801101da2c8424d88070f4e1c0c04f8b4d221e359459740ed81da03f45a640eda21e2cbc07d8b3f003640d4582808f228d006e0898b4501f62cfc24d811d18b2455c5978b1920721ea43cc801b0b4a2d1c1fd80ed0316154c5a6411d964203ec59f80bd13a222fc45d8119169a443c5979035059e2c1208cc1ef0e9a3ecc04f411381fa2d34887845d228e03f45a6910f165e03ec59f9035160a023c6b28b2081fb475407640fb822603ec8ea8a3481f703ec5a680fd0e9a1e9c381811308be004405e89d103fa22fc45d809f164206541988b18822703f407d8b4d01db03b459740fd81fa0424597845f066e0042084cfdb152d040624e811281f7117c07d80fd88c228d207dc011066e4b8459740bd817a471459740f980162a5a076c367088502f605e8b3f06f601bc22f81ba817b0dec298806f0d8e44540768a97206628bc59087a90f4a48a43cc879d017a2d12076c01900162d343148177160902f6298837b00de40cc05e8b21168e146488a40e5836a01cc2f240cd89a6138429b81428197118414f40b3937a124450340818b72196c16b4029808e29140768b89010218140598b9300522e0c78883370bb60cc43d48b7716c61e640ca91c903ce2db41fd8b8b0a9601b482384a7024100a60598b930102) (ReplayFast.packedGroup 6 0x19439982ff029100be0388dde802300bc6c0807300a211947618011029200fc02087731bbe1c740e640519d2e360476191c7100a014476380419d2e01246c0807305f639dc0798041283e06a4283815d088a104c127841d1d72119422d85c1001e48ac03ac0f100c500be001802f1bbe095c038d24b1d2d00be74b8d811d8620140288ec704c238ac750802f0e4a1dc401f402f805e0bec73b40519f0a1dcc3b5871d0db601440018257044a377c13083d11c5501460ae90491cee4dbc0658eb8807f3a5c6c080391d8620141cd401782da00fc00b8002807f0bfc028401780c210f401f816d000e0bfc098826300e203a41ba811f00ce005a038ca7507021a5403d4051887a05b400392f30a3602a41e786fb00a1005e00b805080db202414c8427284101367f6809c805f0974026402383a2008a00fc4d50311004e7da80cb060900361fb947f0a5d001e006806d000e17e400f8012800f00b412b836b003e01c47ed800f005e03dc05880fd06d201d400385050aea14dc1308238800f001c006802d00e23f6c00f800f005e03f40588257082612741884075803e120c3dc400780da0034230801f0872001a038c02f003e01c4092800e80e300bc006846100da007c007806f81d60cdc002402f803e00ba036c45f0019004e2308006801b003c016807700da0dac006806f003e15d495080750a6e004c0178fb5016206342ed80eb08b2015c206842700e101de1b5800d00de1414009830a80eb095c036836b001a01bc00f92a100ea03dc0098261270e0f2423f880c80eb007c006802e80db0034036800e80df007c281820480db007c04a802f80ea0334096400d813601b4005836b003e00bc9708077001e03f404583f7013e500c09f900f06ae003404c814b0b9246a4037408b8136002c00f8ad7001a007c0a7845908b6069a03bc00b005e007c082800e805f4b841b5800b005e003c03b83c70126026c036801f011640d49c381470249022e00f8545004a02541fb814d07de056c07080bf054642cc05b402fa5c215140f9801f00da00bc0128d690136002c09c80bd018e0d8c80783cd076a02ca017c1f30136007c2a2849b206a351404b92e1015e1b0c6b48a2f01ae1e94006879d079a052c1d383b507f600bc045406d86d60544072801f00521b0c005806d145e1e943ce854503e635a406c809b014a0f3403b8147270d029624d83a7076a029c669802f014a0fec22c845b237205020a8c36b003e04e4014414f82964e1c9378077229105361fb80bc828f007c0064027804e35fa0a2d1a901f1050e06a9006804f009c007402b806e37440158e488033006443941418fa2152209fc7d10679018e3e88062808f1f4402340cd8032033203bc7d100ed02ce3e880b280eb1f4403a40438032010a09ec7d1088d01463e8805082371f4408d40f1803203c209dc7d1029d00363e8800c819f1f4406740178fa2005a01dc019007504de3e88168826b1f4411141338032218200ac019002904c600c884c825f1f4410e412d8fa2125a095c7d1038104963e8843082431f440a2411f8fa210da003c7d1000d04763e8827e8233006440f4115803220e2002c7d1000902d63e880b482271f442e5410f80321dfa086c7d122d104263e8884681631f4405841058fa20bc2080c7d1058503f63e8812a812b1f4404a40fb8fa24fb207cc7d110d903de3e8827881cf006407340f580320dc2076c7d122a503ae3e88a0281d31f4410540e58fa2277a06fc7d113a903663e889dc81af1f444fa40c78fa22802062c7d1141902fe3e88a06817b1f444fb40b78fa227c2057c7d113f5029e3e889e2814b1f444f0409f8fa226e204cc7d1136d022e3e889f880570a4c01580f4810f14ac3b4876d0eea1f2c1d98ce908d24aca026c30f009a08f203fc59b0a9d01c66af8d7f0c0235ba02ecde900f23792024c01f0b59004e3e88012804300640e1401f8ad6007c7a78073003e50dc2b5856302ae021c2b5801f00ba158c09e8019002615fca0c8257027a16641088021071611b200fc13d0b3200b40098257001e007c1e183c7011601246b98d750dce35fa024c30d00921b9c75e85011bb901260878e9500fe374200fd45f005a098c0398061027a004ca1b85570ac600642bf8049027a007a024c6d3070a036404c401f8032007c1c8830b048e0124233405980b21b643b487bd1ed63a848f98ec280b301647b5876b0db601c471491f31c4101c694a87331d3d016675092951c55015e232800f0c423a54745850b00ae000c13082571c3e013402c8d3f00e2201474b85230b3609642ee87bd1c923a347af823b057208a4275407180ae0eac0388e8d0a6e0dac10a850507b603142ba407180ae000c1308e1f07563a2c00788131c920a9c05b405980ae000c1308e1f1d163a5400780590b363a5c1e380711932178474640599d16015c00182611c3e095c74a800f0c4212043de86d91ebe4b043348e8d061e02147378059043a029202bc6211d2a3a2c285809f1ae604bc6e8800f026a014c3e880131d2e1abc69f8221051a205c02b82cb041e1d1a052cd7308ca029400c845908be0434053828d04063a2c74a8235026a000c12b800f015e02dc74b40af8b3602bc012830f1cde103417d8fb4816f08b47458019001e06c424185751c9214dc4098e8c814f3a5423280a5046a)) (q (ReplayFast.packedGroup 6 0xdac00689b3001e00bc01880010a161ddc1d1807907ae00541e280170e0d0056008801b01560184073828d000a26cc007800d002e1bc2002c36b001e00cc0078011003602ac442800d06d60184035807300ae00541e5800523fe010c9128066800b02ec006804b25c20e043498697026e0dfc0e781d305ee0fb486a80050082014474a40158176003401d804b25c20e0434a869310aa01ec048801480770f14055803b01ea1a941f38096807701241c04033806e3a5200dc36b056e08a4008c00f009e321c001801901de118403a816f02ce116c0b6801b005a0044013837f1e7a166c74a8eb7007a0d142e08107009a4e8c75e8c9d094e137a018c03f05810096019940f05ca046200ec479245609d42708c568017001c01280311ca6020c005828d0006033c03081310062002c00182570022007414e87b8803b00c46e780250016000c008801d04ae01fa012c0310fe9004e02d800e8017001c018800b1ca61fd400984610171004e0078007002200c4085859b08c2009401d8012801700c40038e530fea0a3400580ce807704a40038031051a1fd40868e5280630a3401882ff000e0044097800f103201b401d820f0876016a018c007002201bc14b8031051a003c029807700e6007403fc00f052e0a3403f80cf041e3f6c045407f892a39247288e4b0072022203bc00f051a3ee400d84d30b36024c5ff8e5080a7095c03280031f72014c23291d504a246a4031406f851a35c473d8e850a1639e439b8039107601fc3734031802201bc0088077051a00c415086270a160844148800f0b361b9c41d82570baa4c4a018c28d1a7a3a14018850b05221cdc371883b00ff095c31285d51d1101de6b882a11a3501be6a082a11cf501b62a287f505220bfc0368d4b1a8a34f421082f91a7602043f28771251d01b62a287f505fe11dc14884f9054200d47448e830842034c3b787d305f24a44736403b8a8a0f3c01d8545051a1fd440c82f90a5100ee2a2828d1f6a01b410780c8803b0074146800b001e001c03b80fb25c201bc9f2803b257d01be03f808f00dd01de00e828d0016001c0678e52803b001c40c808f001e0a349708077003a025e037807e803b007497b91fd0c3249540ed8132812b00a41fb80de80931a5407a403f89921b92010c0210bd217dc1e2867705ba008433b84ab078a12942f88535007e119c1ae83ae807f136c22d806900be05bc0b68167011a0f042b091a909ea489415940218cee0f1425584b10042129401f88190a6a17c403280ad00e601241ae8466804317a42fb8021200e0edc024c819008e003a00bc049002d01be024806e812701240a240638092018a012c0490049006e024801a80530124014408b809204f2043c04902350216024813a80ff0124092407d8092048203bc04902390016024800480eb01240804071809203f202dc0490129014602487e6809f012407c404b809203fa023c04901ed011602480ec8083012407540378b360042015c03700564a1c2968dbd1ace30dc727400d84520032011ce931c9e3af46be803900fd0036214812f008a003428380410046011c0278229011e012c007404f878a08da023c00d00464b8411482fb054a023c005804105560044022828d008e003c0278085078a44c44328683016a065c08b83f71d26153c727404f801a008c114800f0a0e023c022812f009701249708074808f04bc6b38d6f067e003c024806307ae1cb46bb83b5078a04fc6be4023801a0a940288023008e003c05d84b324ca013c2838a7500960dfa027c04915e20fdc084404780a20aac00882a5025e0a346b88e790cf600e40278e848047003402082ab054a04bc17d80110a0e086411b80230b92484453a935d0452011c20b846501a1014600682fb00820aac0088507054a04bc14683c50432008c2e4921114ea4d741148237008e3a4c7278ebd1afa00e4296804f809e003a023c65f008e108c72492071cdd011e6b392071add01061558011008e010405d83c50092009400780950b360ed406d8ebc80830124023804105560044152812f051a195c00583c5001e041402881971d26393c01c90ea80a335cc6b384f90951011e024802505560044152812f051a003c2cd80bb0796009c7288ea71d2a01f401c8087073d010602482ab00220a94723852d025e35c41468e7909f200e41cf80bb0ed21db43ba87cb0aa2195c0208e8301b611a49098e7d076a0254007404189660f1423492131cf900361558041001a1a0495f8049078a003c1f38094801b010405d82ab054a0a34049800d00a211da006c0490082009436180bb001a0a940498ae9018a07bc1fb804701c612ec7ac80db0ec249945ee90af23aa2fca023c0c50182030c0709085180901060978013001b02ec02482ab054a010402380250126016c23b80c500e20034060812701c101c602082ab054a011c02d8477150608a45f983331685016e15582a50082011c146809300a30f1402480250022003c2ce848b096602549328277009202541eb8105004a053405190f51cfa1cb47234047809200940498681257e023c24583c5001e04d404a908507d604ac0e98fc3066e0532020c229025e01149c38fb5060a028409185cd284601241188045001e045422c8046807f083c37d401187ca004401f816d00b500fe008812f1a923a5c01a8e2b1d86) (q (ReplayFast.packedGroup 4 0x17c0b3806908c2119422d816d00ca0014146802d011a0064004801f0016016c00783d5001a02ec8e385ed00e20864081811f0046127c015400fa45603540108ff71f12043c414400b80ca0444006850707aa050c159400980263ed400e9386800f000412b800302ce01a403291a9004a0152002c00104ae00b40058003001e05b422d84610012021c03e80471d6e0a6c01e4001802200040028261001600a40038015002e0f3c09780270072006c310800f008e0f5c02c401b8036003a00bc00f002e006e0008011000a002c00380091d3e09847148073008e01141eb91a90a3a0cc40424017800e00040088005001600a439b801504c201ac039862108be023c53a800f01160f5c64391a9076a01640af80950c1200d463a8112800b0014003924b00020056007800b006600a2004c00b006e00a2002c001000a002c0144005801e3774003803680030a341b5801b001a00144d9800f005e00042cd8ddc80030044030828d06d6006c055800d000a26cc007802f0bda000400a8e0d078a03740048dfe802b0a344d9800d002a21141cb84c90eda1f2c263805c802b108c20a8d5d01ce381a000c28d06d6006c0068005136600bc01880391aae0a34002801b136600346e9836b00360034007802f19de3dc400d80ab00220184073828d000a) (ReplayFast.packedGroup 1 0x82570006001c002802d00120f3c006811108ca47540314009800e000412b800302de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32664 : (runProg 6 (evenMask 217) (s32664,get4 s32664 0) p32664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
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
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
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
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h28 h48 h68 h88 h90 h92 h94 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u68 Z1853 68) 100) 108)
  have u98 := (R u108 (R u100 (R u68 Z1859 68) 100) 108)
  have u116 := (R u108 (R u100 (R u68 Z1864 68) 100) 108)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s32664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),Z4876,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2115,Z5820,Z2115,Z2115⟩,⟨(R u63 Z3019 63),Z7271,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4142,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1069,Z5040,Z1069,Z1069⟩,⟨Z2342,(R Z6252 u94 94),Z2342,Z2342⟩,⟨(R Z3228 u94 94),(R (R (R Z7516 u24 24) u88 88) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u65 Z446 65),Z4326,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),Z5202,(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨(R u49 Z2551 49),Z6608,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,(R Z7747 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z648 79),Z4652,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5398,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u63 Z2824 63),(R (R Z7093 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z886 u26 26),Z4916,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2153,Z6036,Z2153,Z2153⟩,⟨Z3071,(R (R (R Z7311 u24 24) u88 88) u99 99),Z3071,Z3071⟩⟩,⟨⟨(R Z273 u38 38),Z4192,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1096,Z5076,Z1096,Z1096⟩,⟨(R u102 Z2379 102),Z6344,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3255 127),(R (R (R Z7537 u24 24) u88 88) u99 99),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4428,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1390 u92 92),Z5255,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2670 u36 36),(R (R Z6903 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3500,(R Z7797 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z695,Z4730,Z695,Z695⟩,⟨Z1782,Z5457,Z1782,Z1782⟩,⟨(R Z2882 u24 24),(R Z7139 u99 99),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4038,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z949,Z4941,Z949,Z949⟩,⟨Z2189,Z6112,Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z7382 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4244,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1150 u24 24),Z5125,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6388 u24 24) u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u63 Z3271 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4488,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1456,Z5296,Z1456,Z1456⟩,⟨(R u113 Z2745 113),(R (R (R Z6950 u24 24) u88 88) u99 99),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3553⟩,⟨⟨(R u15 Z726 15),Z4765,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1923,Z5630,Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R Z7192 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),Z4096,(R u100 (R u68 Z177 68) 100),(R u100 (R u68 Z177 68) 100)⟩,⟨(R u68 Z999 68),Z4990,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z6180 u24 24) u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3198,(R (R Z7446 u98 98) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z4284,(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1261,Z5170,Z1261,Z1261⟩,⟨(R u113 Z2534 113),(R Z6520 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R (R Z7696 u94 94) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4542,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1510,Z5345,Z1510,Z1510⟩,⟨Z2790,(R Z7058 u98 98),Z2790,Z2790⟩,Z3617⟩,⟨⟨(R u79 Z751 79),Z4793,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1990,Z5706,Z1990,Z1990⟩,⟨(R Z2989 u26 26),(R (R Z7214 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z792 79),Z4886,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2130,Z5835,Z2130,Z2130⟩,⟨(R u63 Z3031 63),Z7281,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1074,Z5054,Z1074,Z1074⟩,⟨Z2347,(R Z6268 u104 104),Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4344,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5207,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2594,(R Z6652 u104 104),Z2594,Z2594⟩,⟨Z3460,(R Z7755 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z659 79),Z4664,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,Z5405,Z1659,Z1659⟩,⟨(R u127 Z2840 127),Z7106,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z901 90),Z4921,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z2157 u44 44),(R (R Z6048 u24 24) u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u108 Z3100 108),(R (R (R Z7317 u24 24) u88 88) u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u102 Z282 102),Z4206,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1112,Z5082,Z1112,Z1112⟩,⟨Z2384,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2384,Z2384⟩,⟨(R u127 Z3259 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4448,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u28 Z1400 28),Z5261,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2700,Z6916,Z2700,Z2700⟩,⟨Z3517,Z7814,Z3517,Z3517⟩⟩,⟨⟨Z704,Z4738,Z704,Z704⟩,⟨Z1885,Z5491,Z1885,Z1885⟩,⟨(R (R Z2906 u104 104) u116 116),Z7151,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4048,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z961,Z4951,Z961,Z961⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6125 u94 94),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u127 Z3154 127),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4248,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1155,Z5133,Z1155,Z1155⟩,⟨(R u49 Z2514 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R (R Z7581 u94 94) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4502,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1471,Z5305,Z1471,Z1471⟩,⟨Z2768,(R (R Z6957 u24 24) u88 88),Z2768,Z2768⟩,Z3560⟩,⟨⟨(R u15 Z732 15),Z4771,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1970 102),Z5650,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2955 113),Z7200,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),Z4110,(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨Z1026,Z5001,Z1026,Z1026⟩,⟨Z2295,(R Z6196 u98 98),Z2295,Z2295⟩,⟨Z3203,Z7484,Z3203,Z3203⟩⟩,⟨⟨(R u68 Z380 68),Z4296,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u90 Z1267 90),Z5177,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2538 113),(R Z6540 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3341,(R Z7710 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z602 68),Z4550,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1520,Z5355,Z1520,Z1520⟩,⟨Z2794,(R Z7071 u94 94),Z2794,Z2794⟩,Z3632⟩,⟨⟨(R u79 Z757 79),Z4806,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2025 u99 99) u104 104),Z5730,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u90 Z2998 90),(R (R Z7245 u94 94) u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3926,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4901,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2135,Z5846,Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z7289,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z244,Z4170,Z244,Z244⟩,⟨Z1082,Z5062,Z1082,Z1082⟩,⟨(R u48 Z2352 48),Z6288,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z466,Z4358,Z466,Z466⟩,⟨Z1355,Z5220,Z1355,Z1355⟩,⟨(R u49 Z2610 49),Z6672,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R (R Z7763 u98 98) u116 116),Z3467,Z3467⟩⟩,⟨⟨Z677,Z4684,Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5415,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2849 127),(R Z7124 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4004,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z908 90),Z4929,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u108 Z2166 108),(R Z6064 u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3125 63),(R Z7345 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4224,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1125 u88 88),Z5087,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u102 Z2394 102),(R (R (R Z6368 u24 24) u88 88) u99 99),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3263 127),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4460,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u28 Z1404 28),Z5266,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u49 Z2719 49),(R Z6935 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3527,(R Z7837 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z712,Z4748,Z712,Z712⟩,⟨(R Z1894 u38 38),Z5595,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7160 u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4060,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z966,Z4959,Z966,Z966⟩,⟨(R u108 Z2219 108),Z6140,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3165 127),(R (R (R Z7408 u24 24) u88 88) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4256,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),Z5140,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2525 113),(R Z6412 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R Z7599 u99 99),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4512,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1496 u94 94),Z5315,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2778 u38 38),(R (R Z6994 u98 98) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3589⟩,⟨⟨(R u79 Z743 79),Z4781,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5656,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2965,(R (R (R Z7205 u24 24) u88 88) u98 98),Z2965,Z2965⟩,Z3817⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),Z4120,(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨Z1046,Z5010,Z1046,Z1046⟩,⟨(R Z2316 u47 47),Z6212,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3214,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z408 1),Z4306,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1274,Z5191,Z1274,Z1274⟩,⟨(R u49 Z2543 49),(R (R Z6558 u98 98) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,(R Z7729 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z618,Z4630,Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5362,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2798 102),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3639⟩,⟨⟨(R u15 Z761 15),Z4842,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u48 Z2038 48),Z5736,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u90 Z3004 90),(R Z7253 u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3966,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4909,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2143,Z5867,Z2143,Z2143⟩,⟨(R u127 Z3057 127),Z7305,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4184,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1086,Z5071,Z1086,Z1086⟩,⟨(R u48 Z2360 48),(R Z6308 u94 94),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3251 127),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4366,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1382,Z5244,Z1382,Z1382⟩,⟨Z2652,Z6884,Z2652,Z2652⟩,⟨Z3493,(R (R Z7781 u99 99) u104 104),Z3493,Z3493⟩⟩,⟨⟨Z691,Z4704,Z691,Z691⟩,⟨(R (R Z1734 u36 36) u38 38),Z5436,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2859,(R (R Z7130 u98 98) u104 104),Z2859,Z2859⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z937,Z4936,Z937,Z937⟩,⟨(R u108 Z2174 108),Z6096,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3136 63),(R (R Z7355 u98 98) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u102 Z292 102),Z4236,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1129,Z5115,Z1129,Z1129⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7555 u24 24) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨(R u28 Z1414 28),Z5289,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2733 113),Z6945,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3539⟩,⟨⟨(R Z720 u94 94),Z4757,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u102 Z1901 102),Z5601,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2921 49),(R Z7177 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4076,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u28 Z972 28),Z4983,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6168,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3194,(R Z7436 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z349,Z4268,Z349,Z349⟩,⟨Z1181,Z5146,Z1181,Z1181⟩,⟨(R u113 Z2529 113),Z6448,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R (R (R Z7690 u94 94) u98 98) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z557 79),Z4528,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,Z5325,Z1503,Z1503⟩,⟨Z2783,(R Z7043 u98 98),Z2783,Z2783⟩,Z3596⟩,⟨⟨(R u79 Z747 79),Z4787,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1978,Z5686,Z1978,Z1978⟩,⟨Z2976,(R (R Z7209 u24 24) u88 88),Z2976,Z2976⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4130,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1053,Z5034,Z1053,Z1053⟩,⟨Z2326,Z6232,Z2326,Z2326⟩,⟨Z3224,(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z434 65),Z4318,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1322 90),Z5196,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2547 49),(R Z6580 u99 99),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R (R Z7740 u98 98) u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z634 15),Z4640,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5371,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2814 63),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3645⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4854,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5750,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u90 Z3010 90),(R (R Z7262 u99 99) u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z4881,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2116,Z5821,Z2116,Z2116⟩,⟨(R u63 Z3023 63),(R Z7272 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4144,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1070,Z5041,Z1070,Z1070⟩,⟨Z2343,(R Z6256 u98 98),Z2343,Z2343⟩,⟨(R Z3229 u94 94),(R (R (R Z7518 u24 24) u88 88) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u65 Z447 65),Z4328,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z5203,(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨(R u113 Z2572 113),Z6616,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R (R Z7748 u98 98) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z656 79),Z4656,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1655 u92 92) u94 94),Z5400,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u63 Z2826 63),(R (R Z7094 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3984,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,Z4918,Z887,Z887⟩,⟨Z2154,Z6040,Z2154,Z2154⟩,⟨(R u28 Z3080 28),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z275,Z4196,Z275,Z275⟩,⟨(R Z1100 u24 24),Z5077,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2380,Z6348,Z2380,Z2380⟩,⟨(R u127 Z3256 127),(R (R (R Z7538 u24 24) u88 88) u99 99),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4438,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1392 u92 92),Z5256,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2671 u36 36),(R Z6906 u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3501,(R Z7802 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z696,Z4732,Z696,Z696⟩,⟨(R Z1788 u36 36),Z5462,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2883 u24 24),(R Z7144 u99 99),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,Z4945,Z950,Z950⟩,⟨Z2203,(R (R Z6114 u24 24) u88 88),Z2203,Z2203⟩,⟨(R u127 Z3151 127),Z7387,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4245,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1151 u24 24),Z5126,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R (R (R Z6390 u24 24) u88 88) u116 116),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z7564 u24 24) u88 88) u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4492,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1464,Z5297,Z1464,Z1464⟩,⟨Z2750,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2750,Z2750⟩,Z3555⟩,⟨⟨(R u15 Z727 15),Z4766,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1958 102),Z5635,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2947 113),(R Z7195 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4098,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z4991,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨(R u108 Z2284 108),Z6184,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3199,(R Z7452 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R Z377 u24 24),Z4288,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1262 90),Z5173,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2535 113),(R Z6528 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,(R (R Z7703 u94 94) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u68 Z593 68),Z4544,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1514,Z5349,Z1514,Z1514⟩,⟨(R u102 Z2791 102),(R Z7061 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3618⟩,⟨⟨(R u79 Z753 79),Z4794,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2001 u47 47),Z5707,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2990 u26 26),(R Z7220 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3906,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z810 u112 112),Z4887,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2131,Z5836,Z2131,Z2131⟩,⟨(R u63 Z3036 63),Z7282,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1075,Z5057,Z1075,Z1075⟩,⟨Z2348,Z6272,Z2348,Z2348⟩,⟨(R u63 Z3237 63),(R (R (R (R Z7522 u24 24) u88 88) u98 98) u99 99),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z455,Z4348,Z455,Z455⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),Z5209,(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨(R u49 Z2597 49),Z6660,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R (R Z7756 u98 98) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z660 79),Z4668,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5409,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2841 127),(R (R Z7119 u94 94) u99 99),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z904 90),Z4924,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z2159 u44 44),Z6052,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3109 108),(R (R Z7318 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u102 Z283 102),Z4208,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1121,Z5083,Z1121,Z1121⟩,⟨(R u102 Z2391 102),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3260 127),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z498,Z4450,Z498,Z498⟩,⟨(R u28 Z1401 28),Z5262,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u49 Z2706 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R Z7819 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z706,Z4740,Z706,Z706⟩,⟨Z1886,Z5492,Z1886,Z1886⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7152 u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z963,Z4953,Z963,Z963⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6128 u94 94),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3162 127),(R (R (R Z7402 u24 24) u88 88) u99 99),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4250,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1167,Z5135,Z1167,Z1167⟩,⟨(R u49 Z2515 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R Z7584 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4504,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1491,Z5310,Z1491,Z1491⟩,⟨(R Z2774 u38 38),(R (R Z6958 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3561⟩,⟨⟨(R u15 Z735 15),Z4773,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),Z5651,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u113 Z2956 113),Z7201,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z4112,(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨Z1027,Z5004,Z1027,Z1027⟩,⟨Z2300,(R Z6200 u99 99),Z2300,Z2300⟩,⟨Z3208,Z7485,Z3208,Z3208⟩⟩,⟨⟨(R u68 Z390 68),Z4301,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u90 Z1268 90),Z5184,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2539 113),(R (R Z6544 u98 98) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3375,(R (R Z7716 u94 94) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u108 Z604 108),Z4552,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5356,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2795 102),Z7078,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3633⟩,⟨⟨Z758,Z4827,Z758,Z758⟩,⟨(R Z2027 u104 104),Z5731,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u90 Z3001 90),(R Z7246 u94 94),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3946,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4902,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2136,Z5850,Z2136,Z2136⟩,⟨(R u127 Z3050 127),(R Z7290 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z247,Z4172,Z247,Z247⟩,⟨Z1083,Z5065,Z1083,Z1083⟩,⟨Z2354,Z6292,Z2354,Z2354⟩,⟨(R u127 Z3248 127),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z470,Z4360,Z470,Z470⟩,⟨Z1356,Z5235,Z1356,Z1356⟩,⟨(R u113 Z2633 113),Z6696,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R Z7765 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z688,Z4688,Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5416,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2850 127),(R Z7127 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4006,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z913,Z4930,Z913,Z913⟩,⟨Z2168,(R Z6076 u104 104),Z2168,Z2168⟩,⟨(R u63 Z3126 63),(R (R Z7346 u94 94) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u102 Z289 102),Z4228,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5094,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2397 u112 112),(R (R Z6370 u24 24) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3264,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u90 Z504 90),Z4464,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u28 Z1411 28),Z5267,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u113 Z2727 113),(R Z6936 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3531,Z7839,Z3531,Z3531⟩⟩,⟨⟨Z715,Z4749,Z715,Z715⟩,⟨(R Z1896 u38 38),Z5596,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7162,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3765⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4062,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z967,Z4964,Z967,Z967⟩,⟨(R Z2241 u99 99),(R Z6144 u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3166 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4262,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),Z5141,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2526 113),Z6428,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),(R Z7612 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4522,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1497 u94 94),Z5316,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2779 u38 38),(R (R Z7019 u104 104) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3591⟩,⟨⟨(R u79 Z744 79),Z4782,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5660,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2966,(R (R (R Z7206 u24 24) u88 88) u99 99),Z2966,Z2966⟩,Z3823⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),Z4122,(R u100 (R u68 Z187 68) 100),(R u100 (R u68 Z187 68) 100)⟩,⟨Z1048,Z5011,Z1048,Z1048⟩,⟨(R Z2317 u47 47),Z6220,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3215,(R (R Z7497 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z414 1),Z4308,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1277,Z5192,Z1277,Z1277⟩,⟨(R u49 Z2544 49),(R Z6564 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R (R (R Z7734 u98 98) u99 99) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z621 15),Z4632,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5365,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2799 102),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3641⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4848,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u48 Z2039 48),Z5737,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u90 Z3006 90),(R (R Z7254 u98 98) u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3976,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4910,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2144,Z5868,Z2144,Z2144⟩,⟨(R u127 Z3061 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4186,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1093,Z5072,Z1093,Z1093⟩,⟨(R u48 Z2361 48),(R Z6312 u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3252 127),(R (R (R (R Z7532 u24 24) u88 88) u99 99) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4368,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1383,Z5245,Z1383,Z1383⟩,⟨Z2658,(R (R Z6887 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3495,(R Z7783 u99 99),Z3495,Z3495⟩⟩,⟨⟨Z692,Z4708,Z692,Z692⟩,⟨(R (R Z1735 u36 36) u38 38),Z5441,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2871,(R Z7131 u98 98),Z2871,Z2871⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,Z4937,Z940,Z940⟩,⟨(R u108 Z2175 108),Z6100,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3137 63),(R Z7356 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4241,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1141,Z5116,Z1141,Z1141⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R (R Z6378 u24 24) u88 88),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨(R u63 Z3268 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4472,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u28 (R Z1415 u26 26) 28),Z5290,(R u28 (R Z1415 u26 26) 28),(R u28 (R Z1415 u26 26) 28)⟩,⟨(R u113 Z2739 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3540⟩,⟨⟨(R Z721 u94 94),Z4760,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u102 Z1905 102),Z5605,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2932 49),Z7186,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),Z4078,(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨Z974,Z4984,Z974,Z974⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6172,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3195,(R (R Z7437 u94 94) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z353,Z4270,Z353,Z353⟩,⟨Z1235,Z5147,Z1235,Z1235⟩,⟨(R u113 Z2530 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R (R Z7691 u94 94) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z562,Z4532,Z562,Z562⟩,⟨Z1504,Z5326,Z1504,Z1504⟩,⟨(R u102 Z2787 102),Z7049,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3613⟩,⟨⟨(R u79 Z748 79),Z4788,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1980,Z5690,Z1980,Z1980⟩,⟨Z2977,(R (R Z7211 u24 24) u88 88),Z2977,Z2977⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4132,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1057,Z5036,Z1057,Z1057⟩,⟨Z2327,Z6236,Z2327,Z2327⟩,⟨(R Z3225 u94 94),(R (R (R (R Z7513 u24 24) u88 88) u94 94) u99 99),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z437 65),Z4320,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1323 90),Z5197,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2548 49),(R Z6588 u99 99),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,(R (R Z7741 u98 98) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z645 79),Z4644,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,Z5372,Z1606,Z1606⟩,⟨(R u63 Z2815 63),(R (R Z7089 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3649⟩,⟨⟨(R u15 Z766 15),Z4856,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2083,Z5751,Z2083,Z2083⟩,⟨(R u90 Z3011 90),(R Z7265 u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z4882,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2121,Z5822,Z2121,Z2121⟩,⟨(R u63 Z3024 63),Z7279,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4146,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1071,Z5049,Z1071,Z1071⟩,⟨Z2344,(R Z6260 u99 99),Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R (R (R (R Z7519 u24 24) u88 88) u94 94) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4340,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),Z5205,(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R u113 Z2574 113),Z6628,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3456,(R (R Z7750 u98 98) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z657 79),Z4661,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5401,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u127 Z2834 127),Z7101,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3986,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z888 u26 26),Z4919,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2155,Z6042,Z2155,Z2155⟩,⟨(R u28 Z3086 28),(R (R Z7314 u24 24) u88 88),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u102 Z277 102),Z4202,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1108,Z5080,Z1108,Z1108⟩,⟨(R u102 Z2382 102),(R (R Z6350 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3257 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z492,Z4440,Z492,Z492⟩,⟨Z1393,Z5257,Z1393,Z1393⟩,⟨(R Z2672 u36 36),(R Z6907 u98 98),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3505,Z7804,Z3505,Z3505⟩⟩,⟨⟨Z697,Z4733,Z697,Z697⟩,⟨(R Z1789 u36 36),Z5481,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2884 u24 24),Z7146,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4044,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z951,Z4949,Z951,Z951⟩,⟨Z2204,(R (R Z6116 u24 24) u88 88),Z2204,Z2204⟩,⟨(R u127 Z3152 127),Z7393,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4246,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1153 u24 24),Z5127,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2509 49),(R (R (R Z6392 u24 24) u88 88) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),(R (R (R Z7565 u24 24) u88 88) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4494,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1465,Z5300,Z1465,Z1465⟩,⟨Z2753,(R (R Z6955 u24 24) u88 88),Z2753,Z2753⟩,Z3557⟩,⟨⟨(R u15 Z728 15),Z4767,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1959 102),Z5636,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2952 113),Z7196,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z4100,(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨Z1023,Z4995,Z1023,Z1023⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6192 u94 94),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3200,Z7475,Z3200,Z3200⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z4292,(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R u90 Z1264 90),Z5175,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2536 113),(R Z6532 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,(R (R Z7704 u94 94) u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u108 Z595 108),Z4546,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1515,Z5350,Z1515,Z1515⟩,⟨Z2792,Z7062,Z2792,Z2792⟩,Z3619⟩,⟨⟨(R u79 Z754 79),Z4796,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2002 u47 47),Z5725,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2992,(R (R Z7238 u94 94) u98 98),Z2992,Z2992⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3914,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4888,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2133,Z5840,Z2133,Z2133⟩,⟨(R u63 Z3037 63),(R Z7287 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4164,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1076,Z5060,Z1076,Z1076⟩,⟨(R u48 Z2349 48),Z6280,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3238 63),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨Z1341,Z5215,Z1341,Z1341⟩,⟨(R u49 Z2598 49),Z6668,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R Z7757 u98 98),Z3464,Z3464⟩⟩,⟨⟨Z669,Z4672,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5410,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2846 127),(R Z7120 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4000,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z905 90),Z4925,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u108 Z2163 108),(R Z6060 u94 94),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7319 u24 24) u88 88),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u102 Z286 102),Z4210,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5085,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u102 Z2392 102),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3261 127),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4452,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u28 Z1402 28),Z5263,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u49 Z2707 49),(R Z6921 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R Z7822 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z708,Z4743,Z708,Z708⟩,⟨(R Z1892 u38 38),Z5493,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7157 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z964,Z4955,Z964,Z964⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6132 u98 98),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3163 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4252,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1168,Z5136,Z1168,Z1168⟩,⟨(R u49 Z2518 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),(R (R Z7590 u98 98) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4508,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1494 u94 94),Z5311,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2776 u38 38),(R Z6960 u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3581⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4776,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5652,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4116,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1037,Z5005,Z1037,Z1037⟩,⟨Z2312,Z6204,Z2312,Z2312⟩,⟨Z3209,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4302,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),Z5186,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2540 113),(R Z6548 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,(R Z7719 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4624,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5360,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2796 102),Z7081,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3635⟩,⟨⟨(R u15 Z759 15),Z4836,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2028 u99 99) u104 104),Z5733,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨Z3002,(R Z7247 u94 94),Z3002,Z3002⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3950,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4905,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2141,Z5851,Z2141,Z2141⟩,⟨(R u127 Z3051 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z258,Z4178,Z258,Z258⟩,⟨Z1084,Z5066,Z1084,Z1084⟩,⟨Z2355,(R (R Z6294 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u127 Z3249 127),(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z472,Z4362,Z472,Z472⟩,⟨Z1357,Z5236,Z1357,Z1357⟩,⟨(R u113 Z2635 113),Z6700,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,(R (R Z7766 u98 98) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z689,Z4692,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5417,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2852 127),(R (R Z7128 u98 98) u99 99),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4008,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z4934,Z917,Z917⟩,⟨Z2169,Z6080,Z2169,Z2169⟩,⟨(R u63 Z3127 63),(R Z7349 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z290,Z4232,Z290,Z290⟩,⟨(R Z1127 u94 94),Z5095,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6372 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z7553 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4466,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u28 Z1412 28),Z5285,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u113 Z2731 113),Z6940,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,(R Z7850 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R Z718 u94 94),Z4752,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u102 Z1899 102),Z5597,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2912,Z7169,Z2912,Z2912⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z969,Z4979,Z969,Z969⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6148,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3175,(R (R Z7410 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z344 79),Z4264,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),Z5143,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2527 113),Z6436,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u112 112),Z7622,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z555 79),Z4524,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,Z5320,Z1499,Z1499⟩,⟨Z2781,(R Z7021 u104 104),Z2781,Z2781⟩,Z3594⟩,⟨⟨(R u79 Z745 79),Z4784,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5661,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨Z2968,(R (R Z7207 u24 24) u88 88),Z2968,Z2968⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z188 68),Z4126,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1051,Z5029,Z1051,Z1051⟩,⟨(R Z2318 u47 47),(R Z6222 u116 116),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3217,(R (R (R Z7498 u24 24) u88 88) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u1 Z415 1),Z4310,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1280,Z5193,Z1280,Z1280⟩,⟨(R u49 Z2545 49),(R Z6566 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,(R (R Z7735 u98 98) u99 99),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z622 15),Z4637,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5366,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2801,(R (R (R Z7086 u24 24) u88 88) u99 99),Z2801,Z2801⟩,Z3642⟩,⟨⟨(R u15 Z763 15),Z4851,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2040,Z5745,Z2040,Z2040⟩,⟨(R u90 Z3007 90),(R Z7255 u98 98),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3978,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,Z4913,Z864,Z864⟩,⟨Z2145,Z5886,Z2145,Z2145⟩,⟨(R u127 Z3062 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4188,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1094,Z5073,Z1094,Z1094⟩,⟨(R u48 Z2364 48),Z6328,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3253 127),(R (R (R Z7535 u24 24) u88 88) u99 99),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4424,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1388 u92 92),Z5246,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2665,(R Z6891 u98 98),Z2665,Z2665⟩,⟨Z3496,(R Z7786 u99 99),Z3496,Z3496⟩⟩,⟨⟨Z693,Z4724,Z693,Z693⟩,⟨(R Z1736 u36 36),Z5447,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2873,(R Z7133 u98 98),Z2873,Z2873⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4028,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z941,Z4939,Z941,Z941⟩,⟨(R u108 Z2178 108),Z6104,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3138 63),(R Z7360 u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z294,Z4242,Z294,Z294⟩,⟨Z1142,Z5120,Z1142,Z1142⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R (R Z6380 u24 24) u88 88),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨(R u63 Z3269 63),(R (R (R Z7561 u24 24) u88 88) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4482,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,Z5293,Z1447,Z1447⟩,⟨(R u113 Z2743 113),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3542⟩,⟨⟨(R Z722 u94 94),Z4761,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u102 Z1906 102),Z5606,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2940 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4080,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u28 Z979 28),Z4988,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u108 Z2278 108),Z6176,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3196,(R Z7440 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z357,Z4272,Z357,Z357⟩,⟨(R Z1259 u26 26),Z5167,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2531 113),(R (R Z6508 u94 94) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,(R (R Z7693 u94 94) u98 98),Z3323,Z3323⟩⟩,⟨⟨Z565,Z4534,Z565,Z565⟩,⟨Z1508,Z5340,Z1508,Z1508⟩,⟨Z2788,(R Z7050 u116 116),Z2788,Z2788⟩,Z3614⟩,⟨⟨(R u79 Z749 79),Z4791,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1983,Z5692,Z1983,Z1983⟩,⟨Z2979,(R (R (R Z7212 u24 24) u88 88) u116 116),Z2979,Z2979⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4138,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1058,Z5037,Z1058,Z1058⟩,⟨Z2329,(R (R Z6238 u24 24) u88 88),Z2329,Z2329⟩,⟨(R Z3226 u94 94),(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z440 65),Z4322,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1324 90),Z5200,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2549 49),(R Z6597 u99 99),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z7742 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z646 79),Z4646,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),Z5394,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2820 63),(R (R Z7091 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3661⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4857,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2084,Z5752,Z2084,Z2084⟩,⟨Z3012,Z7266,Z3012,Z3012⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z790 79),Z4884,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2122,Z5831,Z2122,Z2122⟩,⟨(R u63 Z3025 63),(R Z7280 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4148,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1072,Z5050,Z1072,Z1072⟩,⟨Z2345,Z6264,Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4342,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5206,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2576 113),(R Z6632 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3458,(R (R Z7753 u98 98) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z658 79),Z4663,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5402,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u127 Z2837 127),Z7103,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3990,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z889 u26 26),Z4920,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2156,(R (R Z6046 u24 24) u88 88),Z2156,Z2156⟩,⟨(R Z3092 u44 44),(R (R Z7316 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z281,Z4204,Z281,Z281⟩,⟨Z1109,Z5081,Z1109,Z1109⟩,⟨(R u102 Z2383 102),(R (R Z6352 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3258 127),(R (R (R Z7543 u24 24) u88 88) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4444,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u28 Z1399 28),Z5260,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R Z2673 u36 36),Z6911,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3506,Z7807,Z3506,Z3506⟩⟩,⟨⟨Z702,Z4735,Z702,Z702⟩,⟨Z1871,Z5486,Z1871,Z1871⟩,⟨(R Z2885 u24 24),Z7148,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z952,Z4950,Z952,Z952⟩,⟨(R (R Z2210 u44 44) u47 47),Z6120,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u127 Z3153 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4247,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1154 u24 24),Z5131,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2510 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7566 u24 24) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4496,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,Z5304,Z1470,Z1470⟩,⟨Z2764,(R (R (R Z6956 u24 24) u88 88) u116 116),Z2764,Z2764⟩,Z3559⟩,⟨⟨(R u15 Z731 15),Z4768,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1960 102),Z5637,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2953 113),Z7198,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4104,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1025,Z5000,Z1025,Z1025⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z6194 u98 98),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3201,Z7478,Z3201,Z3201⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4294,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R u90 Z1265 90),Z5176,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2537 113),(R (R Z6536 u98 98) u99 99),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3333,(R Z7708 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4548,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1516,Z5352,Z1516,Z1516⟩,⟨(R u102 Z2793 102),(R (R Z7068 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3620⟩,⟨⟨(R u79 Z755 79),Z4797,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5729,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u90 Z2995 90),(R (R Z7241 u94 94) u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3922,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4897,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2134,Z5844,Z2134,Z2134⟩,⟨(R u127 Z3045 127),Z7288,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4168,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1081,Z5061,Z1081,Z1081⟩,⟨(R u48 Z2351 48),(R Z6284 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3241 63),(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z460,Z4352,Z460,Z460⟩,⟨(R u28 Z1343 28),Z5219,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u49 Z2606 49),Z6669,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3465,(R Z7758 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z671,Z4676,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5411,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2847 127),(R Z7122 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3701⟩⟩,⟨⟨⟨Z35,Z4002,Z35,Z35⟩,⟨(R u90 Z907 90),Z4926,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u108 Z2165 108),(R Z6062 u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3124,(R (R Z7343 u94 94) u98 98),Z3124,Z3124⟩⟩,⟨⟨Z287,Z4212,Z287,Z287⟩,⟨(R (R Z1124 u88 88) u94 94),Z5086,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2393,(R (R (R Z6364 u24 24) u88 88) u98 98),Z2393,Z2393⟩,⟨(R u127 Z3262 127),(R (R (R (R Z7549 u24 24) u88 88) u104 104) u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4458,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u28 Z1403 28),Z5265,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u49 Z2717 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3525,(R Z7829 u104 104),Z3525,Z3525⟩⟩,⟨⟨Z710,Z4744,Z710,Z710⟩,⟨(R Z1893 u38 38),Z5587,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7159,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4058,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z965,Z4958,Z965,Z965⟩,⟨(R u108 Z2218 108),(R Z6136 u99 99),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3164 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4254,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1171,Z5137,Z1171,Z1171⟩,⟨(R u49 Z2524 49),(R Z6408 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R Z7596 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4510,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1495 u94 94),Z5312,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2777 u38 38),(R Z6990 u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3582⟩,⟨⟨(R u79 Z742 79),Z4777,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5655,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨Z2961,(R (R (R Z7204 u24 24) u88 88) u94 94),Z2961,Z2961⟩,Z3816⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),Z4118,(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨Z1038,Z5009,Z1038,Z1038⟩,⟨Z2313,(R Z6208 u104 104),Z2313,Z2313⟩,⟨Z3211,(R (R (R Z7491 u24 24) u88 88) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z406,Z4303,Z406,Z406⟩,⟨Z1273,Z5190,Z1273,Z1273⟩,⟨(R u49 Z2542 49),(R Z6556 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,(R Z7722 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4628,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5361,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2797,(R (R Z7082 u24 24) u88 88),Z2797,Z2797⟩,Z3637⟩,⟨⟨(R u15 Z760 15),Z4838,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2029 u99 99),Z5735,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z3003,(R Z7251 u98 98),Z3003,Z3003⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4908,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2142,Z5852,Z2142,Z2142⟩,⟨(R u127 Z3056 127),(R Z7296 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z261,Z4180,Z261,Z261⟩,⟨Z1085,Z5070,Z1085,Z1085⟩,⟨Z2358,(R (R Z6296 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z477,Z4364,Z477,Z477⟩,⟨Z1381,Z5240,Z1381,Z1381⟩,⟨(R (R Z2645 u99 99) u116 116),Z6712,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3491,(R (R Z7776 u99 99) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z690,Z4700,Z690,Z690⟩,⟨(R (R Z1733 u36 36) u38 38),Z5432,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2855,(R Z7129 u98 98),Z2855,Z2855⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z922,Z4935,Z922,Z922⟩,⟨Z2172,Z6094,Z2172,Z2172⟩,⟨(R u63 Z3128 63),(R Z7351 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4234,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5099,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R (R (R Z7554 u24 24) u88 88) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z507,Z4468,Z507,Z507⟩,⟨(R u28 Z1413 28),Z5287,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u113 Z2732 113),Z6944,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3538⟩,⟨⟨Z719,Z4756,Z719,Z719⟩,⟨(R u102 Z1900 102),Z5600,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2920 49),(R (R Z7174 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4072,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,Z4980,Z970,Z970⟩,⟨(R u108 Z2271 108),Z6164,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3177,(R Z7412 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z346 79),Z4266,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),Z5145,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2528 113),Z6444,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7629,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z556 79),Z4526,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1502,Z5324,Z1502,Z1502⟩,⟨(R u102 Z2782 102),(R (R Z7039 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3595⟩,⟨⟨(R u79 Z746 79),Z4786,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,Z5662,Z1977,Z1977⟩,⟨Z2971,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2971,Z2971⟩,Z3829⟩⟩,⟨⟨⟨Z194,Z4128,Z194,Z194⟩,⟨Z1052,Z5033,Z1052,Z1052⟩,⟨(R Z2319 u47 47),Z6228,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3220,(R (R Z7499 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z426 1),Z4312,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1287,Z5195,Z1287,Z1287⟩,⟨(R u49 Z2546 49),(R Z6568 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,(R (R Z7737 u98 98) u99 99),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z631 15),Z4638,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5370,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2806,(R (R Z7087 u24 24) u88 88),Z2806,Z2806⟩,Z3644⟩,⟨⟨(R u15 Z764 15),Z4852,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u48 Z2050 48),Z5746,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u90 Z3009 90),(R Z7256 u98 98),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u26 26),Z4914,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2146,Z6032,Z2146,Z2146⟩,⟨(R u127 Z3063 127),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4190,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1095,Z5075,Z1095,Z1095⟩,⟨Z2367,Z6336,Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R (R (R (R Z7536 u24 24) u88 88) u99 99) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4426,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1389 u92 92),Z5247,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2668 u36 36),Z6902,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3498,(R Z7793 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z694,Z4728,Z694,Z694⟩,⟨(R Z1737 u38 38),Z5456,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2880,(R Z7136 u98 98),Z2880,Z2880⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4032,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z948,Z4940,Z948,Z948⟩,⟨(R Z2187 u98 98),Z6108,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3139 63),Z7375,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z300,Z4243,Z300,Z300⟩,⟨Z1145,Z5124,Z1145,Z1145⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R Z6386 u24 24) u88 88),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7562 u24 24) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4484,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,Z5295,Z1452,Z1452⟩,⟨(R u113 Z2744 113),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3543⟩,⟨⟨(R Z723 u94 94),Z4763,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u102 Z1907 102),Z5607,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2943 113),(R Z7191 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u100 (R u68 Z176 68) 100),Z4092,(R u100 (R u68 Z176 68) 100),(R u100 (R u68 Z176 68) 100)⟩,⟨(R u28 Z985 28),Z4989,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z6178 u24 24) u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3197,(R Z7442 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4282,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R Z1260 u26 26),Z5169,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2532 113),(R Z6512 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R (R (R Z7694 u94 94) u98 98) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u28 Z568 28),Z4536,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1509,Z5341,Z1509,Z1509⟩,⟨(R u102 Z2789 102),(R (R Z7054 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3615⟩,⟨⟨(R u79 Z750 79),Z4792,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1989,Z5701,Z1989,Z1989⟩,⟨Z2986,(R (R Z7213 u24 24) u88 88),Z2986,Z2986⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4140,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,Z5039,Z1063,Z1063⟩,⟨Z2330,Z6244,Z2330,Z2330⟩,⟨(R Z3227 u94 94),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z441 65),Z4324,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1334 90),Z5201,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2550 49),(R Z6600 u99 99),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,(R Z7744 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z647 79),Z4648,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5396,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u63 Z2823 63),(R (R (R Z7092 u24 24) u88 88) u116 116),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3663⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4858,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2108,Z5818,Z2108,Z2108⟩,⟨Z3018,(R Z7269 u116 116),Z3018,Z3018⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32664 ok32664)
